// Which of the facts the proofs established codegen may give LLVM (ADR 0098):
// `resolveFacts`, between verification and eraseContracts. docs/codegen.md
// lists the facts.

#include "codegen/Codegen.h"
#include "codegen/Stages.h"

#include <algorithm>
#include <functional>
#include <map>
#include <optional>
#include <string>

#include "dialect/ContractDialect.h"
#include "dialect/PiaDialect.h"
#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/IRMapping.h"
#include "support/Cat.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::codegen {

using mlir::Location;
using mlir::Type;
using mlir::Value;

namespace {

// What `resolveFacts` knows about the goals of one module (ADR 0098).
struct Goals {
  mlir::MLIRContext *ctx;

  // A goal's stable id, "function/index" (ADR 0079, section 5).
  mlir::Attribute id(mlir::Operation *op) const {
    auto fn = op->getParentOfType<mlir::func::FuncOp>();
    auto i = op->getAttrOfType<mlir::IntegerAttr>("pia.goal");
    return mlir::StringAttr::get(
        ctx,
        cat((fn ? fn.getSymName().str() : std::string("?")), "/", i.getInt()));
  }

  // What the goals `op` raised rest on (ADR 0098, section 2). An op that
  // raised none (one made by a lowering, or in an instance discharged by
  // a generic's proof) rests on its function's proof as a whole.
  enum class Class { Proved, Trusted, Unproved };
  static Class classOf(mlir::Operation *op,
                       llvm::SmallVectorImpl<mlir::Attribute> &items) {
    auto fn = op->getParentOfType<mlir::func::FuncOp>();
    if (!op->hasAttr("pia.goal"))
      return fn ? classOfFunction(fn, items) : Class::Proved;
    if (!op->hasAttr("pia.proved"))
      return Class::Unproved;
    bool trusted = take(op, "pia.trusted", items);
    // A goal's proof took the function's parameters and state at the word
    // of whoever gave them (trustedInputs).
    trusted |= fn && take(fn, "pia.trusted_inputs", items);
    return trusted ? Class::Trusted : Class::Proved;
  }

  // What a function's values rest on, its goals aside: the contract of a
  // function that gives it values, or of whoever gives it its parameters, if
  // trusted, and its own when that is taken on trust: an extern's, one that
  // its interface marks `@trusted`, or a lowering's that is not proved.
  static Class classOfFunction(mlir::func::FuncOp fn,
                               llvm::SmallVectorImpl<mlir::Attribute> &items) {
    bool trusted = take(fn, "pia.trusted", items);
    trusted |= take(fn, "pia.trusted_inputs", items);
    std::string own;
    if (fn->hasAttr("pia.extern"))
      own = cat("the contract of the extern '", fn.getSymName().str(), "'");
    else if (fn->hasAttr("pia.trusted_contract"))
      own = cat("the contract of '", fn.getSymName().str(),
                "', trusted in its module");
    else if (fn->hasAttr("pia.lower") && !fn->hasAttr("pia.lower_proved"))
      own = cat("the lowering of '", fn.getSymName().str(), "'");
    if (!own.empty())
      items.push_back(mlir::StringAttr::get(fn.getContext(), own));
    return trusted || !own.empty() ? Class::Trusted : Class::Proved;
  }

  static bool take(mlir::Operation *on, llvm::StringRef attr,
                   llvm::SmallVectorImpl<mlir::Attribute> &items) {
    auto t = on->getAttrOfType<mlir::ArrayAttr>(attr);
    if (!t)
      return false;
    for (mlir::Attribute a : t)
      if (!llvm::is_contained(items, a))
        items.push_back(a);
    return true;
  }
};

const char *className(Goals::Class c) {
  switch (c) {
  case Goals::Class::Proved:
    return "proved";
  case Goals::Class::Trusted:
    return "trusted";
  case Goals::Class::Unproved:
    return "unproved";
  }
  return "unproved";
}

// Whether `v`, one conjunct of a `requires` or a loop invariant, can be
// computed in code and handed to LLVM as `llvm.assume` (#682), and names a
// length or a parameter, as a loop bound does. Only what code can compute
// as written: lengths of buffers the function was given, parameters of
// machine types, constants, conversions to and from
// `index`, comparisons, and division or remainder by a nonzero constant.
// Nothing that loads, calls or is spec-only, since a contract may evaluate
// what code must not (eraseContracts).
bool assumable(Value v, bool &names, llvm::DenseSet<Value> &seen) {
  if (!seen.insert(v).second)
    return true;
  if (isSpecOnly(v.getType()))
    return false;
  // A loop's own variables are left out: LLVM finds what an invariant says
  // of them from the loop itself, and an assume inside the loop only adds
  // uses that get in the way of its passes.
  if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
    names = true;
    return mlir::isa<IntType, mlir::IndexType>(arg.getType()) &&
           mlir::isa<mlir::func::FuncOp>(arg.getOwner()->getParentOp());
  }
  mlir::Operation *op = v.getDefiningOp();
  if (mlir::isa<LenOp>(op)) {
    names = true;
    auto arg = mlir::dyn_cast<mlir::BlockArgument>(op->getOperand(0));
    return arg && mlir::isa<mlir::func::FuncOp>(arg.getOwner()->getParentOp());
  }
  if (mlir::isa<DivOp, RemOp>(op)) {
    auto c = op->getOperand(1).getDefiningOp<ConstantOp>();
    if (!c || c.getValue().isZero())
      return false;
  } else if (!mlir::isa<ConstantOp, mlir::arith::ConstantOp, ToIndexOp,
                        FromIndexOp, CmpOp>(op)) {
    return false;
  }
  for (Value o : op->getOperands())
    if (!assumable(o, names, seen))
      return false;
  return true;
}

// A key equal for two conjuncts that compute the same thing, so that an
// invariant repeating a `requires` is assumed once.
void keyOf(Value v, llvm::raw_ostream &os) {
  if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
    os << "%" << arg.getArgNumber();
    return;
  }
  mlir::Operation *op = v.getDefiningOp();
  os << op->getName() << op->getAttrDictionary() << "(";
  for (Value o : op->getOperands()) {
    keyOf(o, os);
    os << ",";
  }
  os << ")";
}

// The conjuncts of `v`, splitting `&&`.
void conjuncts(Value v, llvm::SmallVectorImpl<Value> &out) {
  if (auto a = v.getDefiningOp<mlir::arith::AndIOp>()) {
    conjuncts(a.getLhs(), out);
    conjuncts(a.getRhs(), out);
    return;
  }
  out.push_back(v);
}

// Whether `v`, a part of a callee's `ensures`, can be computed at a call
// as written once the callee's parameters are the call's arguments and its
// result the call's (#684), and says something of a result. What it may
// use is what `assumable` allows, with `||` and `!` besides, since an
// `ensures` often says "or the input was empty"; a result counts as named,
// and a parameter of a machine type or a buffer's length stands for the
// argument.
bool transferable(Value v, mlir::func::FuncOp callee,
                  const llvm::DenseMap<Value, unsigned> &results, bool &names,
                  llvm::DenseSet<Value> &seen) {
  if (!seen.insert(v).second)
    return true;
  if (isSpecOnly(v.getType()))
    return false;
  if (results.count(v)) {
    names = true;
    return mlir::isa<IntType, mlir::IndexType>(v.getType());
  }
  if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v))
    return mlir::isa<IntType, mlir::IndexType>(arg.getType()) &&
           arg.getOwner() == &callee.getBody().front();
  mlir::Operation *op = v.getDefiningOp();
  if (!op || op->getNumRegions() != 0)
    return false;
  if (mlir::isa<LenOp>(op)) {
    auto arg = mlir::dyn_cast<mlir::BlockArgument>(op->getOperand(0));
    return arg && arg.getOwner() == &callee.getBody().front();
  }
  if (mlir::isa<DivOp, RemOp>(op)) {
    auto c = op->getOperand(1).getDefiningOp<ConstantOp>();
    if (!c || c.getValue().isZero())
      return false;
  } else if (!mlir::isa<ConstantOp, mlir::arith::ConstantOp, ToIndexOp,
                        FromIndexOp, CmpOp, mlir::arith::AndIOp,
                        mlir::arith::OrIOp, mlir::arith::XOrIOp>(op)) {
    return false;
  }
  for (Value o : op->getOperands())
    if (!transferable(o, callee, results, names, seen))
      return false;
  return true;
}

// LLVM's `range` for a value of type `t` (#680): the bounds of a range
// type narrower than its storage, such as `int{0..99}` in an `i8`. None
// for a type that fills its storage, which says nothing LLVM does not
// know. `lo` and `hi`, 128-bit, narrow the type's bounds.
std::optional<mlir::LLVM::ConstantRangeAttr>
rangeOf(Type t, std::optional<llvm::APInt> lo = std::nullopt,
        std::optional<llvm::APInt> hi = std::nullopt) {
  auto i = mlir::dyn_cast<IntType>(t);
  if (!i)
    return std::nullopt;
  llvm::APInt low = i.getLo().sextOrTrunc(128),
              high = i.getHi().sextOrTrunc(128);
  if (lo && lo->sgt(low))
    low = *lo;
  if (hi && hi->slt(high))
    high = *hi;
  if (low.sgt(high))
    return std::nullopt;
  unsigned w = i.getStorageWidth();
  llvm::APInt begin = low.trunc(w), end = high.trunc(w) + 1;
  if (begin == end)
    return std::nullopt;
  return mlir::LLVM::ConstantRangeAttr::get(t.getContext(), begin, end);
}

// Narrows [lo, hi], 128-bit, by each conjunct of `cond` that compares `v`
// with a constant, such as `result <= 100` (#680).
void boundsOn(Value cond, Value v, llvm::APInt &lo, llvm::APInt &hi) {
  llvm::SmallVector<Value> parts;
  conjuncts(cond, parts);
  for (Value part : parts) {
    auto cmp = part.getDefiningOp<CmpOp>();
    if (!cmp)
      continue;
    CmpPredicate p = cmp.getPredicate();
    Value other = cmp.getRhs();
    if (cmp.getRhs() == v) {
      other = cmp.getLhs();
      // `k < v` is `v > k`.
      switch (p) {
      case CmpPredicate::lt:
        p = CmpPredicate::gt;
        break;
      case CmpPredicate::le:
        p = CmpPredicate::ge;
        break;
      case CmpPredicate::gt:
        p = CmpPredicate::lt;
        break;
      case CmpPredicate::ge:
        p = CmpPredicate::le;
        break;
      default:
        break;
      }
    } else if (cmp.getLhs() != v) {
      continue;
    }
    auto k = other.getDefiningOp<ConstantOp>();
    if (!k)
      continue;
    llvm::APInt c = k.getValue().sextOrTrunc(128);
    auto atMost = [&](const llvm::APInt &x) {
      if (x.slt(hi))
        hi = x;
    };
    auto atLeast = [&](const llvm::APInt &x) {
      if (x.sgt(lo))
        lo = x;
    };
    switch (p) {
    case CmpPredicate::lt:
      atMost(c - 1);
      break;
    case CmpPredicate::le:
      atMost(c);
      break;
    case CmpPredicate::gt:
      atLeast(c + 1);
      break;
    case CmpPredicate::ge:
      atLeast(c);
      break;
    case CmpPredicate::eq:
      atMost(c);
      atLeast(c);
      break;
    case CmpPredicate::ne:
      break;
    }
  }
}

// The name a function's argument has in the source, from its location.
std::string argName(mlir::func::FuncOp f, unsigned i) {
  if (auto n = mlir::dyn_cast<mlir::NameLoc>(f.getArgument(i).getLoc()))
    return n.getName().str();
  return "";
}

} // namespace

void resolveFacts(mlir::ModuleOp module, bool trusted) {
  mlir::MLIRContext *ctx = module.getContext();
  Goals goals{ctx};
  mlir::Builder b(ctx);
  llvm::SmallVector<mlir::Attribute> resolved;
  using Class = Goals::Class;
  // A module that checks contracts as it runs keeps no facts: the checks are
  // there because a contract they rest on, an extern's say, may be false,
  // and LLVM would fold a check away from the very fact it checks.
  const bool checks = module
                          .walk([](mlir::Operation *op) {
                            return mlir::isa<contract::CheckOp>(op)
                                       ? mlir::WalkResult::interrupt()
                                       : mlir::WalkResult::advance();
                          })
                          .wasInterrupted();
  auto keeps = [&](Class c) {
    return !checks && (c == Class::Proved || (c == Class::Trusted && trusted));
  };
  auto record = [&](llvm::StringRef kind, Class c,
                    llvm::ArrayRef<mlir::Attribute> items,
                    llvm::ArrayRef<mlir::Attribute> ids, Location loc,
                    mlir::func::FuncOp fn, std::optional<unsigned> arg,
                    bool whole = false) {
    llvm::SmallVector<mlir::NamedAttribute> e{
        b.getNamedAttr("kind", b.getStringAttr(kind)),
        b.getNamedAttr("class", b.getStringAttr(className(c))),
        b.getNamedAttr("kept", b.getBoolAttr(keeps(c))),
        b.getNamedAttr("goals", b.getArrayAttr(ids)),
        b.getNamedAttr("loc", loc),
        b.getNamedAttr("function", b.getStringAttr(fn.getSymName()))};
    // A fact about the function as a whole, rather than one op or
    // parameter in it, goes on its subprogram in debug info (#658).
    if (whole)
      e.push_back(b.getNamedAttr("about", b.getStringAttr("function")));
    if (!items.empty())
      e.push_back(b.getNamedAttr("trusted", b.getArrayAttr(items)));
    if (arg) {
      e.push_back(b.getNamedAttr("arg", b.getI64IntegerAttr(*arg)));
      e.push_back(b.getNamedAttr("name", b.getStringAttr(argName(fn, *arg))));
    }
    resolved.push_back(b.getDictionaryAttr(e));
  };

  // The goals each kept `apart` fact rests on, for `independent` below.
  llvm::DenseMap<mlir::Operation *, llvm::SmallVector<mlir::Attribute>>
      apartGoals;
  // The overlap goals each function's `pia.apart` rests on, at every call
  // of it in the module, by the name IRGen gave both.
  llvm::StringMap<llvm::SmallVector<mlir::Operation *>> overlaps;
  module.walk([&](contract::ObligationOp o) {
    if (auto of = o->getAttrOfType<mlir::StringAttr>("pia.apart_of"))
      overlaps[of.getValue()].push_back(o);
  });

  for (auto fn : module.getOps<mlir::func::FuncOp>()) {
    if (fn.isExternal())
      continue;
    // `nowrap`: an arithmetic op proved to fit its type cannot wrap.
    fn.walk([&](mlir::Operation *op) {
      OverflowMode mode;
      if (auto a = mlir::dyn_cast<AddOp>(op))
        mode = a.getOverflow();
      else if (auto a = mlir::dyn_cast<SubOp>(op))
        mode = a.getOverflow();
      else if (auto a = mlir::dyn_cast<MulOp>(op))
        mode = a.getOverflow();
      else if (auto a = mlir::dyn_cast<ShlOp>(op))
        mode = a.getOverflow();
      else
        return;
      if (mode != OverflowMode::proof)
        return;
      llvm::SmallVector<mlir::Attribute> ids, items;
      if (op->hasAttr("pia.goal"))
        ids.push_back(goals.id(op));
      Class c = Goals::classOf(op, items);
      if (keeps(c))
        op->setAttr(kFact,
                    b.getDictionaryAttr(
                        {b.getNamedAttr("kind", b.getStringAttr("nowrap")),
                         b.getNamedAttr("goals", b.getArrayAttr(ids))}));
      record("nowrap", c, items, ids, op->getLoc(), fn, std::nullopt);
    });
    // `apart`: every call proved the marked buffers apart.
    auto marks = fn->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.apart");
    auto name = fn->getAttrOfType<mlir::StringAttr>("pia.apart_name");
    if (!marks)
      continue;
    // The weakest class among the goals at its calls.
    llvm::SmallVector<mlir::Attribute> ids, items;
    Class c = name ? Class::Proved : Class::Unproved;
    if (name)
      for (mlir::Operation *o : overlaps.lookup(name.getValue())) {
        if (o->hasAttr("pia.goal"))
          ids.push_back(goals.id(o));
        c = std::max(c, Goals::classOf(o, items));
      }
    llvm::ArrayRef<int64_t> m = marks.asArrayRef();
    for (int64_t i : m.drop_front())
      if (i >= 0 && i < int64_t(fn.getNumArguments()))
        record("apart", c, items, ids, fn.getArgument(i).getLoc(), fn,
               unsigned(i));
    if (!keeps(c))
      fn->removeAttr("pia.apart");
    else
      apartGoals[fn.getOperation()] = ids;
    fn->removeAttr("pia.apart_name");
  }
  ctx->getOrLoadDialect<mlir::LLVM::LLVMDialect>();
  // `disjoint` (#807): two accesses of one buffer that the verifier's
  // probe showed never touch the same element, in any iterations of the
  // loops around them (verify/Accesses.h). Each access gets its own alias
  // scope, and the `noalias` scopes of those it never meets, so LLVM
  // need not check at run time that they overlap. Each scope is declared
  // at the function's entry, so that, inlined into a loop, it holds for
  // one call, as the probe showed, and not across calls. A probe rests
  // only on proved goals (probeAccesses), so its fact is proved; a pair
  // not shown apart has no fact at all.
  for (auto fn : module.getOps<mlir::func::FuncOp>()) {
    auto pairs = fn->getAttrOfType<mlir::ArrayAttr>("pia.disjoint");
    if (!pairs)
      continue;
    fn->removeAttr("pia.disjoint");
    // A tag names a class of accesses at the same index, which share one
    // scope (raiseAccessProbes).
    llvm::DenseMap<int64_t, llvm::SmallVector<mlir::Operation *>> byTag;
    fn.walk([&](mlir::Operation *op) {
      if (auto t = op->getAttrOfType<mlir::IntegerAttr>("pia.access"))
        byTag[t.getInt()].push_back(op);
    });
    auto domain = mlir::LLVM::AliasScopeDomainAttr::get(
        ctx, b.getStringAttr(fn.getSymName()));
    llvm::MapVector<int64_t, mlir::LLVM::AliasScopeAttr> scopes;
    llvm::DenseMap<int64_t, llvm::SetVector<mlir::Attribute>> apart;
    auto scopeOf = [&](int64_t tag) {
      auto [it, fresh] = scopes.try_emplace(tag);
      if (fresh)
        it->second = mlir::LLVM::AliasScopeAttr::get(
            domain, b.getStringAttr("access " + llvm::Twine(scopes.size())));
      return it->second;
    };
    // A probe has the function's values by their types alone.
    llvm::SmallVector<mlir::Attribute> items;
    Class c = Goals::classOfFunction(fn, items);
    for (auto e : pairs.getAsRange<mlir::DictionaryAttr>()) {
      int64_t x = e.getAs<mlir::IntegerAttr>("a").getInt();
      int64_t y = e.getAs<mlir::IntegerAttr>("b").getInt();
      if (byTag.lookup(x).empty() || byTag.lookup(y).empty())
        continue;
      if (keeps(c)) {
        apart[x].insert(scopeOf(y));
        apart[y].insert(scopeOf(x));
      }
      auto ids = e.getAs<mlir::ArrayAttr>("goals");
      record("disjoint", c, items, ids.getValue(), byTag[y].front()->getLoc(),
             fn, std::nullopt);
    }
    mlir::OpBuilder at(&fn.front(), fn.front().begin());
    for (auto &[tag, scope] : scopes) {
      for (mlir::Operation *op : byTag[tag]) {
        op->setAttr(kAliasScopes, b.getArrayAttr({scope}));
        op->setAttr(kNoAliasScopes, b.getArrayAttr(apart[tag].getArrayRef()));
      }
      make<mlir::LLVM::NoAliasScopeDeclOp>(at, fn.getLoc(), scope);
    }
  }
  // `independent` (#806): a loop no two iterations of which touch one
  // element of a buffer, one of them writing it, by its probes. When it
  // touches more than one buffer, each buffer it writes must also be
  // proved apart from the others (`apart`, above), and the fact rests on
  // those goals too. Each of its loads and stores joins an access group,
  // which the loop names in `llvm.loop.parallel_accesses`, so LLVM
  // vectorises it with no check that its iterations depend on each other.
  for (auto fn : module.getOps<mlir::func::FuncOp>()) {
    auto loops = fn->getAttrOfType<mlir::ArrayAttr>("pia.independent");
    if (!loops)
      continue;
    fn->removeAttr("pia.independent");
    llvm::DenseMap<int64_t, mlir::scf::ForOp> byTag;
    fn.walk([&](mlir::scf::ForOp l) {
      if (auto t = l->getAttrOfType<mlir::IntegerAttr>("pia.loop"))
        byTag[t.getInt()] = l;
    });
    // The buffers proved apart, by argument, after the `apart` step.
    llvm::SmallDenseSet<int64_t> apartArgs;
    if (auto marks = fn->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.apart"))
      for (int64_t i : marks.asArrayRef().drop_front())
        apartArgs.insert(i);
    for (auto e : loops.getAsRange<mlir::DictionaryAttr>()) {
      mlir::scf::ForOp l =
          byTag.lookup(e.getAs<mlir::IntegerAttr>("loop").getInt());
      if (!l)
        continue;
      llvm::SmallVector<mlir::Operation *> accesses;
      llvm::SetVector<Value> buffers, written;
      l.getBody()->walk([&](mlir::Operation *op) {
        if (auto load = mlir::dyn_cast<LoadOp>(op)) {
          accesses.push_back(op);
          buffers.insert(load.getBuffer());
        } else if (auto store = mlir::dyn_cast<StoreOp>(op)) {
          accesses.push_back(op);
          buffers.insert(store.getBuffer());
          written.insert(store.getBuffer());
        }
      });
      llvm::SmallVector<mlir::Attribute> ids(
          e.getAs<mlir::ArrayAttr>("goals").getValue());
      llvm::SmallVector<mlir::Attribute> items;
      Class c = Goals::classOfFunction(fn, items);
      if (buffers.size() > 1) {
        for (Value w : written) {
          auto arg = mlir::dyn_cast<mlir::BlockArgument>(w);
          if (!arg || !apartArgs.contains(arg.getArgNumber()))
            c = Class::Unproved;
        }
        // And on what `apart` rests on: the overlap goals at the calls.
        auto rest = apartGoals.lookup(fn.getOperation());
        ids.append(rest.begin(), rest.end());
      }
      record("independent", c, items, ids, l.getLoc(), fn, std::nullopt);
      if (!keeps(c))
        continue;
      auto group = mlir::LLVM::AccessGroupAttr::get(ctx);
      for (mlir::Operation *op : accesses) {
        llvm::SmallVector<mlir::Attribute> groups;
        if (auto old = op->getAttrOfType<mlir::ArrayAttr>(kAccessGroups))
          groups.append(old.begin(), old.end());
        groups.push_back(group);
        op->setAttr(kAccessGroups, b.getArrayAttr(groups));
      }
      l->setAttr(mlir::LLVM::getLoopAnnotationAttrName(),
                 mlir::LLVM::LoopAnnotationAttr::get(ctx, {}, {}, {}, {}, {},
                                                     {}, {}, {}, {}, {}, {}, {},
                                                     {}, 0, {}, {}, {group}));
    }
  }
  module.walk([](mlir::Operation *op) { op->removeAttr("pia.loop"); });
  module.walk([](mlir::Operation *op) { op->removeAttr("pia.access"); });

  // The calls of each function in this module, for `assume` below.
  llvm::StringMap<llvm::SmallVector<mlir::Operation *>> calls;
  module.walk([&](mlir::func::CallOp call) {
    calls[call.getCallee()].push_back(call);
  });
  // `ends`: every goal raised in the function was proved, so each `while`
  // loop's `decreases` goal and each recursive call's (docs/verifier.md,
  // "Termination"), and whatever invariants those proofs used; a `for`
  // loop always ends. A loop with no measure has a skipped goal, which
  // drops the fact. Listed after the facts above.
  for (auto fn : module.getOps<mlir::func::FuncOp>()) {
    // Spec functions, lemmas and axioms never run (eraseContracts).
    if (fn.isExternal() || fn->hasAttr(PiaDialect::getSpecAttrName()) ||
        fn->hasAttr(PiaDialect::getLemmaAttrName()) ||
        fn->hasAttr(PiaDialect::getAxiomAttrName()))
      continue;
    llvm::SmallVector<mlir::Attribute> ids, items;
    // The weakest class among every op the verifier raised a goal at:
    // obligations, and the loops, measures and calls that termination
    // goals are raised at.
    Class c = Class::Proved;
    fn.walk([&](mlir::Operation *op) {
      if (op == fn.getOperation() || !op->hasAttr("pia.goal"))
        return;
      ids.push_back(goals.id(op));
      c = std::max(c, Goals::classOf(op, items));
    });
    if (keeps(c))
      fn->setAttr(kFact, b.getDictionaryAttr(
                             {b.getNamedAttr("kind", b.getStringAttr("ends")),
                              b.getNamedAttr("goals", b.getArrayAttr(ids))}));
    record("ends", c, items, ids, fn.getLoc(), fn, std::nullopt, true);
    // The facts below rest on the function's values too, which what it calls
    // and its callers gave it, goal or no goal (#2532).
    c = std::max(c, Goals::classOfFunction(fn, items));

    // `unreachable` (#685): a `match` arm or error handler the verifier's
    // probe showed cannot run, from the function's code, contracts and
    // earlier goals, so on every goal in it as `ends` is. Its `if` takes
    // the other arm, and the arm folds away.
    llvm::SmallVector<mlir::scf::IfOp> marked;
    fn.walk([&](mlir::scf::IfOp op) {
      if (op->hasAttr("pia.dead_arms"))
        marked.push_back(op);
    });
    for (mlir::scf::IfOp op : marked) {
      llvm::ArrayRef<int64_t> arms =
          op->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.dead_arms")
              .asArrayRef();
      op->removeAttr("pia.dead_arms");
      // Both arms dead: the `if` itself cannot run, which its caller's
      // facts already say; nothing to choose.
      if (arms.size() != 1 || (arms[0] == 1 && op.getElseRegion().empty()))
        continue;
      // And on the contracts its probe assumed.
      llvm::SmallVector<mlir::Attribute> armItems(items);
      Class armClass = c;
      if (Goals::take(op, "pia.trusted", armItems))
        armClass = std::max(armClass, Class::Trusted);
      if (keeps(armClass)) {
        mlir::OpBuilder at(op);
        op.getConditionMutable().assign(make<mlir::arith::ConstantOp>(
            at, op.getLoc(), at.getBoolAttr(arms[0] == 1)));
      }
      record("unreachable", armClass, armItems, ids, op.getLoc(), fn,
             std::nullopt);
    }

    // `assume` (#682): a conjunct of a `requires` or an invariant that names
    // a length or a bound, such as `len xs % 4 = 0` or `n > 0`, becomes
    // `llvm.assume` where the contract stands, for what LLVM cannot find
    // again: a trip count's divisor, or that a loop runs at least once.
    // An invariant rests on its own goals. A `requires` rests on the goals
    // at each call of the function in this module, as the facts proved
    // in its body already do for callers elsewhere.
    llvm::SmallVector<mlir::Operation *> contracts;
    fn.walk([&](mlir::Operation *op) {
      if (mlir::isa<contract::RequiresOp>(op) &&
          op->getParentOp() == fn.getOperation())
        contracts.push_back(op);
      else if (mlir::isa<contract::InvariantOp>(op))
        contracts.push_back(op);
    });
    llvm::StringSet<> assumed;
    // What the function's callers in this module proved of its arguments.
    auto atCalls = [&](llvm::SmallVectorImpl<mlir::Attribute> &ids,
                       llvm::SmallVectorImpl<mlir::Attribute> &items) {
      Class c = Class::Proved;
      for (mlir::Operation *call : calls.lookup(fn.getSymName())) {
        if (call->hasAttr("pia.goal"))
          ids.push_back(goals.id(call));
        c = std::max(c, Goals::classOf(call, items));
      }
      return c;
    };
    for (mlir::Operation *op : contracts) {
      llvm::SmallVector<mlir::Attribute> ids, items;
      Class c = Class::Proved;
      if (mlir::isa<contract::RequiresOp>(op)) {
        c = atCalls(ids, items);
      } else {
        if (op->hasAttr("pia.goal"))
          ids.push_back(goals.id(op));
        c = Goals::classOf(op, items);
      }
      llvm::SmallVector<Value> parts;
      conjuncts(op->getOperand(0), parts);
      mlir::OpBuilder at(op);
      at.setInsertionPointAfter(op);
      for (Value part : parts) {
        bool names = false;
        llvm::DenseSet<Value> seen;
        // An invariant often repeats a `requires`, as the same value.
        if (!assumable(part, names, seen) || !names)
          continue;
        std::string key;
        llvm::raw_string_ostream os(key);
        keyOf(part, os);
        if (!assumed.insert(key).second)
          continue;
        if (keeps(c))
          make<mlir::LLVM::AssumeOp>(at, part.getLoc(), part);
        record("assume", c, items, ids, part.getLoc(), fn, std::nullopt);
      }
    }

    // `range` (#680): an argument or result of a range type narrower than
    // its storage, such as `int{0..99}`, holds a value in the range. An
    // argument's rests on the goals at its calls in this module, which
    // proved each value converted into the range, as a `requires` does; a
    // result's on every goal of the function, any of which may be the one
    // that keeps the value in range.
    for (unsigned i = 0; i < fn.getNumArguments(); ++i) {
      auto range = rangeOf(fn.getArgumentTypes()[i]);
      if (!range)
        continue;
      llvm::SmallVector<mlir::Attribute> argIds, argItems;
      Class ac = atCalls(argIds, argItems);
      if (keeps(ac))
        fn.setArgAttr(i, mlir::LLVM::LLVMDialect::getRangeAttrName(), *range);
      record("range", ac, argItems, argIds, fn.getArgument(i).getLoc(), fn, i);
    }
    // `dereferenceable` (#679): a `requires` such as `len xs >= 8` says
    // how many elements a buffer argument has at least, which its C entry
    // point tells LLVM. It rests on the goals at the calls in this module,
    // as the `requires` does.
    std::map<unsigned, llvm::APInt> least;
    fn.walk([&](contract::RequiresOp req) {
      if (req->getParentOp() != fn.getOperation())
        return;
      llvm::SmallVector<Value> parts;
      conjuncts(req->getOperand(0), parts);
      for (Value part : parts) {
        auto cmp = part.getDefiningOp<CmpOp>();
        if (!cmp)
          continue;
        for (Value side : {cmp.getLhs(), cmp.getRhs()}) {
          Value of = side;
          if (auto from = of.getDefiningOp<FromIndexOp>())
            of = from->getOperand(0);
          auto len = of.getDefiningOp<LenOp>();
          auto buf =
              len ? mlir::dyn_cast<mlir::BlockArgument>(len->getOperand(0))
                  : nullptr;
          if (!buf || buf.getOwner()->getParentOp() != fn.getOperation())
            continue;
          llvm::APInt lo(128, 0), hi = llvm::APInt::getSignedMaxValue(128);
          auto it = least.find(buf.getArgNumber());
          if (it != least.end())
            lo = it->second;
          boundsOn(part, side, lo, hi);
          least[buf.getArgNumber()] = lo;
        }
      }
    });
    llvm::SmallVector<int64_t> minLength(fn.getNumArguments(), 0);
    for (auto &[i, lo] : least) {
      if (lo.isZero() || lo.getActiveBits() > 62)
        continue;
      llvm::SmallVector<mlir::Attribute> argIds, argItems;
      Class ac = atCalls(argIds, argItems);
      if (keeps(ac)) {
        minLength[i] = lo.getZExtValue();
        fn->setAttr(kMinLength, b.getDenseI64ArrayAttr(minLength));
      }
      record("dereferenceable", ac, argItems, argIds,
             fn.getArgument(i).getLoc(), fn, i);
    }

    // A load's rests on every goal of the function too: what its value
    // was proved to be is what the function's proofs assumed of it.
    bool loads = false;
    fn.walk([&](LoadOp load) {
      auto range = rangeOf(load.getType());
      if (!range)
        return;
      loads = true;
      if (keeps(c))
        load->setAttr(kRange, *range);
    });
    if (loads)
      record("load_range", c, items, ids, fn.getLoc(), fn, std::nullopt, true);
    // An `ensures` that bounds the result, such as `result <= 100`,
    // narrows it, at every return.
    std::optional<llvm::APInt> lo, hi;
    if (fn.getNumResults() == 1)
      if (auto t = mlir::dyn_cast<IntType>(fn.getResultTypes()[0])) {
        bool first = true;
        fn.walk([&](mlir::func::ReturnOp ret) {
          llvm::APInt l = t.getLo().sextOrTrunc(128),
                      h = t.getHi().sextOrTrunc(128);
          for (mlir::Operation &op : *ret->getBlock())
            if (auto e = mlir::dyn_cast<contract::EnsuresOp>(op))
              boundsOn(e->getOperand(0), ret.getOperand(0), l, h);
          lo = first || l.slt(*lo) ? l : *lo;
          hi = first || h.sgt(*hi) ? h : *hi;
          first = false;
        });
      }
    if (fn.getNumResults() == 1)
      if (auto range = rangeOf(fn.getResultTypes()[0], lo, hi)) {
        if (keeps(c))
          fn.setResultAttr(0, mlir::LLVM::LLVMDialect::getRangeAttrName(),
                           *range);
        record("range", c, items, ids, fn.getLoc(), fn, std::nullopt, true);
      }
  }
  // `ensures` (#684): what a callee's `ensures` says of its result is a
  // fact after each call, as `llvm.assume`, so a range or a relation the
  // callee proved survives a call too big to inline, and one into another
  // module, which no inliner sees through. Only parts that code can
  // compute from the call's arguments and results (`transferable`). The
  // fact rests on the callee's proof: its own goals for a function of this
  // module, its module's for an import (ADR 0098, section 5), and is
  // trusted for an extern's contract or a lowering not proved.
  {
    llvm::SmallVector<mlir::func::CallOp> sites;
    module.walk([&](mlir::func::CallOp call) {
      auto caller = call->getParentOfType<mlir::func::FuncOp>();
      if (caller && !caller.isExternal() &&
          !caller->hasAttr(PiaDialect::getImportAttrName()) &&
          !caller->hasAttr(PiaDialect::getSpecAttrName()) &&
          !caller->hasAttr(PiaDialect::getLemmaAttrName()) &&
          !caller->hasAttr("pia.generic_proof"))
        sites.push_back(call);
    });
    for (mlir::func::CallOp call : sites) {
      auto callee = module.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
      // Only a callee whose body LLVM does not see: an import, whose code
      // is in its own module's object, or an extern. A callee of this
      // module is inlined or analysed whole by LLVM, which finds its
      // result's range again, and an assume left in an inlined body only
      // keeps LLVM from calling its caller free of side effects.
      if (!callee || callee.isExternal() || call.getNumResults() == 0 ||
          (!callee->hasAttr(PiaDialect::getImportAttrName()) &&
           !callee->hasAttr("pia.extern")) ||
          callee->hasAttr(PiaDialect::getSpecAttrName()) ||
          callee->hasAttr(PiaDialect::getLemmaAttrName()) ||
          callee->hasAttr(PiaDialect::getAxiomAttrName()) ||
          callee->hasAttr("pia.import_ghost") ||
          callee->hasAttr("pia.target_value"))
        continue;
      // One return, at the end of the body, whose operands are the
      // results the `ensures` speaks of.
      mlir::Block &entry = callee.getBody().front();
      auto ret = mlir::dyn_cast<mlir::func::ReturnOp>(entry.getTerminator());
      if (!ret || ret.getNumOperands() != call.getNumResults())
        continue;
      llvm::DenseMap<Value, unsigned> results;
      for (auto [i, r] : llvm::enumerate(ret.getOperands()))
        results.try_emplace(r, unsigned(i));
      llvm::SmallVector<contract::EnsuresOp> ensures(
          entry.getOps<contract::EnsuresOp>());
      if (ensures.empty())
        continue;
      // The callee's class: an extern's contract is trusted, and so is an
      // import's that its interface marks `@trusted`; any other import's
      // was proved in its module, which its certificate stands for (ADR
      // 0098, section 5).
      llvm::SmallVector<mlir::Attribute> items, ids;
      Class c = Goals::classOfFunction(callee, items);
      auto caller = call->getParentOfType<mlir::func::FuncOp>();
      mlir::OpBuilder at(call);
      at.setInsertionPointAfter(call);
      mlir::IRMapping map;
      for (auto [arg, operand] :
           llvm::zip(entry.getArguments(), call.getOperands()))
        map.map(arg, operand);
      for (auto [r, i] : results)
        map.map(r, call.getResult(i));
      // Clones `v`'s ops after the call, in order, operands first.
      std::function<Value(Value)> copy = [&](Value v) -> Value {
        if (Value done = map.lookupOrNull(v))
          return done;
        mlir::Operation *op = v.getDefiningOp();
        for (Value o : op->getOperands())
          copy(o);
        mlir::Operation *clone = at.clone(*op, map);
        return clone->getResult(
            mlir::cast<mlir::OpResult>(v).getResultNumber());
      };
      for (contract::EnsuresOp e : ensures) {
        llvm::SmallVector<Value> parts;
        conjuncts(e.getPredicate(), parts);
        for (Value part : parts) {
          bool names = false;
          llvm::DenseSet<Value> seen;
          if (!transferable(part, callee, results, names, seen) || !names)
            continue;
          if (keeps(c))
            make<mlir::LLVM::AssumeOp>(at, call.getLoc(), copy(part));
          record("ensures", c, items, ids, call.getLoc(), caller, std::nullopt);
        }
      }
    }
  }
  // A module with no facts carries no list, so its core IR says nothing
  // of facts.
  if (!resolved.empty())
    module->setAttr("pia.resolved_facts", b.getArrayAttr(resolved));
}

} // namespace pia::codegen
