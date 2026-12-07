#include "verify/Accesses.h"

#include <algorithm>
#include <optional>
#include <string>

#include "dialect/ContractDialect.h"
#include "dialect/PiaDialect.h"
#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/IRMapping.h"
#include "mlir/Interfaces/SideEffectInterfaces.h"
#include "mlir/Transforms/RegionUtils.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/Config/llvm-config.h"

namespace pia::verify {
namespace {

using mlir::OpBuilder;
using mlir::Operation;
using mlir::Type;
using mlir::Value;
namespace scf = mlir::scf;

template <typename OpTy, typename... Args>
OpTy make(OpBuilder &b, mlir::Location loc, Args &&...args) {
#if LLVM_VERSION_MAJOR >= 21
  return OpTy::create(b, loc, std::forward<Args>(args)...);
#else
  return b.create<OpTy>(loc, std::forward<Args>(args)...);
#endif
}

// One load or store, the `for` loops around it in its function (outermost
// first) and its index.
struct Access {
  Operation *op;
  llvm::SmallVector<scf::ForOp> loops;
  Value index;
  bool writes;
};

// The `for` loops around `op` up to `fn`, outermost first. None when
// something else stands between: a `while`, a spread, a loop placed on the
// GPU, or a region whose code runs elsewhere, since a probe models only
// the variables of plain `for` loops. An `if` is passed over: the probe
// then asks about more iterations than run, which is sound.
std::optional<llvm::SmallVector<scf::ForOp>> loopsAround(Operation *op,
                                                         Operation *fn) {
  llvm::SmallVector<scf::ForOp> loops;
  for (Operation *p = op->getParentOp(); p != fn; p = p->getParentOp()) {
    if (!p)
      return std::nullopt;
    if (auto f = mlir::dyn_cast<scf::ForOp>(p)) {
      if (f->hasAttr("pia.place"))
        return std::nullopt;
      loops.push_back(f);
      continue;
    }
    if (mlir::isa<scf::IfOp>(p))
      continue;
    return std::nullopt;
  }
  std::reverse(loops.begin(), loops.end());
  return loops;
}

// Whether `v` is computed, with no memory read, from `fn`'s parameters
// and the variables of `loops`: what a probe can compute again from its
// own parameters.
bool computable(Value v, mlir::func::FuncOp fn,
                llvm::ArrayRef<scf::ForOp> loops,
                llvm::DenseMap<Value, bool> &memo) {
  if (auto it = memo.find(v); it != memo.end())
    return it->second;
  bool ok = false;
  if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
    ok = arg.getOwner() == &fn.front() ||
         llvm::any_of(loops,
                      [&](scf::ForOp l) { return l.getInductionVar() == v; });
  } else {
    Operation *op = v.getDefiningOp();
    bool pure =
        op->getNumRegions() == 0 && op->getNumResults() == 1 &&
        (mlir::isa<LenOp>(op) ||
         (mlir::isPure(op) &&
          mlir::isa<PiaDialect, mlir::arith::ArithDialect>(op->getDialect())));
    memo[v] = false; // no cycles in SSA, but keep the walk finite
    ok = pure && llvm::all_of(op->getOperands(), [&](Value o) {
           return computable(o, fn, loops, memo);
         });
  }
  memo[v] = ok;
  return ok;
}

// Whether `x` and `y` compute the same value by the same ops from the
// same operands, so that two accesses at them meet in every iteration.
bool same(Value x, Value y, unsigned depth = 0) {
  if (x == y)
    return true;
  Operation *a = x.getDefiningOp(), *b = y.getDefiningOp();
  if (!a || !b || depth > 16 || a->getName() != b->getName() ||
      a->getAttrDictionary() != b->getAttrDictionary() ||
      a->getNumOperands() != b->getNumOperands() || a->getNumRegions() != 0 ||
      b->getNumRegions() != 0)
    return false;
  for (unsigned i = 0; i < a->getNumOperands(); ++i)
    if (!same(a->getOperand(i), b->getOperand(i), depth + 1))
      return false;
  return true;
}

// Whether a `requires` operand can be computed again in a probe: from the
// entry block's ops, which may read the buffers (unchanged in a probe,
// which writes nothing) and call spec functions, and quantify.
bool requirable(Value v, mlir::func::FuncOp fn,
                llvm::DenseMap<Value, bool> &memo) {
  if (auto it = memo.find(v); it != memo.end())
    return it->second;
  if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v))
    return memo[v] = arg.getOwner() == &fn.front();
  Operation *op = v.getDefiningOp();
  memo[v] = false;
  if (op->getBlock() != &fn.front())
    return false;
  auto module = fn->getParentOfType<mlir::ModuleOp>();
  bool ok = true;
  op->walk([&](Operation *inner) {
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(inner)) {
      auto callee = module.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
      if (!callee || !callee->hasAttr(PiaDialect::getSpecAttrName()))
        ok = false;
      return;
    }
    if (!mlir::isa<LoadOp, LenOp>(inner) && !mlir::isMemoryEffectFree(inner))
      ok = false;
  });
  if (!ok)
    return false;
  llvm::SetVector<Value> above;
  mlir::getUsedValuesDefinedAbove(op->getRegions(), above);
  for (Value o : op->getOperands())
    ok = ok && requirable(o, fn, memo);
  for (Value o : above)
    ok = ok && requirable(o, fn, memo);
  return memo[v] = ok;
}

// `v`'s computation again under the mapping `m`, at `b`.
Value cloneInto(Value v, mlir::IRMapping &m, OpBuilder &b) {
  if (Value x = m.lookupOrNull(v))
    return x;
  Operation *op = v.getDefiningOp();
  for (Value o : op->getOperands())
    cloneInto(o, m, b);
  if (op->getNumRegions()) {
    llvm::SetVector<Value> above;
    mlir::getUsedValuesDefinedAbove(op->getRegions(), above);
    for (Value o : above)
      cloneInto(o, m, b);
  }
  b.clone(*op, m);
  return m.lookup(v);
}

bool runs(mlir::func::FuncOp fn) {
  return !fn.isExternal() && !fn->hasAttr(PiaDialect::getSpecAttrName()) &&
         !fn->hasAttr(PiaDialect::getLemmaAttrName()) &&
         !fn->hasAttr(PiaDialect::getAxiomAttrName()) &&
         !fn->hasAttr("pia.generic_proof") && !fn->hasAttr("pia.witness_of") &&
         !fn->hasAttr("pia.lower") && !fn->hasAttr("pia.access_probe");
}

// A buffer whose elements are one machine value each, which become one
// load or store: an integer or a float.
bool scalarBuffer(Type t) {
  Type e;
  if (auto s = mlir::dyn_cast<SliceType>(t))
    e = s.getElementType();
  else if (auto a = mlir::dyn_cast<ArrayType>(t))
    e = a.getElementType();
  return e && mlir::isa<IntType, mlir::FloatType>(e);
}

// The probe that `a` and `b` never touch the same element: the function's
// parameters, then the variables of the `shared` loops around both, then
// each access's own loop variables; the function's `requires` and each
// loop's bounds; and the goal that the indices differ. With `distinct`,
// both are in the loop after the shared ones, at iterations that differ
// (#806); otherwise in any iterations at all (#807).
mlir::func::FuncOp makeProbe(mlir::ModuleOp module, mlir::func::FuncOp fn,
                             const Access &a, const Access &b,
                             llvm::StringRef name, unsigned shared,
                             bool distinct) {
  mlir::MLIRContext *ctx = module.getContext();
  OpBuilder at(ctx);
  at.setInsertionPointToEnd(module.getBody());
  llvm::SmallVector<Type> types(fn.getArgumentTypes());
  unsigned base = types.size();
  types.append(shared + (a.loops.size() - shared) + (b.loops.size() - shared),
               at.getIndexType());
  auto probe = make<mlir::func::FuncOp>(at, fn.getLoc(), name,
                                        at.getFunctionType(types, {}));
  probe.setPrivate();
  probe->setAttr("pia.access_probe", at.getUnitAttr());
  for (unsigned i = 0; i < base; ++i)
    if (mlir::DictionaryAttr d = fn.getArgAttrDict(i))
      probe.setArgAttrs(i, d);
  mlir::Block *entry = probe.addEntryBlock();
  at.setInsertionPointToStart(entry);

  mlir::IRMapping common;
  for (unsigned i = 0; i < base; ++i)
    common.map(fn.getArgument(i), entry->getArgument(i));
  llvm::DenseMap<Value, bool> memo;
  for (Operation &op : fn.front())
    if (auto r = mlir::dyn_cast<contract::RequiresOp>(op))
      if (requirable(r->getOperand(0), fn, memo))
        make<contract::RequiresOp>(at, r.getLoc(),
                                   cloneInto(r->getOperand(0), common, at));

  auto usize = IntType::get(ctx, llvm::APInt(128, 0),
                            llvm::APInt::getMaxValue(64).zext(128));
  auto number = [&](Value index, mlir::Location loc) -> Value {
    return make<FromIndexOp>(at, loc, usize, index);
  };
  auto require = [&](CmpPredicate p, Value x, Value y, mlir::Location loc) {
    make<contract::RequiresOp>(
        at, loc, make<CmpOp>(at, loc, at.getI1Type(), p, x, y).getResult());
  };
  // Binds `l`'s variable to `iv` within its bounds, and gives it as a number.
  auto bind = [&](mlir::IRMapping &m, scf::ForOp l, Value iv) {
    mlir::Location loc = l.getLoc();
    Value lo = number(cloneInto(l.getLowerBound(), m, at), loc);
    Value hi = number(cloneInto(l.getUpperBound(), m, at), loc);
    m.map(l.getInductionVar(), iv);
    Value n = number(iv, loc);
    require(CmpPredicate::ge, n, lo, loc);
    require(CmpPredicate::lt, n, hi, loc);
    return n;
  };
  for (unsigned j = 0; j < shared; ++j)
    bind(common, a.loops[j], entry->getArgument(base + j));
  llvm::SmallVector<Value, 2> firsts;
  auto side = [&](const Access &s, unsigned first) {
    mlir::IRMapping m = common;
    for (unsigned j = shared; j < s.loops.size(); ++j) {
      Value n = bind(m, s.loops[j], entry->getArgument(first + j - shared));
      if (j == shared)
        firsts.push_back(n);
    }
    return number(cloneInto(s.index, m, at), s.op->getLoc());
  };
  Value x = side(a, base + shared);
  Value y = side(b, base + shared + a.loops.size() - shared);
  if (distinct && firsts.size() == 2)
    require(CmpPredicate::ne, firsts[0], firsts[1],
            mlir::scf::ForOp(a.loops[shared]).getLoc());
  mlir::Location loc = b.op->getLoc();
  make<contract::AssertOp>(
      at, loc,
      make<CmpOp>(at, loc, at.getI1Type(), CmpPredicate::ne, x, y).getResult());
  make<mlir::func::ReturnOp>(at, loc);
  return probe;
}

} // namespace

std::vector<AccessProbe> raiseAccessProbes(mlir::ModuleOp module,
                                           unsigned perFunction) {
  std::vector<AccessProbe> probes;
  mlir::Builder b(module.getContext());
  int64_t tags = 0, loopTags = 0;
  llvm::SmallVector<mlir::func::FuncOp> fns;
  for (auto fn : module.getOps<mlir::func::FuncOp>())
    if (runs(fn))
      fns.push_back(fn);
  for (mlir::func::FuncOp fn : fns) {
    // The accesses of each buffer parameter a probe can model, in order.
    llvm::MapVector<Value, llvm::SmallVector<Access>> byBuffer;
    // Every load and store, and whether a probe can model it.
    llvm::DenseMap<Operation *, bool> modelled;
    fn.walk([&](Operation *op) {
      Value buffer, index;
      bool writes = false;
      if (auto l = mlir::dyn_cast<LoadOp>(op)) {
        buffer = l.getBuffer();
        index = l.getIndex();
      } else if (auto s = mlir::dyn_cast<StoreOp>(op)) {
        buffer = s.getBuffer();
        index = s.getIndex();
        writes = true;
      } else {
        return;
      }
      modelled[op] = false;
      auto arg = mlir::dyn_cast<mlir::BlockArgument>(buffer);
      if (!arg || arg.getOwner() != &fn.front() ||
          !scalarBuffer(buffer.getType()))
        return;
      auto loops = loopsAround(op, fn);
      if (!loops)
        return;
      // A loop's bounds may use only the loops around it.
      for (unsigned j = 0; j < loops->size(); ++j) {
        llvm::ArrayRef<scf::ForOp> outer(loops->begin(), j);
        llvm::DenseMap<Value, bool> boundMemo;
        if (!computable((*loops)[j].getLowerBound(), fn, outer, boundMemo) ||
            !computable((*loops)[j].getUpperBound(), fn, outer, boundMemo))
          return;
      }
      llvm::DenseMap<Value, bool> indexMemo;
      if (!computable(index, fn, *loops, indexMemo))
        return;
      modelled[op] = true;
      byBuffer[buffer].push_back({op, std::move(*loops), index, writes});
    });

    // Accesses at the same index touch the same elements, so they are one
    // class: a load and the store back to its element in
    // `a.[i] <- a.[i] + ...`. Probes ask about the first of each class.
    struct Classes {
      llvm::SmallVector<size_t> classOf, firsts;
      llvm::SmallVector<bool> written;
    };
    auto classify = [](llvm::ArrayRef<const Access *> accesses) {
      Classes c;
      for (size_t i = 0; i < accesses.size(); ++i) {
        size_t k = 0;
        while (k < c.firsts.size() &&
               !same(accesses[c.firsts[k]]->index, accesses[i]->index))
          ++k;
        if (k == c.firsts.size()) {
          c.firsts.push_back(i);
          c.written.push_back(false);
        }
        c.classOf.push_back(k);
        c.written[k] = c.written[k] || accesses[i]->writes;
      }
      return c;
    };

    // #807: pairs of classes of one buffer, in any iterations. Each class
    // gets one tag. A class left untagged would leave LLVM a pointer that
    // may alias both sides of a pair, which puts them back in one alias
    // set to check at run time.
    unsigned made = 0;
    for (auto &[buffer, accesses] : byBuffer) {
      llvm::SmallVector<const Access *> all;
      for (const Access &x : accesses)
        all.push_back(&x);
      Classes c = classify(all);
      if (c.firsts.size() < 2 ||
          llvm::none_of(c.written, [](bool w) { return w; }))
        continue;
      llvm::SmallVector<int64_t> tagOf;
      for (size_t k = 0; k < c.firsts.size(); ++k)
        tagOf.push_back(tags++);
      for (size_t i = 0; i < accesses.size(); ++i)
        accesses[i].op->setAttr(kAccessTag,
                                b.getI64IntegerAttr(tagOf[c.classOf[i]]));
      for (size_t x = 0; x < c.firsts.size() && made < perFunction; ++x)
        for (size_t y = x + 1; y < c.firsts.size() && made < perFunction; ++y) {
          if (!c.written[x] && !c.written[y])
            continue;
          AccessProbe p;
          p.fn = fn;
          p.probe = makeProbe(
              module, fn, accesses[c.firsts[x]], accesses[c.firsts[y]],
              (fn.getSymName() + "$disjoint$" + llvm::Twine(made++)).str(), 0,
              false);
          p.a = tagOf[x];
          p.b = tagOf[y];
          probes.push_back(p);
        }
    }

    // #806: each loop whose loads and stores a probe can all model, and
    // which writes, asks of every pair of classes of a buffer, one of them
    // written, a class with itself included, whether two different
    // iterations of the loop can touch one element. A loop with more
    // pairs than a loop's share of the budget asks none: its fact needs
    // them all.
    llvm::SmallVector<scf::ForOp> loops;
    fn.walk([&](scf::ForOp l) { loops.push_back(l); });
    unsigned loopsMade = 0;
    for (scf::ForOp l : loops) {
      if (loopsMade >= perFunction)
        break;
      auto around = loopsAround(l, fn);
      if (!around || l->hasAttr("pia.place"))
        continue;
      unsigned depth = around->size();
      bool ok = true;
      llvm::MapVector<Value, llvm::SmallVector<const Access *>> inside;
      l.getBody()->walk([&](Operation *op) {
        auto it = modelled.find(op);
        if (it == modelled.end())
          return;
        if (!it->second) {
          ok = false;
          return;
        }
        Value buffer = mlir::isa<LoadOp>(op)
                           ? mlir::cast<LoadOp>(op).getBuffer()
                           : mlir::cast<StoreOp>(op).getBuffer();
        for (const Access &x : byBuffer[buffer])
          if (x.op == op)
            inside[buffer].push_back(&x);
      });
      if (!ok || inside.empty())
        continue;
      llvm::SmallVector<std::pair<const Access *, const Access *>> pairs;
      bool writes = false;
      for (auto &[buffer, accesses] : inside) {
        Classes c = classify(accesses);
        for (size_t x = 0; x < c.firsts.size(); ++x)
          for (size_t y = x; y < c.firsts.size(); ++y)
            if (c.written[x] || c.written[y]) {
              writes = true;
              pairs.push_back({accesses[c.firsts[x]], accesses[c.firsts[y]]});
            }
      }
      if (!writes || pairs.size() > perFunction / 2 ||
          loopsMade + pairs.size() > perFunction)
        continue;
      int64_t tag = loopTags++;
      l->setAttr(kLoopTag, b.getI64IntegerAttr(tag));
      for (auto [x, y] : pairs) {
        AccessProbe p;
        p.fn = fn;
        p.loop = tag;
        p.probe = makeProbe(
            module, fn, *x, *y,
            (fn.getSymName() + "$independent$" + llvm::Twine(loopsMade++))
                .str(),
            depth, true);
        probes.push_back(p);
      }
    }
  }
  return probes;
}

} // namespace pia::verify
