#include "verify/Verifier.h"

#include <algorithm>
#include <chrono>
#include <functional>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <set>
#include <string>
#include <type_traits>
#include <unordered_map>
#include <utility>

#include "dialect/PiaDialect.h"
#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/Dialect/SMT/IR/SMTDialect.h"
#include "mlir/Dialect/SMT/IR/SMTOps.h"
#include "mlir/Dialect/SMT/IR/SMTTypes.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/Dominance.h"
#include "mlir/IR/Iterators.h"
#include "mlir/Target/SMTLIB/ExportSMTLIB.h"
#include "pia-solve/Signature.h"
#include "sema/Sema.h"
#include "sema/State.h"
#include "support/Cat.h"
#include "transforms/ScalarizeRecords.h"
#include "verify/Checks.h"
#include "verify/CoreFile.h"
#include "verify/Encoder.h"
#include "verify/GoalFile.h"
#include "verify/GoalKey.h"
#include "verify/Instances.h"
#include "verify/Jobs.h"
#include "verify/Presburger.h"
#include "verify/Queries.h"
#include "verify/Reindex.h"
#include "verify/Repeats.h"
#include "verify/Solve.h"
#include "verify/Strategy.h"
#include "verify/Triggers.h"
#include "verify/Varying.h"
#include "z3++.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/STLFunctionalExtras.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Config/llvm-config.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SaveAndRestore.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::verify {

namespace {

// Values in the bit-vector encoding are signed and wide enough for every
// exact intermediate. Sums and differences of 64-bit values need 66 bits,
// so the floor is 68. A product needs the bits of its exact range, which
// the operands' types bound: `u8 * u8` fits in 17 bits, while `u64 * u64`
// needs 130. So the width is chosen per function, from the products the
// function and its callees (whose contracts it encodes) can compute, rather than once
// for the whole module (docs/verifier.md, "Encoding").
constexpr unsigned kBaseWidth = 68;
constexpr unsigned kWideWidth = 132;

// The signed bits an exact product of values of these types can need.
unsigned productBits(Type lhs, Type rhs) {
  auto a = mlir::dyn_cast<IntType>(lhs), c = mlir::dyn_cast<IntType>(rhs);
  if (!a || !c) return kWideWidth;  // index operands: up to 2^64 - 1
  constexpr unsigned w = 2 * kBoundWidth + 2;
  APInt corners[2][2] = {{a.getLo().sextOrTrunc(w), a.getHi().sextOrTrunc(w)},
                         {c.getLo().sextOrTrunc(w), c.getHi().sextOrTrunc(w)}};
  unsigned bits = 0;
  for (const APInt &x : corners[0])
    for (const APInt &y : corners[1])
      bits = std::max(bits, (x * y).getSignificantBits());
  return bits;
}

// The type whose bounds hold v's values: the source of a widening
// conversion, else v's own.
IntType sourceType(Value v) {
  if (auto c = v.getDefiningOp<ConvertOp>())
    if (c.isWidening())
      if (auto from = mlir::dyn_cast<IntType>(c.getInput().getType()))
        return from;
  return mlir::dyn_cast<IntType>(v.getType());
}

// The exact ranges of what a function computes. Code's arithmetic has a goal
// that keeps each result in its type before it is used again, but a
// contract's has none (specOps), so there `a * b` is up to 2^128 for `u64`
// operands and a product by it needs 192 bits (#2078).
class ExactRanges {
public:
  // `spec` holds the operations with no such goal; without it, each is
  // taken for one.
  explicit ExactRanges(const llvm::DenseSet<Operation *> *spec) : spec_(spec) {}

  // A parameter that every goal of the function knows to lie in `r`.
  void bound(Value v, const Encoder::Interval &r) {
    auto type = mlir::dyn_cast<IntType>(v.getType());
    if (type)
      seen_.insert({v, Encoder::clip(r, Encoder::rangeOf(type))});
  }

  // The signed bits that the numbers computed so far need, and one more, so
  // that a number nothing is said of (Encoder::shiftedInWidth) may be larger
  // than all of them.
  unsigned bits() const { return bits_ + 1; }

  Encoder::Interval of(Value v) {
    auto type = mlir::dyn_cast<IntType>(v.getType());
    if (!type)
      return none();
    if (auto it = seen_.find(v); it != seen_.end())
      return it->second;
    Encoder::Interval r = computed(v, Encoder::rangeOf(type));
    unsigned need =
        std::max(r.first.getSignificantBits(), r.second.getSignificantBits());
    bits_ = std::max(bits_, need);
    // Too wide already, so what is made of it does not matter.
    if (need > kMaxWidth)
      r = Encoder::rangeOf(type);
    seen_.insert({v, r});
    return r;
  }

private:
  static Encoder::Interval none() {
    return {APInt(kRangeBits, 0), APInt(kRangeBits, 0)};
  }

  static Encoder::Interval either(const Encoder::Interval &a,
                                  const Encoder::Interval &c) {
    return {a.first.slt(c.first) ? a.first : c.first,
            a.second.sgt(c.second) ? a.second : c.second};
  }

  Encoder::Interval computed(Value v, const Encoder::Interval &type) {
    Operation *op = v.getDefiningOp();
    if (!op)
      return type;
    if (auto k = mlir::dyn_cast<ConstantOp>(op)) {
      APInt x = k.getValue().sextOrTrunc(kRangeBits);
      return {x, x};
    }
    if (auto o = mlir::dyn_cast<contract::OldOp>(op))
      return of(o.getOperand());
    auto wraps = [&](OverflowMode m) {
      return (m == OverflowMode::wrap || m == OverflowMode::saturate) &&
             !op->hasAttr("pia.exact");
    };
    if (auto c = mlir::dyn_cast<ConvertOp>(op)) {
      if (wraps(c.getOverflow()))
        return type;
      Encoder::Interval from = of(c.getInput());
      return exact(op) ? from : Encoder::clip(from, type);
    }
    if (auto s = mlir::dyn_cast<mlir::arith::SelectOp>(op))
      return either(of(s.getTrueValue()), of(s.getFalseValue()));
    if (auto i = mlir::dyn_cast<mlir::scf::IfOp>(op)) {
      if (!exact(op) || i.getElseRegion().empty())
        return type;
      unsigned n = mlir::cast<mlir::OpResult>(v).getResultNumber();
      return either(of(i.thenYield().getOperand(n)),
                    of(i.elseYield().getOperand(n)));
    }
    std::optional<OverflowMode> mode = arithMode(op);
    if (!mode)
      return type;
    Encoder::Interval a = of(op->getOperand(0)), c = of(op->getOperand(1));
    if (wraps(*mode) || !exact(op))
      return type;
    if (auto r = Encoder::exactRange(op, a, c, contractShift(op)))
      return *r;
    // A quotient or a remainder is no further from 0 than what is divided.
    APInt far =
        a.first.abs().ugt(a.second.abs()) ? a.first.abs() : a.second.abs();
    return {-far, far};
  }

  bool exact(Operation *op) const { return !spec_ || spec_->contains(op); }

  const llvm::DenseSet<Operation *> *spec_;
  llvm::DenseMap<Value, Encoder::Interval> seen_;
  unsigned bits_ = 0;
};

// The signed bits that a number in `f` needs where no goal bounds it.
// The bounds on parameters that every goal of `f` assumes: the leading
// conjuncts of its first `requires` that compare a parameter with a
// constant, as in `requires n <= 16 && len a = n * n * n`. A goal inside that
// `requires` assumes the conjuncts to its left, and every other goal assumes
// all of it, so none of them meets a parameter outside its bound. Only for
// the function whose goals are encoded, and not for a spec function, whose
// definition a caller may unfold at arguments that break its `requires`
// (#2202).
llvm::SmallVector<std::pair<Value, Encoder::Interval>>
requiredBounds(mlir::func::FuncOp f) {
  llvm::SmallVector<std::pair<Value, Encoder::Interval>> out;
  if (f.isExternal() || f->hasAttr("pia.spec"))
    return out;
  contract::RequiresOp first;
  for (Operation &op : f.getBody().front())
    if (auto r = mlir::dyn_cast<contract::RequiresOp>(op)) {
      first = r;
      break;
    }
  if (!first)
    return out;
  auto constant = [](Value v) -> std::optional<APInt> {
    if (auto k = v.getDefiningOp<ConstantOp>())
      return k.getValue().sextOrTrunc(kRangeBits);
    return std::nullopt;
  };
  auto parameter = [&](Value v) {
    auto a = mlir::dyn_cast<mlir::BlockArgument>(v);
    return a && a.getOwner() == &f.getBody().front() &&
           mlir::isa<IntType>(v.getType());
  };
  // One conjunct: `x op c` or `c op x` with x a parameter; false when it is
  // anything else, which ends the leading ones.
  auto one = [&](Value c) {
    auto cmp = c.getDefiningOp<CmpOp>();
    if (!cmp)
      return false;
    Value x = cmp.getLhs(), y = cmp.getRhs();
    CmpPredicate p = cmp.getPredicate();
    if (!parameter(x)) {
      std::swap(x, y);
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
    }
    std::optional<APInt> k = constant(y);
    if (!parameter(x) || !k)
      return false;
    Encoder::Interval r = Encoder::rangeOf(mlir::cast<IntType>(x.getType()));
    APInt one(kRangeBits, 1);
    switch (p) {
    case CmpPredicate::lt:
      r.second = *k - one;
      break;
    case CmpPredicate::le:
      r.second = *k;
      break;
    case CmpPredicate::gt:
      r.first = *k + one;
      break;
    case CmpPredicate::ge:
      r.first = *k;
      break;
    case CmpPredicate::eq:
      r = {*k, *k};
      break;
    default:
      return false;
    }
    if (r.first.sgt(r.second))
      return false;
    out.push_back({x, r});
    return true;
  };
  // The conjuncts in the order they are assumed, until one is not a bound.
  std::function<bool(Value)> walk = [&](Value c) {
    if (auto a = c.getDefiningOp<mlir::arith::AndIOp>())
      return walk(a.getLhs()) && walk(a.getRhs());
    return one(c);
  };
  walk(first.getPredicate());
  return out;
}

unsigned exactBits(mlir::func::FuncOp f, unsigned enough, bool own) {
  llvm::SmallVector<std::pair<Value, Encoder::Interval>> bounds;
  if (own)
    bounds = requiredBounds(f);
  auto measure = [&](const llvm::DenseSet<Operation *> *spec) {
    ExactRanges ranges(spec);
    for (auto &[v, r] : bounds)
      ranges.bound(v, r);
    f.walk([&](Operation *op) {
      if (arithMode(op))
        ranges.of(op->getResult(0));
    });
    return ranges.bits();
  };
  // Most functions compute nothing that wide, whichever part of them is a
  // contract, which takes longer to find.
  unsigned most = measure(nullptr);
  if (most <= enough)
    return most;
  llvm::DenseSet<Operation *> spec = specOps(f);
  return measure(&spec);
}

} // namespace

// `a << n` is counted up to the width of `a` itself, as in
// `x < 1 << bit_width x`, or to the end of n's type where that is further and
// at most 64: the literal 1 may have a type much smaller than x's.
unsigned contractShift(Operation *op) {
  unsigned width = shiftWidth(op);
  if (!mlir::isa<ShlOp>(op))
    return width;
  IntType n = sourceType(op->getOperand(1));
  if (n && !n.getHi().isNegative() && n.getHi().ule(64))
    return std::max<unsigned>(width, n.getHi().getZExtValue());
  return width;
}

unsigned encodingWidth(mlir::ModuleOp module, mlir::func::FuncOp fn,
                       mlir::SymbolTable *symbols) {
  unsigned need = 0, exact = 0;
  // The walk below meets every call of every function `fn` reaches, and a
  // module's lookupSymbol scans all its operations: in a file of a few
  // hundred functions, called for each of them, that made this a seventh
  // of verifying it (#878).
  auto calleeOf = [&](mlir::func::CallOp call) {
    mlir::StringAttr name = call.getCalleeAttr().getAttr();
    if (symbols)
      if (auto f = symbols->lookup<mlir::func::FuncOp>(name))
        return f;
    return module.lookupSymbol<mlir::func::FuncOp>(name);
  };
  llvm::SmallPtrSet<Operation *, 8> seen;
  llvm::SmallVector<mlir::func::FuncOp> work{fn};
  while (!work.empty()) {
    mlir::func::FuncOp f = work.pop_back_val();
    if (!seen.insert(f.getOperation()).second) continue;
    exact = std::max(exact, exactBits(f, std::max(exact, kBaseWidth), f == fn));
    f.walk([&](Operation *op) {
      if (auto m = mlir::dyn_cast<MulOp>(op))
        need = std::max(need, productBits(m.getLhs().getType(),
                                          m.getRhs().getType()));
      // `a << b` is a product with 2^b, b below a's storage width. The
      // operands are often widened to the result's type first, as in
      // `1usize << s` or a `k : int{0..2^24}` shifted where a usize is
      // expected; the values are still those of the constant or of the
      // narrower source, so their bounds decide the width (#1507).
      if (auto s = mlir::dyn_cast<ShlOp>(op)) {
        auto a = mlir::cast<IntType>(s.getLhs().getType());
        unsigned shift = a.getStorageWidth() - 1;
        if (auto b = sourceType(s.getRhs()))
          if (!b.getHi().isNegative() && b.getHi().ult(shift))
            shift = b.getHi().getZExtValue();
        unsigned bits;
        if (auto c = s.getLhs().getDefiningOp<ConstantOp>()) {
          bits = c.getValue().getSignificantBits();
        } else {
          IntType from = sourceType(s.getLhs());
          bits = std::max(from.getLo().getSignificantBits(),
                          from.getHi().getSignificantBits());
        }
        need = std::max(need, bits + shift);
      }
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
        if (auto callee = calleeOf(call))
          work.push_back(callee);
    });
  }
  // Two bits of headroom, as for sums: the exact result, then one more
  // operation on it before an overflow goal reduces it.
  unsigned width = need + 2 <= kBaseWidth ? kBaseWidth : kWideWidth;
  // What a contract computes is all there is, so it needs no headroom.
  while (width < exact)
    width += kWideWidth - kBaseWidth;
  return width;
}

namespace {

bool isConstantTerm(Value v) {
  Operation *def = v.getDefiningOp();
  return def &&
         mlir::isa<mlir::smt::BVConstantOp, mlir::smt::IntConstantOp>(def);
}

// What the query in `block` holds (QueryShape), counted on its ops rather
// than on its text, so a count is exact and costs one walk.
QueryShape shapeOf(mlir::Block &block) {
  QueryShape s;
  s.counted = true;
  auto count = [&](Operation *op) {
    if (mlir::isa<mlir::smt::DeclareFunOp, mlir::smt::YieldOp>(op))
      return;
    if (mlir::isa<mlir::smt::AssertOp>(op)) {
      ++s.asserts;
      return;
    }
    ++s.terms;
    if (mlir::isa<mlir::smt::ForallOp, mlir::smt::ExistsOp>(op)) {
      auto origin = op->getAttrOfType<mlir::StringAttr>(kOriginAttr);
      llvm::StringRef o = origin ? origin.getValue() : llvm::StringRef();
      if (o == kFromLaw)
        ++s.laws;
      else if (o == kFromSpec)
        ++s.specs;
      else if (o == kFromContract)
        ++s.contracts;
      else
        ++s.data;
    } else if (mlir::isa<mlir::smt::ArraySelectOp>(op)) {
      ++s.selects;
    } else if (mlir::isa<mlir::smt::ArrayStoreOp>(op)) {
      ++s.stores;
    } else if (mlir::isa<mlir::smt::ApplyFuncOp>(op)) {
      ++s.applies;
    } else if (mlir::isa<mlir::smt::BVMulOp, mlir::smt::IntMulOp,
                         mlir::smt::BVSDivOp, mlir::smt::BVUDivOp,
                         mlir::smt::BVSRemOp, mlir::smt::BVURemOp,
                         mlir::smt::BVSModOp, mlir::smt::IntDivOp,
                         mlir::smt::IntModOp>(op)) {
      if (llvm::count_if(op->getOperands(),
                         [](Value v) { return !isConstantTerm(v); }) > 1)
        ++s.nonlinear;
    } else if (mlir::isa<mlir::smt::BVAndOp, mlir::smt::BVOrOp,
                         mlir::smt::BVXOrOp, mlir::smt::BVNotOp,
                         mlir::smt::BVShlOp, mlir::smt::BVLShrOp,
                         mlir::smt::BVAShrOp>(op)) {
      ++s.bitOps;
    }
  };
  for (Operation &op : block)
    op.walk(count);
  return s;
}

// The export declares a sort only where an op produces a value of it, so
// a sort that appears only in a function's signature, such as `tag` in
// `label : tag -> u8`, is declared here, at the top of the query.
std::string declareSorts(const std::string &smtlib,
                         const std::set<std::string> &sorts) {
  if (sorts.empty())
    return smtlib;
  // One pass over the query for the sorts it declares, rather than a
  // search of the whole query for each sort: on big modules that search
  // was a sixth of encoding.
  constexpr llvm::StringLiteral kDecl = "(declare-sort ";
  llvm::StringSet<> declared;
  llvm::StringRef rest(smtlib);
  for (size_t at = rest.find(kDecl); at != llvm::StringRef::npos;
       at = rest.find(kDecl)) {
    rest = rest.drop_front(at + kDecl.size());
    // A quoted symbol, |a b|, may hold spaces.
    size_t end = rest.starts_with("|") ? rest.find('|', 1) + 1 : rest.find(' ');
    llvm::StringRef name = rest.take_front(end);
    if (rest.drop_front(name.size()).starts_with(" 0)"))
      declared.insert(name);
  }
  std::string missing;
  for (const std::string &so : sorts)
    if (!declared.contains(so))
      missing.append("(declare-sort ").append(so).append(" 0)\n");
  if (missing.empty()) return smtlib;
  size_t at = 0;
  if (llvm::StringRef(smtlib).starts_with(";")) at = smtlib.find('\n') + 1;
  std::string out;
  out.reserve(smtlib.size() + missing.size());
  out.append(smtlib, 0, at).append(missing).append(smtlib, at);
  return out;
}

// The sorts among `sorts` that the query in `block` names, or its datatype
// declarations `recs` do. Declaring a spec function notes the sorts of its
// signature, and a query drops the functions it declared and did not use,
// so without this it declared sorts that nothing in it names.
std::set<std::string> sortsNamed(mlir::Block &block, const std::string &recs,
                                 const std::set<std::string> &sorts) {
  std::set<std::string> named;
  llvm::DenseSet<Type> seen;
  auto note = [&](Type t) {
    if (!seen.insert(t).second)
      return;
    t.walk([&](mlir::smt::SortType s) {
      named.insert(s.getIdentifier().getValue().str());
    });
  };
  block.walk([&](Operation *op) {
    for (Type t : op->getResultTypes())
      note(t);
    for (mlir::Region &region : op->getRegions())
      for (mlir::Block &inner : region)
        for (Type t : inner.getArgumentTypes())
          note(t);
  });
  std::set<std::string> out;
  for (const std::string &s : sorts)
    if (named.count(s) || recs.find(s) != std::string::npos)
      out.insert(s);
  return out;
}

// The query with the declarations of its datatypes (ADR 0047) after its
// sorts, which their fields may use, and before anything that uses them.
std::string withDatatypes(const std::string &smtlib, const std::string &decls) {
  if (decls.empty()) return smtlib;
  size_t at = 0;
  while (at < smtlib.size()) {
    llvm::StringRef rest(smtlib.data() + at, smtlib.size() - at);
    if (!rest.starts_with(";") && !rest.starts_with("(declare-sort ")) break;
    size_t end = smtlib.find('\n', at);
    at = end == std::string::npos ? smtlib.size() : end + 1;
  }
  std::string out;
  out.reserve(smtlib.size() + decls.size());
  out.append(smtlib, 0, at).append(decls).append(smtlib, at);
  return out;
}

// Each axiom's assertion as `(assert (! <fact> :named |T.a|))`: the
// export cannot name an assertion, so the k-th top-level assert, counted
// as the export prints them, gets the name its AssertOp carries.
std::string nameAxioms(const std::string &smtlib,
                       const std::map<unsigned, std::string> &names) {
  if (names.empty()) return smtlib;
  std::string out;
  size_t pos = 0;
  unsigned k = 0;
  // A statement starts with `(` or a `;` comment at column 0; the lines of
  // one statement after its first start otherwise.
  while (pos < smtlib.size()) {
    size_t end = smtlib.find('\n', pos);
    if (end == std::string::npos) end = smtlib.size();
    size_t stmtEnd = end;
    while (stmtEnd + 1 < smtlib.size() && smtlib[stmtEnd + 1] != '(' &&
           smtlib[stmtEnd + 1] != ';') {
      size_t next = smtlib.find('\n', stmtEnd + 1);
      stmtEnd = next == std::string::npos ? smtlib.size() : next;
    }
    llvm::StringRef stmt(smtlib.data() + pos, stmtEnd - pos);
    pos = stmtEnd + 1;
    if (stmt.starts_with("(assert ")) {
      auto it = names.find(k++);
      if (it != names.end() && stmt.ends_with(")")) {
        out += "(assert (! ";
        out += stmt.drop_front(8).drop_back(1).str();
        out += cat(" :named |", it->second, "|))\n");
        continue;
      }
    }
    out.append(stmt.begin(), stmt.end()).push_back('\n');
  }
  return out;
}

// Marks the fields among `decls` whose values say nothing a reader can
// follow, in a query with more fields than a reader takes in: no assertion
// relates such a field to anything but through an uninterpreted function,
// as `valid s` and `holds s z` take every field of a container, and an
// assertion that names it alone, as its range does, says nothing of the
// goal. A container's model is such a function of its allocators' fields,
// and listing them buried the value that breaks a claim under thousands
// of zeros and fresh ids (#1264). The goal's own assertion shows every
// field it names, and a parameter that is not a field is always shown.
void foldOpaqueFields(mlir::Block &block, mlir::smt::AssertOp goal,
                      std::vector<Decl> &decls) {
  constexpr size_t kShownFields = 16;
  size_t fields = llvm::count_if(decls, [](const Decl &d) {
    return d.display.find('.') != std::string::npos;
  });
  if (fields <= kShownFields)
    return;
  llvm::DenseMap<Value, std::string> declared;
  block.walk([&](mlir::smt::DeclareFunOp d) {
    if (auto name = d.getNamePrefix())
      declared[d.getResult()] = name->str();
  });
  // The declared constants an assertion reads other than as the argument
  // of an uninterpreted function.
  llvm::StringSet<> shown;
  for (Operation &op : block) {
    auto a = mlir::dyn_cast<mlir::smt::AssertOp>(op);
    if (!a)
      continue;
    llvm::SmallPtrSet<Operation *, 32> seen;
    llvm::SmallVector<Value> work{a.getInput()};
    llvm::SmallVector<llvm::StringRef, 2> named;
    auto push = [&](Operation *o) {
      for (Value v : o->getOperands())
        work.push_back(v);
    };
    while (!work.empty()) {
      Value v = work.pop_back_val();
      if (auto it = declared.find(v); it != declared.end()) {
        if (!llvm::is_contained(named, it->second))
          named.push_back(it->second);
        continue;
      }
      Operation *def = v.getDefiningOp();
      if (!def || !seen.insert(def).second ||
          mlir::isa<mlir::smt::ApplyFuncOp>(def))
        continue;
      push(def);
      def->walk([&](Operation *in) {
        if (in != def && !mlir::isa<mlir::smt::ApplyFuncOp>(in))
          push(in);
      });
    }
    if (named.size() > 1 || a == goal)
      for (llvm::StringRef n : named)
        shown.insert(n);
  }
  for (Decl &d : decls)
    d.folded =
        d.display.find('.') != std::string::npos && !shown.contains(d.exported);
}

// Where `name` next stands as a word in `smtlib`, from `at`: npos if it does
// not. An axiom's label, in bars, is not a symbol of the query, so a word
// inside one is passed over.
size_t findWord(llvm::StringRef smtlib, llvm::StringRef name, size_t at) {
  auto inWord = [](char c) {
    return std::isalnum(static_cast<unsigned char>(c)) || c == '_';
  };
  for (at = smtlib.find(name, at); at != llvm::StringRef::npos;
       at = smtlib.find(name, at + 1)) {
    size_t end = at + name.size();
    if ((at && inWord(smtlib[at - 1])) ||
        (end < smtlib.size() && inWord(smtlib[end])))
      continue;
    // A label is on one line, so its bars are too.
    size_t line = smtlib.rfind('\n', at);
    line = line == llvm::StringRef::npos ? 0 : line + 1;
    if (smtlib.slice(line, at).count('|') % 2 == 0)
      return at;
  }
  return llvm::StringRef::npos;
}

// The stand-ins among `standIns` that the query in `block` can name, as
// symbols, each with the type parameter it is for. Every symbol of a query is
// declared, so its declared names, sorts and datatypes (`recs`) say, and the
// text of a query that has none, as most have, is never searched (#1869).
std::vector<std::pair<std::string, std::string>>
standInsNamed(mlir::Block &block, mlir::DictionaryAttr standIns,
              const std::set<std::string> &sorts, const std::string &recs) {
  std::string names = recs;
  for (const std::string &s : sorts)
    names.append(s).push_back('\n');
  for (auto d : block.getOps<mlir::smt::DeclareFunOp>())
    if (auto prefix = d.getNamePrefix(); prefix && prefix->contains('<'))
      names.append(prefix->begin(), prefix->end()).push_back('\n');
  std::vector<std::pair<std::string, std::string>> out;
  for (mlir::NamedAttribute s : standIns)
    if (std::string from = smtSymbol(s.getName());
        findWord(names, from, 0) != llvm::StringRef::npos)
      out.emplace_back(from,
                       smtSymbol(mlir::cast<mlir::StringAttr>(s.getValue())));
  return out;
}

// Renames each stand-in in `smtlib` to the type parameter it is for, where
// the query says nothing of that name: a proof over `t'` alone is asked as
// one over `t` is. Z3's search follows the names in a query, so without this
// a goal's cost moved whenever another generic took the plain name. No
// symbol of the query has the new name as a word, so no two become one.
void plainStandIns(
    std::string &smtlib,
    const std::vector<std::pair<std::string, std::string>> &standIns) {
  for (const auto &[from, to] : standIns) {
    size_t at = findWord(smtlib, from, 0);
    if (at == std::string::npos ||
        findWord(smtlib, to, 0) != llvm::StringRef::npos)
      continue;
    std::string out;
    out.reserve(smtlib.size());
    size_t done = 0;
    for (; at != llvm::StringRef::npos; at = findWord(smtlib, from, done)) {
      out.append(smtlib, done, at - done).append(to);
      done = at + from.size();
    }
    out.append(smtlib, done);
    smtlib = std::move(out);
  }
}

// A type or an attribute as MLIR writes it.
template <typename T> std::string textOf(T what) {
  std::string out;
  llvm::raw_string_ostream(out) << what;
  return out;
}

// Adds the query in `block` to its function's terms. It reads each assertion as
// the encoder made it, before any is folded or exported; `markedOnly` leaves
// out those with no mark, and those it has read. `loops` gets what each loop
// before the goal does.
core::Asked
coreTerms(core::Terms &terms, mlir::Block &block, const Encoder &enc,
          const llvm::DenseMap<Operation *, uint32_t> &indexOf,
          llvm::SmallVectorImpl<std::pair<Operation *, core::Loop>> *loops,
          bool markedOnly = false,
          llvm::SmallVectorImpl<std::pair<Value, uint32_t>> *values = nullptr,
          llvm::SmallVectorImpl<std::pair<Value, uint32_t>> *lengths = nullptr,
          std::vector<core::Code> *stated = nullptr) {
  llvm::DenseMap<Value, uint32_t> made;
  // A bound variable is named by how many are bound around it, so a
  // quantifier is one term wherever it stands.
  unsigned bound = 0;
  std::function<uint32_t(Value)> term = [&](Value v) -> uint32_t {
    if (auto it = made.find(v); it != made.end())
      return it->second;
    Operation *op = v.getDefiningOp();
    core::Term t;
    t.sort = textOf(v.getType());
    if (auto d = mlir::dyn_cast<mlir::smt::DeclareFunOp>(op)) {
      // One of a second run is named by the first's.
      const Value key = v, first = enc.firstRun(v);
      if (first) {
        v = first;
        d = v.getDefiningOp<mlir::smt::DeclareFunOp>();
      }
      llvm::StringRef name = d.getNamePrefix().value_or("");
      t.op = cat(first ? "again " : "",
                 v == enc.anyIndex() ? "any "
                 : enc.ownName(name) ? "own "
                                     : "const ",
                 enc.coreName(v));
      return made[key] = terms.term(std::move(t));
    }
    t.op = op->getName().getStringRef().str();
    // The names of a quantifier's variables say nothing.
    for (mlir::NamedAttribute a : op->getAttrs())
      if (!a.getName().getValue().starts_with("pia.") &&
          a.getName().getValue() != "boundVarNames")
        t.op +=
            cat(" ", a.getName().getValue().str(), "=", textOf(a.getValue()));
    for (Value o : op->getOperands())
      t.args.push_back(term(o));
    // A quantifier's regions: its body, then its patterns.
    unsigned outer = bound;
    for (mlir::Region &r : op->getRegions())
      for (mlir::Block &b : r) {
        bound = outer;
        t.op += cat(" binds=", b.getNumArguments());
        for (mlir::BlockArgument a : b.getArguments()) {
          uint32_t k =
              terms.term({cat("bound ", bound++), textOf(a.getType()), {}});
          made[a] = k;
          t.args.push_back(k);
        }
        Operation *yield = b.getTerminator();
        t.op += cat(" gives=", yield->getNumOperands());
        for (Value o : yield->getOperands())
          t.args.push_back(term(o));
      }
    bound = outer;
    return made[v] = terms.term(std::move(t));
  };
  core::Asked out;
  // Where the facts up to an assertion that a loop names end.
  llvm::DenseMap<Operation *, uint32_t> upTo;
  for (const Encoder::LoopTerms &l : enc.loops())
    for (Operation *end : {l.enter, l.again})
      if (end)
        upTo[end] = 0;
  size_t ends = upTo.size();
  std::set<std::pair<uint32_t, std::string>> read;
  for (Operation &op : block) {
    auto a = mlir::dyn_cast<mlir::smt::AssertOp>(op);
    if (!a || a->hasAttr("pia.shown") ||
        (markedOnly && !a->hasAttr("pia.axiom")))
      continue;
    uint32_t t = term(a.getInput());
    if (a == enc.goalAssertion()) {
      out.asks = t + 1;
      continue;
    }
    core::Fact f{out.facts, t, 0, ""};
    if (Operation *at = enc.stepOf(a))
      if (auto it = indexOf.find(at); it != indexOf.end())
        f.from = it->second + 1;
    if (auto n = a->getAttrOfType<mlir::StringAttr>("pia.axiom"))
      f.axiom = n.getValue().str();
    if (markedOnly && !read.insert({t, f.axiom}).second)
      continue;
    out.facts = terms.fact(std::move(f)) + 1;
    if (auto it = upTo.find(a); it != upTo.end()) {
      it->second = out.facts;
      // With no goal, no fact after the last of these is for anything.
      if (--ends == 0 && loops && !enc.goalAssertion())
        break;
    }
  }
  auto note = [&](auto *to, const auto &of) {
    if (to)
      for (const auto &[v, said] : of)
        if (auto it = made.find(said); it != made.end())
          to->emplace_back(v, it->second);
  };
  const bool inLoops = loops && !enc.loops().empty();
  if (!inLoops) {
    note(values, enc.env());
    note(lengths, enc.lengths());
  }
  for (Value v : enc.made())
    if (v && v.getDefiningOp<mlir::smt::DeclareFunOp>())
      out.facts = terms.fact({out.facts, term(v), 0, "new"}) + 1;
  if (stated) {
    auto said = [&](Value v) {
      // What a function's name gives is one term however often it is made, and
      // `arrange` leaves it out where no fact reads it.
      if (v && v.getDefiningOp<mlir::smt::ApplyFuncOp>())
        return term(v) + 1;
      auto it = v ? made.find(v) : made.end();
      return it == made.end() ? 0 : it->second + 1;
    };
    for (const Encoder::Stated &s : enc.stated())
      stated->push_back(
          {textOf(s.type), said(s.term), said(s.length), said(s.inner)});
  }
  if (loops)
    for (const Encoder::LoopTerms &l : enc.loops()) {
      core::Term made{"made", "", {}};
      for (Value v : l.made)
        made.args.push_back(term(v));
      // A `for` loop goes on by its own count, which its path has.
      core::Term t{l.test ? "loop" : "rounds",
                   "",
                   {term(l.path), term(l.round),
                    term(l.test ? l.test : l.round),
                    terms.term(std::move(made))}};
      for (const Encoder::Carried &v : l.carried)
        for (Value part : {v.at, v.first, v.next, v.left})
          t.args.push_back(term(part));
      core::Loop said{terms.term(std::move(t)) + 1, 0, 0};
      if (l.enter)
        said.enter = upTo.at(l.enter);
      if (l.again)
        said.again = upTo.at(l.again);
      loops->emplace_back(l.loop, said);
    }
  // A loop may be all that reads a term, such as that of what an iteration
  // stores.
  if (inLoops) {
    note(values, enc.env());
    note(lengths, enc.lengths());
  }
  return out;
}

// The place of each operation of a function in the core file.
llvm::DenseMap<Operation *, uint32_t> coreIndex(mlir::func::FuncOp fn) {
  llvm::DenseMap<Operation *, uint32_t> out;
  fn.walk<mlir::WalkOrder::PreOrder>([&](Operation *op) {
    if (op != fn)
      out.try_emplace(op, out.size());
  });
  return out;
}

// The values of a function. An encoder also reads those of the contracts of
// what the function calls, whose terms are not that function's.
llvm::DenseSet<Value> valuesOf(mlir::func::FuncOp fn) {
  llvm::DenseSet<Value> out;
  fn.walk([&](Operation *op) {
    out.insert(op->result_begin(), op->result_end());
    for (mlir::Region &r : op->getRegions())
      for (mlir::Block &b : r)
        out.insert(b.args_begin(), b.args_end());
  });
  return out;
}

// Leaves out of `terms.buffers` those that a fact from a call is the first to
// name: the contract of what it calls says what their elements are.
void dropMadeByCalls(const core::Function &f, CoreTerms &terms) {
  const std::vector<core::Term> &all = f.terms.terms();
  std::vector<bool> seen(all.size());
  std::set<std::string> made;
  for (const core::Fact &fact : f.terms.facts()) {
    const bool call =
        fact.from != 0 && f.ops[fact.from - 1].name == "func.call";
    std::vector<uint32_t> work{fact.term};
    while (!work.empty()) {
      const uint32_t t = work.back();
      work.pop_back();
      if (seen[t])
        continue;
      seen[t] = true;
      llvm::StringRef name = all[t].op;
      if (call && name.consume_front("const "))
        made.insert(name.str());
      work.insert(work.end(), all[t].args.begin(), all[t].args.end());
    }
  }
  for (auto &[key, buffers] : terms.buffers)
    if (key.first == f.name)
      for (auto it = buffers.begin(); it != buffers.end();)
        it = made.contains(it->first.first) ? buffers.erase(it) : std::next(it);
}

// Runs `use` with an encoder of `fn` at `width` that has no goal to prove, and
// the block that it asserts in.
void withEncoder(mlir::ModuleOp module, const ModuleScan &scan,
                 mlir::func::FuncOp fn, unsigned width,
                 llvm::function_ref<void(Encoder &, mlir::Block &)> use) {
  OpBuilder b(module.getContext());
  mlir::OwningOpRef<mlir::ModuleOp> scratch =
      mlir::ModuleOp::create(b.getUnknownLoc());
  b.setInsertionPointToEnd(scratch->getBody());
#if LLVM_VERSION_MAJOR >= 21
  auto solver = mlir::smt::SolverOp::create(
      b, b.getUnknownLoc(), mlir::TypeRange{}, mlir::ValueRange{});
#else
  auto solver = b.create<mlir::smt::SolverOp>(
      b.getUnknownLoc(), mlir::TypeRange{}, mlir::ValueRange{});
#endif
  mlir::Block *block = b.createBlock(&solver.getBodyRegion());
  b.setInsertionPointToEnd(block);
  std::vector<Goal> goals;
  Encoder enc(module, scan, fn, width, -1, b, goals);
  use(enc, *block);
}

// What `state` has an encoder of `width` assert with a mark, such as a
// function's contract as calls at that width read it.
core::Asked statedTerms(mlir::ModuleOp module, const ModuleScan &scan,
                        mlir::func::FuncOp fn, unsigned width,
                        core::Terms &terms,
                        llvm::function_ref<void(Encoder &)> state,
                        std::vector<core::Code> *stated = nullptr) {
  core::Asked out;
  withEncoder(module, scan, fn, width, [&](Encoder &enc, mlir::Block &block) {
    state(enc);
    enc.constantsFirst();
    // The facts of the calls in a body, and the ranges of the parameters, are
    // theirs to state.
    out = coreTerms(terms, block, enc, {}, /*loops=*/nullptr,
                    /*markedOnly=*/true, /*values=*/nullptr,
                    /*lengths=*/nullptr, stated);
  });
  return out;
}

// Adds to `terms` what each loop of `fn` does that no query has all of, as no
// goal comes after it, with the facts that are needed to say so.
void addLoops(mlir::ModuleOp module, const ModuleScan &scan,
              mlir::func::FuncOp fn, unsigned width, CoreTerms &terms) {
  withEncoder(module, scan, fn, width, [&](Encoder &enc, mlir::Block &block) {
    enc.setTrackSteps(true);
    enc.setProbes(module->hasAttr(kProbeArms));
    enc.run();
    enc.constantsFirst();
    llvm::SmallVector<std::pair<Operation *, core::Loop>> loops;
    llvm::SmallVector<std::pair<Value, uint32_t>> values, lengths;
    coreTerms(terms.functions[fn], block, enc, coreIndex(fn), &loops,
              /*markedOnly=*/false, &values, &lengths);
    for (const auto &[loop, said] : loops)
      terms.loops.try_emplace(loop, SIZE_MAX, said);
    const llvm::DenseSet<Value> own = valuesOf(fn);
    for (const auto &[v, said] : values)
      if (own.contains(v))
        terms.values.try_emplace(v, SIZE_MAX, said);
    for (const auto &[v, said] : lengths)
      if (own.contains(v))
        terms.lengths.try_emplace(v, SIZE_MAX, said);
  });
}

} // namespace

Query buildQuery(mlir::ModuleOp module, const ModuleScan &scan,
                 mlir::func::FuncOp fn, unsigned width, int target,
                 std::vector<Goal> &goals, bool allAxioms, bool vacuity,
                 bool presburgerStage,
                 const std::function<bool(const std::string &)> &known,
                 bool trackPremises, bool guards, bool paramDefs,
                 bool showBodies, CoreTerms *coreFile, size_t outcome,
                 bool dropUnrelated) {
  mlir::MLIRContext *ctx = module.getContext();
  OpBuilder b(ctx);
  mlir::OwningOpRef<mlir::ModuleOp> scratch =
      mlir::ModuleOp::create(b.getUnknownLoc());
  b.setInsertionPointToEnd(scratch->getBody());
#if LLVM_VERSION_MAJOR >= 21
  auto solver = mlir::smt::SolverOp::create(b, b.getUnknownLoc(),
                                            mlir::TypeRange{}, mlir::ValueRange{});
#else
  auto solver = b.create<mlir::smt::SolverOp>(b.getUnknownLoc(),
                                              mlir::TypeRange{}, mlir::ValueRange{});
#endif
  mlir::Block *block = b.createBlock(&solver.getBodyRegion());
  b.setInsertionPointToEnd(block);
  Encoder enc(module, scan, fn, width, target, b, goals);
  enc.setVacuity(vacuity);
  enc.setGuards(guards);
  enc.setShowBodies(showBodies);
  enc.setTrackPremises(trackPremises);
  enc.setParamDefs(paramDefs);
  enc.setTrackSteps(coreFile != nullptr);
  // Every query of a function raises the same goals, probes included, so
  // a goal's index means the same in each (#685).
  enc.setProbes(module->hasAttr(kProbeArms));

  enc.run();
  // What the goal does not reach is left out (#2112); verifyModule asks
  // the goal again with it when it is not proved.
  size_t unrelated = 0;
  if (dropUnrelated && target >= 0 && !coreFile)
    for (Operation *a : enc.unrelated()) {
      a->erase();
      ++unrelated;
    }
  if (target >= 0) enc.addAxioms(allAxioms);
  enc.constantsFirst();
  b.setInsertionPointToEnd(block);
#if LLVM_VERSION_MAJOR >= 21
  mlir::smt::YieldOp::create(b, b.getUnknownLoc());
#else
  b.create<mlir::smt::YieldOp>(b.getUnknownLoc());
#endif
  // And so are the terms and constants only those assertions read, which
  // export, the Presburger stage and Z3's parser would each walk again.
  // A lead term is read only once it is exported below, so with one they
  // stay.
  if (unrelated && !enc.leadTerm())
    for (Operation &op : llvm::make_early_inc_range(llvm::reverse(*block)))
      if (op.use_empty() &&
          !mlir::isa<mlir::smt::AssertOp, mlir::smt::YieldOp>(op) &&
          mlir::isa<mlir::smt::SMTDialect>(op.getDialect()))
        op.erase();
  Query q;
  if (coreFile && enc.goalAssertion()) {
    auto indexOf = coreIndex(fn);
    llvm::SmallVector<std::pair<Operation *, core::Loop>> loops;
    llvm::SmallVector<std::pair<Value, uint32_t>> values, lengths;
    std::lock_guard<std::mutex> lock(coreFile->mutex);
    coreFile->goals[{outcome, allAxioms}] =
        coreTerms(coreFile->functions[fn], *block, enc, indexOf, &loops,
                  /*markedOnly=*/false, &values, &lengths);
    const llvm::DenseSet<Value> own = valuesOf(fn);
    for (const auto &[from, to] : {std::pair(&values, &coreFile->values),
                                   std::pair(&lengths, &coreFile->lengths)})
      for (const auto &[v, said] : *from) {
        if (!own.contains(v))
          continue;
        auto [at, fresh] = to->try_emplace(v, outcome, said);
        if (!fresh && outcome < at->second.first)
          at->second = {outcome, said};
      }
    for (const auto &[loop, said] : loops) {
      auto [at, fresh] = coreFile->loops.try_emplace(loop, outcome, said);
      if (!fresh && outcome < at->second.first)
        at->second = {outcome, said};
    }
    coreFile->widths.insert({fn.getSymName().str(), width});
    for (const auto &[callee, how] : enc.calledAs())
      coreFile
          ->calledAs[{mlir::cast<mlir::func::FuncOp>(callee).getSymName().str(),
                      width}]
          .insert(how.begin(), how.end());
    for (const auto &[buffer, element] : enc.buffers())
      if (!enc.ownName(buffer.first))
        coreFile->buffers[{fn.getSymName().str(), width}].try_emplace(buffer,
                                                                      element);
  }
  // What it asserts more than once is exported once (#1320).
  Repeats repeats;
  if (target >= 0)
    repeats = foldRepeats(*block, enc.goalAssertion());
  // The lead query: the goal's, with the negated goal's witnesses named
  // (#1264). It is exported first, and its own ops then erased, so the
  // goal's query is exactly what it is without it.
  std::string leadText;
  if (Value lead = enc.leadTerm(); lead && target >= 0 && enc.goalAssertion()) {
    mlir::smt::AssertOp goal = enc.goalAssertion();
    Value asked = goal.getInput();
    goal.getInputMutable().assign(lead);
    llvm::raw_string_ostream os(leadText);
    mlir::smt::SMTEmissionOptions options;
    options.emitReset = false;
    if (mlir::failed(mlir::smt::exportSMTLIB(*scratch, os, options)))
      leadText.clear();
    goal.getInputMutable().assign(asked);
    q.leads = enc.leads();
    q.race = enc.race();
  }
  enc.dropLeads();
  q.decls = enc.decls();
  q.params = enc.params();
  q.witnesses = enc.witnesses();
  q.reached = enc.reachedTarget();
  q.theories = enc.usesTheories();
  q.quantifiesBuffers = enc.quantifiesBuffers();
  q.truncated = enc.truncated();
  q.unrelated = unrelated;
  q.lostSpecCall = enc.lostSpecCall();
  q.opaque = enc.opaqueHidden();
  q.axioms = enc.sentAxioms();
  q.lostAxiom = enc.lostAxiom();
  q.leftUnshown = enc.leftUnshown();
  q.genericProof = fn->hasAttr("pia.generic_proof");
  q.assumes = enc.sentAssumes();
  q.contracts = enc.sentContracts();
  q.untrackedContracts = enc.untrackedContracts();
  if (target >= 0)
    foldOpaqueFields(*block, enc.goalAssertion(), q.decls);
  for (const auto *list : {&q.decls, &q.witnesses})
    for (const Decl &d : *list)
      q.symbols.push_back({d.exported, d.sort});
  if (target < 0) return q;
  std::map<unsigned, std::string> axiomNames;
  unsigned k = 0;
  // Counted as the export prints them: one made while a quantifier was
  // being built lies inside it, and is printed before it.
  block->walk([&](mlir::smt::AssertOp a) {
    if (auto n = a->getAttrOfType<mlir::StringAttr>("pia.axiom"))
      axiomNames[k] = n.getValue().str();
    if (auto n = a->getAttrOfType<mlir::StringAttr>("pia.premise"))
      q.premiseAsserts[k] = n.getValue().str();
    ++k;
  });
  q.axiomAsserts = axiomNames;
  q.asserts = k;
  // The lead query was exported with the declarations dropped next.
  auto standIns = module->getAttrOfType<mlir::DictionaryAttr>("pia.stand_ins");
  std::vector<std::pair<std::string, std::string>> leadStandIns;
  if (standIns && !leadText.empty())
    leadStandIns =
        standInsNamed(*block, standIns, enc.sorts(), enc.datatypeDecls());
  dropUnusedSpecFuns(*block);
  q.shape = shapeOf(*block);
  // The `true` that foldRepeats made is not in the script.
  if (!repeats.empty())
    --q.shape.terms;
  llvm::raw_string_ostream os(q.smtlib);
  mlir::smt::SMTEmissionOptions options;
  options.emitReset = false;
  if (mlir::failed(mlir::smt::exportSMTLIB(*scratch, os, options)))
    q.smtlib.clear();
  else {
    std::string text = interpretedSMTLIB(q.smtlib);
    std::string recs = enc.datatypeDecls();
    std::set<std::string> sorts = sortsNamed(*block, recs, enc.sorts());
    if (!axiomNames.empty() || !q.premiseAsserts.empty())
      q.plain = expandRepeats(withDatatypes(declareSorts(text, sorts), recs),
                              repeats);
    q.smtlib = expandRepeats(
        withDatatypes(declareSorts(nameAxioms(text, axiomNames), sorts), recs),
        repeats);
    if (standIns) {
      auto named = standInsNamed(*block, standIns, sorts, recs);
      plainStandIns(q.smtlib, named);
      plainStandIns(q.plain, named);
    }
    if (!leadText.empty())
      q.leadSmtlib = expandRepeats(
          withDatatypes(
              declareSorts(nameAxioms(interpretedSMTLIB(leadText), axiomNames),
                           enc.sorts()),
              recs),
          repeats);
  }
  plainStandIns(q.leadSmtlib, leadStandIns);
  if (q.leadSmtlib.empty())
    q.leads.clear();
  for (const auto *list : {&q.decls, &q.witnesses, &q.leads})
    for (const Decl &d : *list)
      q.leadSymbols.push_back({d.exported, d.sort});
  // Intervals, then Presburger, then SMT (ADR 0020): FPL reads the query
  // while its block lives, and a goal it proves never reaches Z3. A goal
  // whose answer the proof cache already holds (`known`) needs neither.
  q.presburgerStage =
      presburgerStage && !vacuity && q.reached && enc.goalAssertion();
  if (q.presburgerStage && !(known && !q.smtlib.empty() && known(q.smtlib)))
    q.fplProblem = presburger::prepare(*block, enc.goalAssertion(), q.fpl);
  // A spec called in a quantifier at the quantifier's variables: the
  // goal is first tried with its definition over its own parameters too,
  // which gives a false goal's counterexample at once where the query
  // alone ran to the rlimit (#618). An attempt, not the query, since the
  // extra quantifier turns some proofs that hold into timeouts.
  if (!paramDefs && !vacuity && enc.wantsParamDefs() && !q.smtlib.empty()) {
    std::vector<Goal> scratchGoals;
    Query d = buildQuery(module, scan, fn, width, target, scratchGoals,
                         allAxioms, vacuity, /*presburgerStage=*/false, nullptr,
                         trackPremises, guards, /*paramDefs=*/true, showBodies);
    if (d.symbols.size() == q.symbols.size() && d.smtlib != q.smtlib) {
      q.defined = d.smtlib;
      if (d.leadSymbols.size() == q.leadSymbols.size())
        q.definedLead = d.leadSmtlib;
    }
  }
  return q;
}

Query buildTheoryQuery(mlir::ModuleOp module, const ModuleScan &scan,
                       mlir::func::FuncOp axiom, const std::string &theory) {
  mlir::MLIRContext *ctx = module.getContext();
  OpBuilder b(ctx);
  mlir::OwningOpRef<mlir::ModuleOp> scratch =
      mlir::ModuleOp::create(b.getUnknownLoc());
  b.setInsertionPointToEnd(scratch->getBody());
#if LLVM_VERSION_MAJOR >= 21
  auto solver = mlir::smt::SolverOp::create(b, b.getUnknownLoc(),
                                            mlir::TypeRange{}, mlir::ValueRange{});
#else
  auto solver = b.create<mlir::smt::SolverOp>(b.getUnknownLoc(),
                                              mlir::TypeRange{}, mlir::ValueRange{});
#endif
  mlir::Block *block = b.createBlock(&solver.getBodyRegion());
  b.setInsertionPointToEnd(block);
  std::vector<Goal> goals;
  Encoder enc(module, scan, axiom, encodingWidth(module, axiom), -1, b, goals);
  enc.assertTheory(theory);
  enc.constantsFirst();
  b.setInsertionPointToEnd(block);
#if LLVM_VERSION_MAJOR >= 21
  mlir::smt::YieldOp::create(b, b.getUnknownLoc());
#else
  b.create<mlir::smt::YieldOp>(b.getUnknownLoc());
#endif
  Query q;
  q.reached = true;
  q.axioms = enc.sentAxioms();
  q.lostAxiom = enc.lostAxiom();
  q.genericProof = axiom->hasAttr("pia.generic_proof");
  std::map<unsigned, std::string> axiomNames;
  unsigned k = 0;
  block->walk([&](mlir::smt::AssertOp a) {
    if (auto n = a->getAttrOfType<mlir::StringAttr>("pia.axiom"))
      axiomNames[k] = n.getValue().str();
    ++k;
  });
  q.axiomAsserts = axiomNames;
  q.asserts = k;
  dropUnusedSpecFuns(*block);
  llvm::raw_string_ostream os(q.smtlib);
  mlir::smt::SMTEmissionOptions options;
  options.emitReset = false;
  if (mlir::failed(mlir::smt::exportSMTLIB(*scratch, os, options)))
    q.smtlib.clear();
  else {
    std::string text = interpretedSMTLIB(q.smtlib);
    if (!axiomNames.empty()) q.plain = declareSorts(text, enc.sorts());
    q.smtlib = declareSorts(nameAxioms(text, axiomNames), enc.sorts());
  }
  return q;
}

bool selects(const std::string &spec, const std::string &where,
             const std::string &function) {
  llvm::StringRef s(spec);
  if (s.ends_with(".pia") || s.ends_with(".pia.md")) {
    // A module: the file part of "file:line:col".
    llvm::StringRef w(where);
    llvm::StringRef file = w.rsplit(':').first.rsplit(':').first;
    return llvm::sys::path::filename(file) == llvm::sys::path::filename(s);
  }
  if (s.contains(':'))
    return where == spec || llvm::StringRef(where).starts_with(cat(spec, ":"));
  // A generic's goals are proved once, in `definition of <name>` over its
  // type parameters' sorts, so its name selects that proof (#1216).
  llvm::StringRef name(function);
  name.consume_front("definition of ");
  // An exported function that reaches module state is two: its body, and
  // the wrapper under its name that binds the state (sema/State.h). Its
  // name selects both; the wrapper's goals alone would prove from the
  // body's contract, unproved.
  name.consume_front(sema::kStatefulPrefix);
  // An overload's symbol is its name and parameter types, as `sqrt(f32)`;
  // its plain name selects every overload, and the symbol only that one.
  // The code of a `main` that returns a result or waits is behind it.
  return name == s || name.starts_with(cat(spec, "(")) ||
         (s == "main" && name.starts_with("main'"));
}

namespace {

// Whether any of `specs` may select a goal of `fn`: one at the function or
// at any op in it, where buildQuery places them.
bool selectsAny(const std::vector<std::string> &specs, mlir::func::FuncOp fn) {
  std::string name = fn.getSymName().str();
  for (const std::string &spec : specs)
    if (selects(spec, formatLoc(fn.getLoc()), name))
      return true;
  return fn
      .walk([&](Operation *op) {
        std::string where = formatLoc(op->getLoc());
        for (const std::string &spec : specs)
          if (selects(spec, where, name))
            return mlir::WalkResult::interrupt();
        return mlir::WalkResult::advance();
      })
      .wasInterrupted();
}

} // namespace

bool isContractGoal(contract::ObligationKind kind) {
  using K = contract::ObligationKind;
  switch (kind) {
    case K::requires_:
    case K::ensures:
    case K::invariant:
    case K::decreases:
    case K::assert_:
    case K::law:
      return true;
    default:
      return false;
  }
}

// Whether `f` always returns: no `while` without a measure, and no call
// to itself without one, and the same of what it calls, to a small depth.
// What a generic proof assumes of a concept's function holds of a concrete
// one only when it returns (ADR 0043, "Termination").
static bool returns(mlir::ModuleOp module, mlir::func::FuncOp f, int depth = 4) {
  if (!f) return false;
  // A function imported from another module's interface returns: its
  // module proved it does, as every caller of it here assumes (#1141).
  if (f->hasAttr(PiaDialect::getImportAttrName()) && !f->hasAttr("pia.extern"))
    return true;
  if (f.isExternal())
    return f->hasAttr(PiaDialect::getSpecAttrName()) ||
           f->hasAttr(PiaDialect::getAbstractAttrName());
  if (depth == 0) return false;
  bool measured = false;
  for (mlir::Operation &op : f.getBody().front())
    measured |= mlir::isa<contract::DecreasesOp>(op);
  bool ok = true;
  f.walk([&](mlir::Operation *op) {
    if (!ok) return;
    if (auto w = mlir::dyn_cast<mlir::scf::WhileOp>(op)) {
      bool has = false;
      w.walk([&](contract::DecreasesOp) { has = true; });
      ok = has;
    } else if (auto c = mlir::dyn_cast<mlir::func::CallOp>(op)) {
      auto callee = module.lookupSymbol<mlir::func::FuncOp>(c.getCallee());
      if (callee == f) ok = measured;
      else if (!callee->hasAttr(PiaDialect::getSpecAttrName()) &&
               !callee->hasAttr(PiaDialect::getLemmaAttrName()))
        ok = returns(module, callee, depth - 1);
    }
  });
  return ok;
}

// Whether the instance `inst` of `generic` is what its generic proof
// proves: its calls are the proof's, one for one, with each call of a
// concept's function bound to a function that returns, and that gives the
// same for the same arguments, each call of
// another generic at the type parameters made to that generic's instance,
// and every other call to the same function. A call the instance resolves
// differently, such as to a more specific overload at its types, makes it
// a body of its own, proved at its types (ADR 0043, step 2).
// An instance's name as a report shows it: a function parameter's
// stand-in, `type#standin#f#p#type`, is written as the parameter, `p`.
static std::string shownInstance(llvm::StringRef name) {
  std::string out;
  while (!name.empty()) {
    size_t at = name.find("type#standin#");
    if (at == llvm::StringRef::npos)
      break;
    out += name.take_front(at).str();
    name = name.drop_front(at + strlen("type#standin#"));
    size_t end = name.find("#type");
    if (end == llvm::StringRef::npos) {
      out += name.str();
      return out;
    }
    llvm::StringRef param = name.take_front(end);
    out += param.contains('#') ? param.rsplit('#').second.str() : param.str();
    name = name.drop_front(end + strlen("#type"));
  }
  return out + name.str();
}

namespace {
// What dischargedByGeneric looks up for each instance, gathered once:
// lookupSymbol scans the module.
struct GenericFacts {
  llvm::StringMap<mlir::func::FuncOp> functions;
  // The laws and requirement contracts that proofs assume of a concept at
  // stand-ins, by its key, `Ord<t>`: those that call another generic, which
  // may be another function at an instance's types (#1748).
  llvm::StringMap<std::vector<mlir::func::FuncOp>> assumed;
  // The use checks that prove them, by the concept at its types, `Ord<u8>`.
  llvm::StringMap<std::vector<mlir::func::FuncOp>> checks;
  // The functions whose calls with the same arguments may differ.
  llvm::DenseSet<Operation *> varying;
  // Those whose calls a proof takes to give a new value each time.
  llvm::DenseSet<Operation *> fresh;

  // Whether a proof may take two calls of `f` to give the same. One that
  // writes a parameter, or a requirement called on its contract, gives a new
  // value each time.
  bool repeats(mlir::func::FuncOp f) const {
    if (f.getNumResults() == 0 || fresh.contains(f))
      return false;
    for (unsigned i = 0; i < f.getNumArguments(); ++i)
      if (auto mods = f.getArgAttrOfType<mlir::StringAttr>(
              i, PiaDialect::getModifiersAttrName()))
        if (sema::hasModifier(mods.getValue(), "out") ||
            sema::hasModifier(mods.getValue(), "inout"))
          return false;
    return true;
  }

  explicit GenericFacts(mlir::ModuleOp module) {
    for (auto f : module.getOps<mlir::func::FuncOp>()) {
      functions[f.getSymName()] = f;
      if (auto key = f->getAttrOfType<mlir::StringAttr>("pia.use_check"))
        checks[key.getValue()].push_back(f);
    }
    varying = varyingFunctions(module);
    fresh = varyingFunctions(module, /*requirements=*/true);
    for (auto f : module.getOps<mlir::func::FuncOp>()) {
      if (!f->hasAttr("pia.generic_proof"))
        continue;
      bool axiom = f->hasAttr(PiaDialect::getAxiomAttrName());
      if (!axiom && !f->hasAttr("pia.requirement"))
        continue;
      bool callsGeneric = false;
      f.walk([&](mlir::func::CallOp c) {
        auto callee = functions.lookup(c.getCallee());
        callsGeneric |= callee && callee->hasAttr("pia.generic_proof") &&
                        !callee->hasAttr(PiaDialect::getAbstractAttrName()) &&
                        !callee->hasAttr("pia.generic_eq") && callee != f;
      });
      if (!callsGeneric)
        continue;
      // `Ord<t>.less.contract` and `Ord<t>.irreflexive.law`, or the
      // requirement itself, `Freeing<a>.take`.
      llvm::StringRef key = f.getSymName().rsplit('.').first;
      assumed[axiom ? key.rsplit('.').first : key].push_back(f);
    }
  }
};
} // namespace

// Whether `f` stands in a generic's proof for the function that meets a
// concept's requirement.
static bool isRequirement(mlir::func::FuncOp f) {
  return f->hasAttr("pia.generic_proof") &&
         (f->hasAttr(PiaDialect::getAbstractAttrName()) ||
          f->hasAttr("pia.requirement")) &&
         !f->hasAttr("pia.generic_eq") && !f->hasAttr("pia.generic_size") &&
         !f->hasAttr("pia.cost_name");
}

// The function an instance or a copy at stand-ins was made of, by the name
// of the proof that proves it, or null.
static mlir::StringAttr madeOf(mlir::func::FuncOp f) {
  for (llvm::StringRef name :
       {"pia.instance_of", "pia.proved_by", "pia.stand_in_of"})
    if (auto of = f->getAttrOfType<mlir::StringAttr>(name))
      return of;
  return {};
}

// `key`, a concept at a proof's stand-ins such as `Counted<pile<t>, t>`,
// at the types `to` that an instance has for them.
static std::string atTypesOf(llvm::StringRef key, mlir::ArrayAttr from,
                             mlir::ArrayAttr to) {
  auto inName = [](char c) {
    return llvm::isAlnum(c) || c == '_' || c == '\'' || c == '.' || c == '#';
  };
  std::string out;
  while (!key.empty()) {
    llvm::StringRef word = key.take_while(inName);
    if (word.empty()) {
      out += key.front();
      key = key.drop_front();
      continue;
    }
    key = key.drop_front(word.size());
    for (auto [f, t] : llvm::zip(from.getAsRange<mlir::StringAttr>(),
                                 to.getAsRange<mlir::StringAttr>()))
      if (f.getValue() == word) {
        word = t.getValue();
        break;
      }
    out += word;
  }
  return out;
}

// The functions that meet each requirement of a concept, by its name in the
// proofs, `Ord<t>.less`, at the instances that those proofs discharge.
using MetBy = std::map<std::string, std::set<std::string>>;

static bool dischargedByGeneric(mlir::ModuleOp module, mlir::func::FuncOp inst,
                                const std::string &generic,
                                const GenericFacts &facts, MetBy &metBy) {
  mlir::func::FuncOp proof =
      facts.functions.lookup(cat("definition of ", generic));
  if (!proof)
    return false;
  // A store that moves a linear element into or out of its slot has a
  // goal on the slot's state at the instance that the proof, over a stand-
  // in that may be copied, never had (#1333): the instance is proved. A
  // proof that tests `moved` kept the stand-ins' slots, as many marks as
  // a linear instance's. An element that owns slices is also checked to
  // own nothing where it is stored, by their lengths, which a stand-in
  // has none of: an instance with more such stores than its proof is
  // proved on its own; one the proof already had, as a box, it proved.
  // A slice store of a whole element whose first store keeps the slot's
  // state is proved to own nothing from that state (#1141), which the
  // proof's stand-in checked: only the others count.
  auto keptBySibling = [](StoreOp slice) {
    auto sibling = [&](Operation *o) {
      auto s = mlir::dyn_cast<StoreOp>(o);
      return s && !mlir::isa<SliceType>(s.getValue().getType()) &&
             s->hasAttr("pia.fills") &&
             !s->hasAttr(PiaDialect::getBoundsSharedAttrName()) &&
             s.getIndex() == slice.getIndex() && s->getLoc() == slice->getLoc();
    };
    for (Operation *o = slice->getPrevNode();
         o && mlir::isa<StoreOp>(o) && o->getLoc() == slice->getLoc();
         o = o->getPrevNode())
      if (sibling(o))
        return true;
    for (Operation *o = slice->getNextNode();
         o && mlir::isa<StoreOp>(o) && o->getLoc() == slice->getLoc();
         o = o->getNextNode())
      if (sibling(o))
        return true;
    return false;
  };
  auto slotMoves = [&](mlir::func::FuncOp f, bool slices) {
    unsigned n = 0;
    f.walk([&](StoreOp s) {
      // Only an element's first store keeps its slot's state, and has
      // the goal; its other fields' stores share it.
      if (!mlir::isa<SliceType>(s.getValue().getType()))
        n += !slices && !s->hasAttr(PiaDialect::getBoundsSharedAttrName()) &&
             (s->hasAttr("pia.moved_out") || s->hasAttr("pia.fills"));
      else
        n += slices && s->hasAttr("pia.fills") && !keptBySibling(s);
    });
    return n;
  };
  if (slotMoves(inst, true) > slotMoves(proof, true) ||
      slotMoves(inst, false) > slotMoves(proof, false))
    return false;
  // The proof takes each size that it does not know to be at least a byte. A
  // size that the instance finds to be 0 is none of those (#2447).
  if (inst->hasAttr("pia.no_bytes"))
    return false;
  // Nor did a stand-in's assignment ask whether the value it writes over
  // holds a @linear one, as an instance's does (#1940).
  auto overwrites = [](mlir::func::FuncOp f) {
    unsigned n = 0;
    f.walk([&](contract::ObligationOp o) {
      n += o.getKind() == ObligationKind::emptyslot;
    });
    return n;
  };
  if (overwrites(inst) > overwrites(proof))
    return false;
  // Nor whether the default that a cast or `zeros` fills memory with meets
  // the `where` of the element type, which a stand-in has none of (#2262).
  auto defaults = [](mlir::func::FuncOp f) {
    unsigned n = 0;
    f.walk([&](contract::AssertOp a) { n += a->hasAttr("pia.type_default"); });
    return n;
  };
  if (defaults(inst) > defaults(proof))
    return false;
  // The invariants of another module's statics, which IRGen adds to an
  // instance that reaches them, are kept by that module's functions, which
  // alone write them; the generic's proof has none of their calls.
  llvm::SmallVector<std::tuple<llvm::StringRef, unsigned, unsigned>> spans;
  if (auto lines = inst->getAttrOfType<mlir::ArrayAttr>("pia.static_spans"))
    for (auto a : lines.getAsRange<mlir::StringAttr>()) {
      auto [rest, hi] = a.getValue().rsplit(':');
      auto [file, lo] = rest.rsplit(':');
      unsigned l = 0, h = 0;
      if (!lo.getAsInteger(10, l) && !hi.getAsInteger(10, h))
        spans.emplace_back(file, l, h);
    }
  auto inSpan = [&](mlir::Location l) {
    bool hit = false;
    l->walk([&](mlir::Location sub) {
      if (auto f = mlir::dyn_cast<mlir::FileLineColLoc>(sub))
        for (auto &[file, lo, hi] : spans)
          if (f.getFilename() == file && f.getLine() >= lo && f.getLine() <= hi)
            hit = true;
      return mlir::WalkResult::advance();
    });
    return hit;
  };
  // The statics `f` takes, by name, at the instance's types.
  auto staticsAt = [&](mlir::func::FuncOp f) {
    std::set<std::string> out;
    auto taken = f->getAttrOfType<mlir::ArrayAttr>("pia.statics");
    if (!taken)
      return out;
    auto from = proof->getAttrOfType<mlir::ArrayAttr>("pia.type_args");
    auto to = inst->getAttrOfType<mlir::ArrayAttr>("pia.type_args");
    for (auto key : taken.getAsRange<mlir::StringAttr>())
      out.insert(from && to ? atTypesOf(key.getValue(), from, to)
                            : key.getValue().str());
    return out;
  };
  // The proof takes `count u8` and `count t` as two statics, which they are
  // not at an instance where `t` is `u8` (#1895).
  const std::set<std::string> held = staticsAt(proof);
  if (!held.empty()) {
    auto own = inst->getAttrOfType<mlir::ArrayAttr>("pia.statics");
    if (held.size() !=
        proof->getAttrOfType<mlir::ArrayAttr>("pia.statics").size())
      return false;
    for (const std::string &key : held)
      if (!own || !llvm::is_contained(own.getAsRange<mlir::StringAttr>(), key))
        return false;
  }
  // Whether the instance's callee `a` takes a static that the proof holds
  // and does not give its own callee `b`, whose call it took to leave the
  // static alone: a function that a concept requires may use any (#1894).
  // So may it one that it changes in another module, or in code that comes
  // back (#1840).
  auto mayReenter = [](mlir::func::FuncOp f) {
    return f->hasAttr("pia.may_reenter") || f->hasAttr("pia.reenters");
  };
  auto mayChange = [](mlir::func::FuncOp f) {
    std::set<std::string> out;
    for (const char *name : {"pia.may_change", "pia.changes"})
      if (auto families = f->getAttrOfType<mlir::ArrayAttr>(name))
        for (auto family : families.getAsRange<mlir::StringAttr>())
          out.insert(family.str());
    return out;
  };
  auto takesHeld = [&](mlir::func::FuncOp a, mlir::func::FuncOp b) {
    if (held.empty() || mayReenter(b))
      return false;
    if (mayReenter(a))
      return true;
    const std::set<std::string> changed = mayChange(a), known = mayChange(b);
    for (const std::string &key : held) {
      const std::string family = key.substr(0, key.find('<'));
      if (changed.count(family) && !known.count(family))
        return true;
    }
    auto taken = a->getAttrOfType<mlir::ArrayAttr>("pia.statics");
    if (!taken)
      return false;
    const std::set<std::string> given = staticsAt(b);
    return llvm::any_of(
        taken.getAsRange<mlir::StringAttr>(), [&](mlir::StringAttr key) {
          return held.count(key.str()) && !given.count(key.str());
        });
  };
  // Whether the calls of `inst`, or only those in its contract, are those
  // of `proof`. A callee both make at their own types, `tot<pile<u8>>` for
  // `tot<pile<t>>`, is taken on its contract, so the contract must mean the
  // same there too: one that calls `count` would otherwise speak of the
  // generic `count` in the proof and of a more specific one at the instance
  // (#1724). A spec function is unfolded, so all its calls count.
  std::set<std::pair<Operation *, Operation *>> seen;
  MetBy met;
  std::function<bool(mlir::func::FuncOp, mlir::func::FuncOp, bool)> sameCalls;
  auto sameContract = [&](mlir::func::FuncOp a, mlir::func::FuncOp b) {
    if (a.isExternal() || b.isExternal() ||
        !seen.insert({a.getOperation(), b.getOperation()}).second)
      return true;
    return sameCalls(a, b, !a->hasAttr(PiaDialect::getSpecAttrName()));
  };
  // The calls of `f` to match, or only those in its contract.
  auto callsOf = [&](mlir::func::FuncOp f, bool contract) {
    llvm::SmallVector<mlir::func::CallOp> calls;
    f.walk([&](mlir::func::CallOp c) {
      // A callee's cost bound is read through calls of its contract, which
      // may differ at the instance (a concrete requirement with a constant
      // bound), and which the concept's use check proved within the
      // requirement's bound the proof reads (#1246).
      // A requirement's precondition, which the proof states at each call
      // because the requirement's uninterpreted function cannot (ADR 0044),
      // is checked at the instance by its concrete callee instead, on a
      // contract the use check proved weaker.
      if (c->hasAttr("pia.cost_bound") || c->hasAttr("pia.requirement_pre") ||
          (contract && !c->hasAttr("pia.in_contract")))
        return;
      if (!spans.empty() && inSpan(c.getLoc()))
        return;
      // What the type given for a parameter says of its values, which the
      // proof has of none and which holds of each that the body passes on.
      if (c->hasAttr("pia.arg_invariant"))
        return;
      // Where the proof has `=` on a stand-in, the instance at a record
      // calls the record's derived equality, which is the same relation.
      // `size_of t` over sorts is a call of `pia.size_of<t>`, at the
      // instance a constant (#1513).
      mlir::func::FuncOp callee = facts.functions.lookup(c.getCallee());
      if (!callee || (!callee->hasAttr("pia.structural_eq") &&
                      !callee->hasAttr("pia.generic_eq") &&
                      !callee->hasAttr("pia.generic_size")))
        calls.push_back(c);
    });
    return calls;
  };
  // The cost piac inferred for each callee with no clause on a counter: an
  // instance's callee may reach a costlier function than the proof's did,
  // and the proof's bound holds only of what it added up (#1749).
  auto inferredCosts = [](mlir::func::FuncOp f) {
    std::map<std::pair<llvm::StringRef, llvm::StringRef>, llvm::APInt> costs;
    f.walk([&](ConstantOp c) {
      if (auto of = c->getAttrOfType<mlir::ArrayAttr>("pia.inferred_cost"))
        costs.try_emplace({mlir::cast<mlir::StringAttr>(of[0]).getValue(),
                           mlir::cast<mlir::StringAttr>(of[1]).getValue()},
                          c.getValue());
    });
    return costs;
  };
  auto myCosts = inferredCosts(inst), proofCosts = inferredCosts(proof);
  auto costsNoMore = [&](mlir::func::FuncOp a, mlir::func::FuncOp b) {
    for (auto &[of, cost] : myCosts)
      if (of.first == a.getSymName()) {
        auto theirs = proofCosts.find({b.getSymName(), of.second});
        if (theirs == proofCosts.end() || cost.ugt(theirs->second))
          return false;
      }
    return true;
  };
  // The comparisons of floats in `f`, or only those in its contract. Where
  // the proof has equality in a stand-in's sort, an instance at floats
  // compares their bits (IRGen's meansSame); one that asks IEEE's equality
  // instead, which a NaN does not have with itself, is not what the proof
  // proves (#2191).
  auto floatCompares = [](mlir::func::FuncOp f, bool contract) {
    unsigned n = 0;
    f.walk([&](mlir::arith::CmpFOp c) {
      n += !contract || c->hasAttr("pia.in_contract");
    });
    return n;
  };
  sameCalls = [&](mlir::func::FuncOp inst, mlir::func::FuncOp proof,
                  bool contract) {
    if (floatCompares(inst, contract) != floatCompares(proof, contract))
      return false;
    auto mine = callsOf(inst, contract), theirs = callsOf(proof, contract);
    if (mine.size() != theirs.size())
      return false;
    for (auto [mineCall, theirCall] : llvm::zip(mine, theirs)) {
      mlir::func::FuncOp a = facts.functions.lookup(mineCall.getCallee());
      mlir::func::FuncOp b = facts.functions.lookup(theirCall.getCallee());
      if (!a || !b || takesHeld(a, b))
        return false;
      // The proof took two calls of `b` with the same arguments to give the
      // same, which two of `a` may not: one that meets a requirement with an
      // atomic counter, say (#2305).
      if (facts.varying.contains(a) && facts.repeats(b))
        return false;
      if (isRequirement(b))
        met[b.getSymName().str()].insert(a.getSymName().str());
      if (b->hasAttr("pia.generic_proof") &&
          b->hasAttr(PiaDialect::getAbstractAttrName())) {
        if (!returns(module, a))
          return false;
        continue;
      }
      // A requirement that writes or returns a record, which the proof calls
      // on its contract (#770): the instance calls the function that meets
      // it, whose contract the use check proved implies the requirement's,
      // and which, like any callee, its own proof showed returns.
      if (b->hasAttr("pia.generic_proof") && b->hasAttr("pia.requirement"))
        continue;
      if (b->hasAttr("pia.generic_proof")) {
        // A higher-order function the proof calls at its stand-ins, proved by
        // that function's own proof: the instance's call must be an instance
        // of the same proof. So must one of another generic.
        auto by = b->getAttrOfType<mlir::StringAttr>("pia.proved_by");
        std::string base =
            by ? by.getValue().str() : b.getSymName().split('<').first.str();
        mlir::StringAttr of = madeOf(a);
        // A spec function over function values, such as a law, made at the
        // proof's abstract function and at the instance's argument: the
        // same definition of each argument (ADR 0044, step 6).
        bool overFunction = !by && a->hasAttr(PiaDialect::getSpecAttrName()) &&
                            b->hasAttr(PiaDialect::getSpecAttrName()) &&
                            a.getSymName().split('[').first ==
                                b.getSymName().split('[').first &&
                            b.getSymName().contains('[');
        if ((!overFunction && (!of || of.getValue() != base)) ||
            !sameContract(a, b) || !costsNoMore(a, b))
          return false;
        continue;
      }
      if (a.getSymName() != b.getSymName())
        return false;
    }
    return true;
  };
  // Whether what the proof assumed of its concepts is what their use checks
  // prove at the instance's types. A requirement's `ensures result = helper
  // x` is, unless `helper` is another function there (#1748).
  auto sameAssumptions = [&]() {
    auto concepts = proof->getAttrOfType<mlir::ArrayAttr>("pia.concepts");
    if (!concepts || facts.assumed.empty())
      return true;
    auto from = proof->getAttrOfType<mlir::ArrayAttr>("pia.type_args");
    auto to = inst->getAttrOfType<mlir::ArrayAttr>("pia.type_args");
    for (auto c : concepts.getAsRange<mlir::StringAttr>()) {
      auto assumed = facts.assumed.find(c.getValue());
      if (assumed == facts.assumed.end())
        continue;
      if (!from || !to || from.size() != to.size())
        return false;
      std::string key = atTypesOf(c.getValue(), from, to);
      if (key == c.getValue())
        continue;
      for (mlir::func::FuncOp fact : assumed->second) {
        llvm::StringRef name = fact.getSymName().drop_front(c.size() + 1);
        // At another proof's stand-ins, the concept may be promised too.
        mlir::func::FuncOp check =
            facts.functions.lookup(cat(key, ".", name.str()));
        bool law = name.consume_back(".law");
        name.consume_back(".contract");
        auto checks = facts.checks.find(key);
        if (!check && checks != facts.checks.end())
          for (mlir::func::FuncOp f : checks->second) {
            // `Ord<u8>.irreflexive`, or `Ord<u8>.M.less(u8).contract` for the
            // function that meets `less`.
            llvm::StringRef proves = f.getSymName();
            if (!proves.consume_front(key) || !proves.consume_front("."))
              continue;
            if (proves.consume_back(".contract") == law)
              continue;
            if (!law) {
              proves = proves.take_until(
                  [](char c) { return llvm::StringRef("<(#[").contains(c); });
              if (proves.contains('.'))
                proves = proves.rsplit('.').second;
            }
            if (proves != name)
              continue;
            if (check)
              return false;
            check = f;
          }
        if (!check || !sameCalls(check, fact, /*contract=*/true))
          return false;
      }
    }
    return true;
  };
  if (!sameCalls(inst, proof, /*contract=*/false) || !sameAssumptions())
    return false;
  for (auto &[requirement, by] : met)
    metBy[requirement].insert(by.begin(), by.end());
  return true;
}

// Marks each function in a cycle of two or more functions that call each
// other with `pia.recursive_group`, one number per cycle (a strongly
// connected component of the call graph). A call is taken on its callee's
// contract, and a cycle of calls that each assume the next one's contract
// proves anything, `ensures false` included, unless something shows the
// cycle ends; so a call within a group is a termination goal. Calls
// in contracts count, since a lemma or a contract may run the cycle.
// Imported functions are only contracts here, and imports form a DAG, so
// a cycle never leaves the module.
static void markRecursiveGroups(mlir::ModuleOp module) {
  llvm::SmallVector<mlir::func::FuncOp> fns;
  llvm::DenseMap<Operation *, unsigned> index;
  for (auto fn : module.getOps<mlir::func::FuncOp>()) {
    fn->removeAttr("pia.recursive_group");
    if (fn.isExternal() || fn->hasAttr(PiaDialect::getImportAttrName()))
      continue;
    index[fn.getOperation()] = fns.size();
    fns.push_back(fn);
  }
  std::vector<llvm::SmallVector<unsigned>> edges(fns.size());
  llvm::DenseMap<mlir::StringAttr, Operation *> byName;
  for (auto fn : fns)
    byName[fn.getSymNameAttr()] = fn.getOperation();
  for (unsigned i = 0; i < fns.size(); ++i)
    fns[i].walk([&](Operation *op) {
      mlir::StringAttr callee;
      if (auto c = mlir::dyn_cast<mlir::func::CallOp>(op))
        callee = c.getCalleeAttr().getAttr();
      // A generator's steps run its body, whose proof they rest on.
      else if (auto g = mlir::dyn_cast<GeneratorOp>(op))
        callee = g.getBodyAttr();
      auto hit = byName.find(callee);
      if (callee && hit != byName.end())
        edges[i].push_back(index[hit->second]);
    });
  // Tarjan's algorithm, iterative so a long chain of calls cannot exhaust
  // the stack.
  constexpr unsigned unseen = ~0u;
  std::vector<unsigned> order(fns.size(), unseen), low(fns.size(), 0);
  std::vector<bool> onStack(fns.size(), false);
  std::vector<unsigned> stack;
  unsigned next = 0;
  int64_t group = 0;
  OpBuilder b(module.getContext());
  for (unsigned root = 0; root < fns.size(); ++root) {
    if (order[root] != unseen)
      continue;
    std::vector<std::pair<unsigned, unsigned>> work{{root, 0}};
    order[root] = low[root] = next++;
    stack.push_back(root);
    onStack[root] = true;
    while (!work.empty()) {
      unsigned v = work.back().first;
      if (work.back().second < edges[v].size()) {
        unsigned w = edges[v][work.back().second++];
        if (order[w] == unseen) {
          order[w] = low[w] = next++;
          stack.push_back(w);
          onStack[w] = true;
          work.emplace_back(w, 0);
        } else if (onStack[w]) {
          low[v] = std::min(low[v], order[w]);
        }
        continue;
      }
      unsigned done = v;
      work.pop_back();
      if (!work.empty())
        low[work.back().first] = std::min(low[work.back().first], low[done]);
      if (low[done] != order[done])
        continue;
      llvm::SmallVector<unsigned> members;
      unsigned w;
      do {
        w = stack.back();
        stack.pop_back();
        onStack[w] = false;
        members.push_back(w);
      } while (w != done);
      // A function that only calls itself is direct recursion, which
      // stepCall already checks.
      if (members.size() < 2)
        continue;
      for (unsigned m : members)
        fns[m]->setAttr("pia.recursive_group", b.getI64IntegerAttr(group));
      ++group;
    }
  }
}

// The SHA-256 of the module as the verifier is given it, locations
// included: a manifest's name (ADR 0115, decision 8, C1). It covers the
// source and every interface and constant the front end read, as far as
// they reach the goals.
std::string moduleHash(mlir::ModuleOp module) {
  std::string text;
  llvm::raw_string_ostream os(text);
  module->print(os, mlir::OpPrintingFlags()
                        .enableDebugInfo(/*enable=*/true, /*prettyForm=*/false)
                        .printGenericOpForm());
  return solve::sha256(text);
}

// Everything besides the module that decides which goals are listed and
// what each goal file holds, so that a manifest is read only by a run that
// lists the same goals as the run that wrote it.
std::string manifestOptions(const Options &options,
                            const solve::Options &solving) {
  return cat(solve::optionsText(solving), "probe-arms ",
             unsigned(options.probeArms), "\nnarrow-trust ",
             unsigned(options.narrowTrust),
             options.narrowAll ? "\nnarrow-all" : "", "\npresburger ",
             unsigned(options.presburger), "\n");
}

// A goal's key in its module's manifest. Its function, index and width
// name it; its kind, place and claim make a mismatch impossible to miss.
std::string manifestKey(mlir::func::FuncOp fn, size_t goal, unsigned width,
                        const Outcome &out) {
  return cat(fn.getSymName().str(), "\t", goal, "\t", width, "\t",
             contract::stringifyObligationKind(out.kind).str(), "\t", out.where,
             "\t", out.claim);
}

// Writes `text` to `path` through a unique file renamed into place.
bool writeAtomically(const std::string &path, llvm::StringRef text) {
  llvm::SmallString<256> tmp;
  int fd;
  if (llvm::sys::fs::createUniqueFile(path + ".%%%%%%%%.tmp", fd, tmp))
    return false;
  {
    llvm::raw_fd_ostream os(fd, /*shouldClose=*/true);
    os << text;
  }
  if (!llvm::sys::fs::rename(tmp, path))
    return true;
  llvm::sys::fs::remove(tmp);
  return false;
}

// The module's manifest in `options.manifestsDir`, if it may be trusted:
// sealed by a builder key piac trusts, written by this piac for this
// solver with these options (ADR 0115, decision 8).
std::optional<solve::Manifest> trustedManifest(const std::string &name,
                                               const Options &options,
                                               const solve::Options &solving) {
  if (options.manifestsDir.empty() || options.proofsDir.empty() ||
      options.trustedKeys.empty() || options.compilerHash.empty())
    return std::nullopt;
  llvm::SmallString<256> path(options.manifestsDir);
  llvm::sys::path::append(path, cat(name, ".manifest"));
  auto buf = llvm::MemoryBuffer::getFile(path, /*IsText=*/false,
                                         /*RequiresNullTerminator=*/false);
  if (!buf)
    return std::nullopt;
  llvm::StringRef bytes = (*buf)->getBuffer();
  std::optional<std::string_view> text = sign::unseal(
      solve::kManifestKind, std::string_view(bytes.data(), bytes.size()),
      options.trustedKeys);
  if (!text)
    return std::nullopt;
  std::optional<solve::Manifest> m =
      solve::readManifest(llvm::StringRef(text->data(), text->size()));
  if (!m || m->compiler != options.compilerHash ||
      m->solver != solving.signature ||
      m->options != manifestOptions(options, solving))
    return std::nullopt;
  return m;
}

// Whether `fn` is there only to ask for the guards of the steps that an axiom
// or another function's contract takes. A core file leaves it out: what it asks
// is a goal of that function too, from what its body does.
static bool onlyGuards(mlir::func::FuncOp fn) {
  return fn->hasAttr("pia.guards") || fn->hasAttr("pia.promise_of") ||
         fn->hasAttr("pia.promise_any");
}

// Whether a call of `callee` may run code that opens a module's state, as the
// interface of another module says.
static bool importedReenters(mlir::func::FuncOp callee) {
  return callee && callee->hasAttr(PiaDialect::getImportAttrName()) &&
         callee->hasAttr("pia.reenters");
}

// Whether a goal at `op` is that the guard of a theory's step holds.
static bool asksGuard(mlir::SymbolTable &symbols, Operation *op) {
  if (op->hasAttr("pia.guards_step"))
    return true;
  auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
  auto callee =
      call ? symbols.lookup<mlir::func::FuncOp>(call.getCallee()) : nullptr;
  return callee && callee->hasAttr("pia.guard");
}

// Whether a function raises no goal of its own here: another function's
// proof, another module's, or nothing but trust stands behind it.
static llvm::StringRef elsewhereMark(mlir::func::FuncOp fn) {
  // A declaration has no code.
  if (fn.isExternal())
    return "declaration";
  for (llvm::StringRef mark : {
           // An imported function is proved by its own module (ADR 0039).
           llvm::StringRef(PiaDialect::getImportAttrName()),
           // A foreign function's contract is trusted, not proved (#55). So
           // is a mutable function reference's proxy: every function the
           // reference can hold was checked against the proxy's contract
           // where it was bound (ADR 0071).
           llvm::StringRef("pia.extern"),
           llvm::StringRef("pia.proxy"),
           // A spec function from another module's interface is proved there.
           llvm::StringRef("pia.spec_from"),
           // A witness copy only explains another function's failures.
           llvm::StringRef("pia.witness_of"),
           // A specialisation at a proof's stand-ins of a function proved
           // once is proved by that proof (settleGenerics).
           llvm::StringRef("pia.proved_by"),
           // An imported generic's proof was made by its module (ADR 0043).
           llvm::StringRef("pia.generic_imported"),
           // A law or requirement contract of an imported concept, at a type
           // of its module, was proved by that module (ADR 0039, step 6).
           llvm::StringRef("pia.certified"),
           // A named cost's definition is its function's bound, which that
           // function's proof checks where it is written (ADR 0128, rung A).
           llvm::StringRef("pia.cost_name"),
       })
    if (fn->hasAttr(mark))
      return mark;
  return {};
}

static bool provedElsewhere(mlir::func::FuncOp fn) {
  return !elsewhereMark(fn).empty();
}

// What an operation says beside its name, what it works on and what it calls:
// `value=5 : i32`. The marks that piac leaves for itself are not its meaning.
static std::string detailOf(Operation *op) {
  std::string out;
  // A float by its bits, as the signed number that a term spells.
  if (auto c = mlir::dyn_cast<mlir::arith::ConstantOp>(op))
    if (auto f = mlir::dyn_cast<mlir::FloatAttr>(c.getValue())) {
      llvm::APInt bits = f.getValue().bitcastToAPInt();
      auto t = mlir::IntegerType::get(op->getContext(), bits.getBitWidth());
      return cat("bits=", textOf(mlir::IntegerAttr::get(t, bits)));
    }
  for (mlir::NamedAttribute a : op->getAttrs()) {
    llvm::StringRef name = a.getName().getValue();
    if (name.starts_with("pia.") || name == "callee")
      continue;
    out += cat(out.empty() ? "" : " ", name.str(), "=", textOf(a.getValue()));
  }
  // What a store does to its slot: a whole element fills it, or the one it
  // held was moved out.
  if (mlir::isa<StoreOp>(op))
    for (llvm::StringRef mark : {"pia.fills", "pia.moved_out"})
      if (op->hasAttr(mark))
        return mark.str();
  // The bytes that a call was lent by their address, which it may have
  // written, and those that it kept, which nothing may use after it.
  if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op)) {
    for (llvm::StringRef mark : {"pia.gone", "pia.range"})
      if (op->hasAttr(mark))
        return mark.str();
    // A write before it went through a slice that may view this buffer. It is
    // for the proof alone, and does nothing when the program runs.
    if (h.getOwner() && op->hasAttr("pia.lent") && !op->hasAttr("pia.written"))
      return "pia.lent";
  }
  // Its iterations run at the same time (ADR 0060).
  if (mlir::isa<mlir::scf::ForOp>(op) && op->hasAttr("pia.spread"))
    return "pia.spread";
  // Importers take the function to leave this state as it was (ADR 0144).
  if (mlir::isa<StateOp>(op) && op->hasAttr("pia.unchanged"))
    return "pia.unchanged";
  // The bytes that a call lends to a contract that asks for them, and what a
  // view of memory rests on: a contract, an `assume`, or nothing said; or the
  // contract of the C function that returned it, or an `unsafe pointer` to
  // records whose fields a cast laid side by side, or no bytes are there.
  if (mlir::isa<SliceOp>(op) && op->hasAttr("pia.lends"))
    return "pia.lends";
  if (mlir::isa<ViewOp>(op)) {
    for (llvm::StringRef mark : {"pia.asked", "pia.lent", "pia.asks",
                                 "pia.may_fail", "pia.no_bytes", "pia.vouched"})
      if (op->hasAttr(mark))
        return mark.str();
    // How many elements of its buffer make one of a view, or the other way
    // round, and which views are of the other fields of a record.
    if (auto each = op->getAttrOfType<mlir::StringAttr>("pia.each"))
      return each.str();
    if (op->hasAttr("pia.part"))
      return "pia.part";
  }
  return out;
}

// Whether `@changes` of the imported `fn` names the state that its argument
// `arg` is. The states come last, in the order of `pia.statics`.
static bool saysChanges(mlir::func::FuncOp fn, unsigned arg) {
  auto statics = fn->getAttrOfType<mlir::ArrayAttr>("pia.statics");
  auto changes = fn->getAttrOfType<mlir::ArrayAttr>("pia.changes");
  unsigned at = 0;
  for (unsigned i = 0; i < arg; ++i)
    at += fn.getArgAttr(i, "pia.static") != nullptr;
  if (!statics || at >= statics.size())
    return true;
  return changes && llvm::is_contained(changes, statics[at]);
}

// Which operands a call may write what they hold of, as core::Op::writes. What
// has no body here is known by its modifiers alone if it is abstract, such as a
// concept's requirement; other code, as C's, may write any buffer it is given.
static uint32_t writesOf(mlir::func::CallOp call, mlir::func::FuncOp callee) {
  // `=` of a generic's type, which the verifier gives as equality.
  if (callee && callee->hasAttr("pia.generic_eq"))
    return 0;
  const bool any = !callee || call->hasAttr("pia.unsafe") ||
                   (callee.isExternal() &&
                    !callee->hasAttr(PiaDialect::getAbstractAttrName()));
  // Another module's listed state, which its interface does not say the
  // function changes: that module's core file answers for it (ADR 0144).
  auto leaves = [&](unsigned i) {
    return callee->hasAttr(PiaDialect::getImportAttrName()) &&
           !callee->hasAttr("pia.reenters") &&
           callee.getArgAttr(i, PiaDialect::getSpecStateAttrName()) &&
           !saysChanges(callee, i);
  };
  uint32_t out = 0;
  for (auto [i, v] : llvm::enumerate(call.getOperands())) {
    // The function that an instance is made for (wholeInstances), which its
    // callee takes no value for.
    if (callee && i >= callee.getNumArguments())
      break;
    // A number is given by what it is.
    if (mlir::isa<IntType>(v.getType()) || v.getType().isIntOrFloat())
      continue;
    auto mods = any ? mlir::StringAttr()
                    : callee.getArgAttrOfType<mlir::StringAttr>(
                          i, PiaDialect::getModifiersAttrName());
    auto has = [&](const char *word) {
      return mods && sema::hasModifier(mods.getValue(), word);
    };
    if (any || ((has("out") || has("inout") || has("mutable")) && !leaves(i)))
      out |= uint32_t(1) << std::min<size_t>(i, 31);
  }
  return out;
}

// The module as its core file holds it, with its goals' outcomes. `dropped`
// says which shared proofs did not hold, so that their goals were dropped.
static std::vector<core::Function>
coreOf(mlir::ModuleOp module, llvm::ArrayRef<Outcome> outcomes,
       llvm::ArrayRef<Operation *> opOf,
       llvm::function_ref<bool(mlir::func::FuncOp)> dropped, CoreTerms &terms,
       const ModuleScan &scan, MetBy metBy) {
  llvm::StringMap<mlir::func::FuncOp> functions;
  for (auto fn : module.getOps<mlir::func::FuncOp>())
    functions[fn.getSymName()] = fn;
  llvm::DenseMap<Operation *, llvm::SmallVector<size_t, 2>> outcomesOf;
  for (auto [i, op] : llvm::enumerate(opOf))
    outcomesOf[op].push_back(i);
  auto text = [](mlir::func::FuncOp fn, llvm::StringRef name) {
    auto a = fn->getAttrOfType<mlir::StringAttr>(name);
    return a ? a.getValue().str() : std::string();
  };
  // IRGen names the proof of a copy that passes a proof's own stand-ins on,
  // so their calls are the same but for the requirements.
  auto callsOf = [](mlir::func::FuncOp fn) {
    llvm::SmallVector<mlir::func::CallOp> calls;
    fn.walk([&](mlir::func::CallOp c) { calls.push_back(c); });
    return calls;
  };
  // An imported generic that calls itself does so at its own stand-ins.
  auto copied = [&](mlir::func::FuncOp fn) {
    llvm::StringRef mark = elsewhereMark(fn);
    if (mark == "pia.generic_imported" && madeOf(fn) &&
        madeOf(fn) == fn->getAttr("pia.generic_proof"))
      return madeOf(fn);
    return mark == "pia.proved_by" ? fn->getAttrOfType<mlir::StringAttr>(mark)
                                   : mlir::StringAttr();
  };
  for (auto fn : module.getOps<mlir::func::FuncOp>()) {
    mlir::StringAttr by = copied(fn);
    auto proof = by ? functions.lookup(cat("definition of ", by.str())) : fn;
    if (!by || !proof)
      continue;
    auto mine = callsOf(fn), theirs = callsOf(proof);
    if (mine.size() != theirs.size())
      continue;
    for (auto [a, b] : llvm::zip(mine, theirs))
      if (auto of = functions.lookup(b.getCallee()); of && isRequirement(of))
        metBy[of.getSymName().str()].insert(a.getCallee().str());
  }
  std::vector<core::Function> out;
  // The instances and copies, and the proof that each rests on.
  llvm::StringMap<std::string> onProofs;
  for (auto fn : module.getOps<mlir::func::FuncOp>()) {
    if (onlyGuards(fn))
      continue;
    // One that is proved on its own is compared with no proof.
    const bool whole = fn->hasAttr("pia.whole");
    auto instance =
        whole ? onProofs.find(fn.getSymName().drop_front(kWhole.size()))
              : onProofs.end();
    if (whole && instance == onProofs.end())
      continue;
    core::Function f;
    f.name = fn.getSymName().str();
    f.spec = fn->hasAttr(PiaDialect::getSpecAttrName());
    llvm::StringRef mark = elsewhereMark(fn);
    if (whole) {
      f.settled = core::Settled::Instance;
      f.why = instance->second;
    } else if (mlir::StringAttr by = copied(fn)) {
      f.settled = core::Settled::Copy;
      f.why = cat("definition of ", by.str());
    } else if (!mark.empty()) {
      // Whether two calls of an import with the same arguments give the same
      // result, which its body, not here, would say.
      const bool repeats = mark == PiaDialect::getImportAttrName() &&
                           !saidToVary(fn) && !fn->hasAttr("pia.requirement");
      f.settled = core::Settled::Elsewhere;
      f.why = repeats ? "pia.repeats" : mark.str();
    } else if (fn->hasAttr("pia.lean")) {
      f.settled = core::Settled::Lean;
      f.why = text(fn, "pia.lean");
    } else if (fn->hasAttr(PiaDialect::getAxiomAttrName())) {
      f.settled = core::Settled::Axiom;
      f.why = theoryOf(fn);
    } else if (fn->hasAttr("pia.applies") || fn->hasAttr("pia.carrier") ||
               fn->hasAttr("pia.searched")) {
      // One question about an axiom, a model or a theory, not a function's
      // proof (ADR 0102).
      f.settled = core::Settled::Elsewhere;
      f.why = fn->hasAttr("pia.applies")   ? "pia.applies"
              : fn->hasAttr("pia.carrier") ? "pia.carrier"
                                           : "pia.searched";
    } else if (dropped(fn)) {
      f.settled = core::Settled::Dropped;
      f.why = text(fn, "pia.generic_proof");
    } else if (fn->hasAttr("pia.instance_of") &&
               llvm::any_of(outcomesOf.lookup(fn), [&](size_t i) {
                 return outcomes[i].method == "generic";
               })) {
      f.settled = core::Settled::Instance;
      f.why = cat("definition of ", text(fn, "pia.instance_of"));
    }
    auto width = llvm::find_if(terms.widths, [&](const auto &w) {
      return w.first == fn.getSymName();
    });
    if (width != terms.widths.end() &&
        fn.walk([&](mlir::LoopLikeOpInterface loop) {
            // One that carries no value has none to say what it does to.
            return loop->getNumResults() == 0 || terms.loops.contains(loop)
                       ? mlir::WalkResult::advance()
                       : mlir::WalkResult::interrupt();
          }).wasInterrupted())
      addLoops(module, scan, fn, width->second, terms);
    // The code of a theory's step is its guard's, whose preconditions are those
    // that a call of the step has to meet (ADR 0144, section 1).
    auto guard = fn->getAttrOfType<mlir::FlatSymbolRefAttr>("pia.guard");
    mlir::func::FuncOp code = guard ? functions.lookup(guard.getValue()) : fn;
    const llvm::DenseMap<Operation *, uint32_t> indexOf = coreIndex(code);
    llvm::DenseMap<Value, uint32_t> valueAt;
    auto number = [&](mlir::ValueRange values) {
      for (Value v : values) {
        valueAt.try_emplace(v, f.values.size());
        auto said = terms.values.find(v), length = terms.lengths.find(v);
        f.values.push_back(
            {textOf(v.getType()),
             said == terms.values.end() ? 0 : said->second.second + 1,
             length == terms.lengths.end() ? 0 : length->second.second + 1});
      }
    };
    code.walk<mlir::WalkOrder::PreOrder>([&](Operation *op) {
      if (op == code) {
        number(code.getArguments());
        // A declaration has parameters but no code to read them.
        if (code.isExternal())
          for (mlir::Type t : fn.getArgumentTypes())
            f.values.push_back({textOf(t), 0, 0});
        f.params = f.values.size();
        return;
      }
      core::Op o;
      o.name = op->getName().getStringRef().str();
      if (op->getParentOp() != code)
        o.parent = indexOf.at(op->getParentOp()) + 1;
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op)) {
        o.callee = call.getCallee().str();
        auto known = call->getAttrOfType<mlir::IntegerAttr>("pia.writes");
        o.writes =
            known
                ? static_cast<uint32_t>(known.getValue().getZExtValue())
                : writesOf(call, FunctionIndex::callee(&scan.functions, call));
        if (auto keeps =
                call->getAttrOfType<mlir::DenseI32ArrayAttr>("pia.may_keep")) {
          o.keeps = keeps[0];
          o.keepsToWrite = keeps[1];
        }
      }
      // Whose result the state starts as.
      if (auto starts = op->getAttrOfType<mlir::StringAttr>("pia.starts"))
        o.callee = starts.str();
      for (size_t i : outcomesOf.lookup(op))
        o.goals.push_back({static_cast<uint32_t>(outcomes[i].kind),
                           static_cast<uint32_t>(outcomes[i].status),
                           outcomes[i].claim,
                           // Of the query that gave the outcome.
                           terms.goals[{i, outcomes[i].fallback}]});
      if (auto it = terms.loops.find(op); it != terms.loops.end())
        o.loop = it->second.second;
      o.detail = detailOf(op);
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
          call &&
          importedReenters(FunctionIndex::callee(&scan.functions, call)))
        o.detail = "pia.reenters";
      o.region = op->getParentRegion()->getRegionNumber();
      for (Value v : op->getOperands())
        o.operands.push_back(valueAt.at(v));
      number(op->getResults());
      o.results = op->getNumResults();
      for (mlir::Region &r : op->getRegions())
        for (mlir::Block &b : r)
          number(b.getArguments());
      o.values = f.values.size();
      f.ops.push_back(std::move(o));
    });
    if (auto t = terms.functions.find(fn); t != terms.functions.end())
      f.terms = std::move(t->second);
    core::arrange(f);
    dropMadeByCalls(f, terms);
    if (f.settled == core::Settled::Instance ||
        f.settled == core::Settled::Copy)
      onProofs[f.name] = f.why;
    out.push_back(std::move(f));
    // What gives a constant of the target's theory where the module runs.
    if (auto by = text(fn, "pia.target_value");
        fn.isExternal() && fn.getNumArguments() == 0 && functions.count(by)) {
      core::Function given;
      given.name = cat("target ", fn.getSymName().str());
      given.settled = core::Settled::Target;
      given.why = fn.getSymName().str();
      given.ops.push_back({"pia.meets", 0, by});
      out.push_back(std::move(given));
    }
    if (!isRequirement(fn))
      continue;
    // What met it at the instances that rest on a proof that calls it.
    core::Function met;
    met.name = cat("met ", fn.getSymName().str());
    met.settled = core::Settled::Met;
    met.why = fn.getSymName().str();
    if (auto by = metBy.find(met.why); by != metBy.end())
      for (const std::string &name : by->second)
        met.ops.push_back({"pia.meets", 0, name});
    out.push_back(std::move(met));
  }
  // The contracts the calls read, at each width a caller was encoded at.
  mlir::SymbolTable symbols(module);
  std::set<std::pair<std::string, unsigned>> called;
  for (const auto &[name, width] : terms.widths)
    if (auto fn = symbols.lookup<mlir::func::FuncOp>(name))
      fn.walk([&, w = width](mlir::func::CallOp c) {
        called.insert({c.getCallee().str(), w});
      });
  // A specification's calls unfold to the calls of their bodies.
  auto meant = called;
  for (const auto &[key, how] : terms.calledAs)
    meant.insert(key);
  std::vector<std::pair<std::string, unsigned>> work(meant.begin(),
                                                     meant.end());
  auto plainCallees = [&](mlir::func::FuncOp fn) {
    std::vector<std::string> out;
    fn.walk([&](mlir::func::CallOp c) {
      auto callee = symbols.lookup<mlir::func::FuncOp>(c.getCallee());
      if (callee && !callee->hasAttr(PiaDialect::getSpecAttrName()))
        out.push_back(c.getCallee().str());
    });
    return out;
  };
  while (!work.empty()) {
    auto [name, width] = std::move(work.back());
    work.pop_back();
    if (auto fn = symbols.lookup<mlir::func::FuncOp>(name))
      fn.walk([&, w = width](mlir::func::CallOp c) {
        if (meant.insert({c.getCallee().str(), w}).second)
          work.emplace_back(c.getCallee().str(), w);
      });
  }
  // A function's own goals assume its contract.
  for (const auto &[name, width] : terms.widths)
    called.emplace(name, width);
  // And that of a wrapper assumes that a state, which may be another module's,
  // starts as the function that gives its first value promises.
  for (const auto &[name, width] : terms.widths)
    if (auto fn = symbols.lookup<mlir::func::FuncOp>(name))
      fn.walk([&, w = width](StateOp op) {
        if (auto starts = op->getAttrOfType<mlir::StringAttr>("pia.starts"))
          called.emplace(starts.str(), w);
      });
  // And a definition has the bodies of functions that are no specification,
  // which their contracts say.
  for (const auto &[name, width] : meant)
    if (auto fn = symbols.lookup<mlir::func::FuncOp>(name))
      for (std::string &callee : plainCallees(fn))
        called.emplace(std::move(callee), width);
  std::set<std::pair<std::string, unsigned>> stated = meant;
  stated.insert(called.begin(), called.end());
  for (const auto &key : stated) {
    const std::string &name = key.first;
    const unsigned width = key.second;
    auto fn = symbols.lookup<mlir::func::FuncOp>(name);
    // Of a function with no body, only an abstract one is stated.
    if (!fn || onlyGuards(fn) ||
        (fn.isExternal() && !fn->hasAttr(PiaDialect::getAbstractAttrName())))
      continue;
    auto rowOf = [&](core::Settled settled, llvm::StringRef what,
                     const Encoder::CalledAs &of = {}, bool known = true) {
      core::Function f;
      f.name = cat(what, name, " ", width);
      f.settled = settled;
      f.why = name;
      f.contract = statedTerms(
                       module, scan, fn, width, f.terms,
                       [&](Encoder &enc) {
                         if (fn.isExternal())
                           enc.runAbstract(settled == core::Settled::Meaning);
                         else if (settled == core::Settled::Meaning)
                           enc.runMeaning(terms.calledAs[key], of, known);
                         else
                           enc.runContract(terms.buffers[key]);
                       },
                       &f.values)
                       .facts;
      f.params = f.values.size();
      return f;
    };
    auto add = [&](core::Function f) {
      // Nothing to say of a call.
      if (f.contract == 0)
        return;
      core::arrange(f);
      out.push_back(std::move(f));
    };
    if (called.contains(key))
      add(rowOf(core::Settled::Contract, "contract "));
    if (!meant.contains(key))
      continue;
    // What a row states holds where all that it asks for does. A call made in
    // a way that asks for something else has a row of its own. So has each way
    // that gives another term, of a function whose definition has the body of
    // one that it calls: that call is then one term in each row.
    const auto meaning = core::Settled::Meaning;
    const bool unfolds = !plainCallees(fn).empty();
    auto asks = [&](const core::Function &f) {
      return llvm::count_if(f.terms.facts(), [&](const core::Fact &fact) {
        return unfolds || fact.axiom == "requires";
      });
    };
    Encoder::CalledAs same, other;
    if (const auto &ways = terms.calledAs[key]; !ways.empty()) {
      const auto least = asks(rowOf(meaning, "meaning "));
      for (const std::string &how : ways)
        (asks(rowOf(meaning, "meaning ", {how})) == least ? same : other)
            .insert(how);
    }
    add(rowOf(meaning, "meaning ", same));
    for (const std::string &how : other) {
      core::Function f = rowOf(meaning, "meaning ", {how}, false);
      f.name += " " + how;
      add(std::move(f));
    }
  }
  // What a division gives, at each width a goal divides at.
  std::set<std::string> dividing;
  for (const core::Function &f : out)
    if (llvm::any_of(f.terms.terms(), [](const core::Term &t) {
          return t.op == "smt.bv.sdiv" || t.op == "smt.bv.srem";
        }))
      dividing.insert(f.name);
  std::map<unsigned, mlir::func::FuncOp> divided;
  for (const auto &[name, width] : terms.widths)
    if (dividing.contains(name))
      if (auto fn = symbols.lookup<mlir::func::FuncOp>(name))
        divided.emplace(width, fn);
  using Division = Encoder::Division;
  const std::pair<Division, llvm::StringRef> divisions[] = {
      {Division::Any, "any division "},
      {Division::Positive, "positive division "},
      {Division::Unsigned, "division "},
      {Division::Quotient, "signed quotient "},
      {Division::Remainder, "signed remainder "}};
  for (const auto &[width, fn] : divided)
    for (const auto &[of, name] : divisions) {
      core::Function f;
      f.name = cat(name, width);
      f.settled = core::Settled::Meaning;
      f.why = "division";
      f.contract = statedTerms(module, scan, fn, width, f.terms,
                               [of = of](Encoder &enc) { enc.runDivision(of); })
                       .facts;
      core::arrange(f);
      out.push_back(std::move(f));
    }
  // What a value of each recursive type is, at each width a goal has one.
  std::map<std::pair<std::string, unsigned>, mlir::func::FuncOp> recursive;
  for (auto d : module.getOps<DatatypeOp>()) {
    std::set<std::string> uses;
    for (const core::Function &f : out)
      if (llvm::any_of(
              f.terms.terms(),
              [sort = Encoder::recSort(d.getSymName())](const core::Term &t) {
                return llvm::StringRef(t.sort).contains(sort);
              }))
        uses.insert(f.name);
    for (const auto &[name, width] : terms.widths)
      if (uses.contains(name))
        if (auto fn = symbols.lookup<mlir::func::FuncOp>(name))
          recursive.emplace(std::pair(d.getSymName().str(), width), fn);
  }
  for (const auto &[key, fn] : recursive) {
    core::Function f;
    f.name = cat("recursive ", key.first, " ", key.second);
    f.settled = core::Settled::Meaning;
    f.why = "recursive";
    auto type = RecType::get(module.getContext(), key.first);
    f.contract =
        statedTerms(module, scan, fn, key.second, f.terms, [&](Encoder &enc) {
          enc.runRecursive(type);
        }).facts;
    core::arrange(f);
    out.push_back(std::move(f));
  }
  // The axioms that the goals assume, at each width one was encoded at.
  std::map<unsigned, std::set<std::string>> assumed;
  std::map<std::string, std::set<std::string>> assumedBy;
  for (const core::Function &f : out)
    for (const core::Fact &x : f.terms.facts())
      if (!x.axiom.empty() && f.contract == 0)
        assumedBy[f.name].insert(solve::axiomOf(x.axiom));
  for (const auto &[name, width] : terms.widths)
    if (auto it = assumedBy.find(name); it != assumedBy.end())
      assumed[width].insert(it->second.begin(), it->second.end());
  for (const auto &[width, names] : assumed) {
    llvm::SmallVector<mlir::func::FuncOp> axioms;
    for (const std::string &name : names)
      if (auto fn = symbols.lookup<mlir::func::FuncOp>(name);
          fn && fn->hasAttr(PiaDialect::getAxiomAttrName()))
        axioms.push_back(fn);
    if (axioms.empty())
      continue;
    core::Function f;
    f.name = cat("laws ", width);
    f.settled = core::Settled::Laws;
    f.contract = statedTerms(module, scan, axioms.front(), width, f.terms,
                             [&](Encoder &enc) { enc.runLaws(axioms); })
                     .facts;
    core::arrange(f);
    out.push_back(std::move(f));
  }
  return out;
}

std::optional<CallRequires> callRequires(mlir::ModuleOp module,
                                         mlir::func::FuncOp fn) {
  module.getContext()->loadDialect<mlir::smt::SMTDialect>();
  const ModuleScan scan(module);
  const unsigned width = encodingWidth(module, fn);
  std::vector<Goal> goals;
  buildQuery(module, scan, fn, width, -1, goals);
  // The intervals know what they prove, so only the rest is worth asking. A
  // spec function that the property's ensures calls has a requires too, which
  // says nothing of the rows.
  auto hard = llvm::find_if(goals, [](const Goal &g) {
    return g.kind == ObligationKind::requires_ && !g.skipped &&
           !g.byIntervals && mlir::isa<mlir::func::CallOp>(g.op) &&
           !g.op->hasAttr("pia.in_contract");
  });
  if (hard == goals.end())
    return std::nullopt;
  std::vector<Goal> unused;
  Query q = buildQuery(module, scan, fn, width,
                       static_cast<int>(hard - goals.begin()), unused,
                       /*allAxioms=*/false, /*vacuity=*/true);
  if (q.smtlib.empty() || !q.reached)
    return std::nullopt;
  q.params.resize(fn.getNumArguments());
  return CallRequires{scriptOf(q.smtlib), width, std::move(q.params)};
}

std::vector<Outcome> verifyModule(mlir::ModuleOp module,
                                  const Options &options, Stats *stats) {
  auto start = std::chrono::steady_clock::now();
  Stats st;
  // ADR 0115, decision 8: the manifest this run writes or reads, named by
  // the module it lists.
  const solve::Options solvingOptions = solveOptions(options);
  bool writeManifest =
      !options.goalsDir.empty() && !options.compilerHash.empty();
  std::string manifestName;
  if (writeManifest || !options.manifestsDir.empty())
    manifestName = moduleHash(module);
  std::optional<solve::Manifest> given =
      trustedManifest(manifestName, options, solvingOptions);
  solve::Manifest written;
  // The goals written to the manifest, by their outcomes, whose goal files
  // are named once they are written (writeGoalFile).
  std::vector<std::pair<size_t, std::string>> manifestGoals;
  if (writeManifest) {
    written.compiler = options.compilerHash;
    written.solver = solvingOptions.signature;
    written.options = manifestOptions(options, solvingOptions);
  }
  module.getContext()->loadDialect<mlir::smt::SMTDialect>();
  // The encoding has no records: each record value becomes its fields.
  // For the core file, each instance as its proof has it. They are no part of
  // the module while it is proved.
  std::vector<mlir::func::FuncOp> whole;
  if (!options.coreFile.empty()) {
    mlir::SymbolTable names(module);
    whole = wholeInstances(module, [&](mlir::func::CallOp call) {
      return writesOf(call, names.lookup<mlir::func::FuncOp>(call.getCallee()));
    });
  }
  (void)transforms::scalarizeRecords(module);
  for (mlir::func::FuncOp f : whole) {
    f->remove();
    if (!f.getSymName().starts_with(kWhole))
      continue;
    f->removeAttr("pia.generic_proof");
    f->setAttr("pia.whole", mlir::UnitAttr::get(module.getContext()));
  }
  markRecursiveGroups(module);
  // Every function's encoding width looks up the functions it reaches;
  // the verifier adds and erases none, so one index serves them all.
  mlir::SymbolTable symbols(module);
  // What every goal's encoding reads of the whole module, found once: the
  // verifier changes no call and adds no function until probeAccesses.
  const ModuleScan scan(module);
  // Goals are listed on this thread, function by function; their queries
  // are encoded and solved on --jobs threads (encodeJobs, solveAll).
  std::vector<Outcome> outcomes;
  std::vector<Operation *> opOf;  // the op that raised each outcome
  llvm::DenseSet<Operation *> partial;  // ops with an unselected goal
  // Functions --verify-only cannot select a goal of, so their goals were
  // never built (#1423).
  llvm::DenseSet<Operation *> unbuilt;
  std::vector<Job> jobs;
  // The SMT goals, for the vacuity check.
  std::vector<Proof> proofs;
  std::vector<Probe> probes, hazards;
  // Each function's goal ops, by their index in its walk (#758).
  std::map<Operation *, std::vector<Operation *>> goalOps;
  if (options.probeArms)
    module->setAttr(kProbeArms, mlir::UnitAttr::get(module.getContext()));
  // Each function's witness copy in a model (ADR 0036), and its goals.
  std::map<std::string, mlir::func::FuncOp> witnessOf;
  for (auto fn : module.getOps<mlir::func::FuncOp>())
    if (auto w = fn->getAttrOfType<mlir::StringAttr>("pia.witness_of"))
      witnessOf[w.getValue().str()] = fn;
  std::map<Operation *, std::vector<Goal>> witnessGoals;
  // The SMT goals listed but not yet encoded, each with its job.
  std::vector<PendingJob> pending;
  CoreTerms coreTermsOf;
  CoreTerms *coreTerms = options.coreFile.empty() ? nullptr : &coreTermsOf;
  // A spec function's SMT goals, asked again with its guards if one under a
  // guard fails (#973; Encoder::guards_).
  struct SpecGoal {
    size_t outcome;
    mlir::func::FuncOp fn;
    size_t goal;
    unsigned width;
    bool guarded;
  };
  std::vector<SpecGoal> specGoals;
  // Its goals that intervals proved, for the core file: one after a goal
  // that is asked again with its guards assumes that goal as it was proved.
  std::vector<SpecGoal> intervalGoals;
  // A goal asked without the assertions it does not reach (#2112), asked
  // again with them when that fails.
  struct WholeGoal {
    size_t outcome;
    mlir::func::FuncOp fn;
    size_t goal;
    unsigned width;
    bool guards;
  };
  std::vector<WholeGoal> wholeGoals;
  // Encodes the pending goals' queries in parallel, then, in the order
  // they were listed, does what the encoding used to do inline: the
  // outcomes' axioms and premises, --dump-smt and the vacuity list. So
  // the output is the same whatever the number of threads.
  // The proof of a goal that the trusted manifest names and a trusted
  // verdict proves, if there is one. A goal the manifest does not list,
  // or lists with a fallback query but no fallback axioms, is encoded.
  auto signedProof = [&](mlir::func::FuncOp fn, size_t goal, unsigned width,
                         const Outcome &out) -> std::optional<solve::Verdict> {
    if (!given)
      return std::nullopt;
    auto e = given->goals.find(manifestKey(fn, goal, width, out));
    if (e == given->goals.end())
      return std::nullopt;
    std::optional<solve::Verdict> v =
        solve::trustedVerdict(options.proofsDir, e->second.goal,
                              solvingOptions.signature, options.trustedKeys);
    if (!v || !v->proved || (v->fallback && !e->second.fallbackAxioms))
      return std::nullopt;
    return v;
  };
  // The goals' keys, by which the proof cache answers a goal before it is
  // encoded (#1086). --emit=goals wants every query, and --dump-smt and
  // --presburger-check read it, so they encode as before. A session's cache
  // in memory, used instead of the directory, is keyed by queries alone.
  std::optional<GoalKeys> keys;
  if (!options.cacheDir.empty() && !options.proofMemory &&
      options.goalsDir.empty() && !options.dumpSmt &&
      !options.presburgerCheck && !programId().empty())
    keys.emplace(
        module, manifestOptions(options, solvingOptions), scan.floatReals,
        [&](mlir::func::FuncOp f) { return scan.runsOnDevice(f); },
        [&](size_t n, llvm::function_ref<void(size_t)> work) {
          onThreads(module, options, n, work);
        });
  // What the manifest records of each encoded goal: what the report reads
  // from its queries. Its goal file is named once it is written.
  std::map<size_t, solve::Manifest::Entry> manifestEntries;
  auto encodePending = [&]() {
    if (pending.empty())
      return;
    encodeJobs(module, scan, pending, jobs, options, coreTerms);
    for (const PendingJob &p : pending) {
      Job &job = jobs[p.job];
      Outcome &out = outcomes[job.outcome];
      if (job.query.unrelated && job.encoded)
        wholeGoals.push_back({job.outcome, p.fn, p.goal, p.width, p.guards});
      if (options.dumpSmt && !job.query.smtlib.empty())
        llvm::errs() << "; " << out.where << ": " << out.claim << "\n"
                     << withStrategy(job.query.smtlib, job.strategy) << "\n";
      out.axioms = job.query.axioms;
      out.shape = job.query.shape;
      // Everything the query was given that a proof may have used,
      // whatever its unsat core says: an earlier goal of the function,
      // assumed untracked, can stand in for any of them (ADR 0098).
      out.premises = job.query.assumes;
      for (const std::string &c : job.query.contracts)
        out.premises.push_back(cat("contract ", c));
      if (writeManifest) {
        solve::Manifest::Entry &e = manifestEntries[job.outcome];
        e.axioms = out.axioms;
        e.premises = out.premises;
        if (job.fallback)
          e.fallbackAxioms = job.fallback->axioms;
      }
      if (options.dumpSmt && job.witness)
        llvm::errs() << "; " << out.where << ": " << out.claim
                     << " (in the model '" << job.witnessModel << "')\n"
                     << withStrategy(job.witness->smtlib, job.strategy) << "\n";
      if (options.dumpSmt && job.fallback && !job.fallback->smtlib.empty())
        llvm::errs() << "; " << out.where << ": " << out.claim
                     << " (fallback, every axiom)\n"
                     << withStrategy(job.fallback->smtlib, job.strategy)
                     << "\n";
      if (options.checkVacuity || options.narrowTrust) {
        std::shared_ptr<const Query> kept;
        if (p.trackPremises) {
          // Only what a tracked solve reads.
          auto t = std::make_shared<Query>();
          t->smtlib = job.query.smtlib;
          t->reached = job.query.reached;
          t->genericProof = job.query.genericProof;
          t->axiomAsserts = job.query.axiomAsserts;
          t->premiseAsserts = job.query.premiseAsserts;
          t->asserts = job.query.asserts;
          t->plain = job.query.plain;
          t->untrackedContracts = job.query.untrackedContracts;
          kept = std::move(t);
        }
        proofs.push_back({job.outcome, p.fn, p.goal, p.width, std::move(kept)});
      }
      releaseText(job);
    }
    pending.clear();
  };
  // Theories whose axioms contradict each other, reported as such: that
  // one of the axioms cannot apply then says nothing more.
  std::set<std::string> contradictory;
  // A trusted theory, one with axioms and no model, is checked for
  // consistency once (ADR 0036): are its axioms satisfiable?
  if (options.only.empty()) {
    std::map<std::string, mlir::func::FuncOp> trusted;
    for (auto fn : module.getOps<mlir::func::FuncOp>())
      if (fn->hasAttr(PiaDialect::getAxiomAttrName()) &&
          !fn->hasAttr("pia.modelled") && !theoryOf(fn).empty() &&
          // A requirement's contract in a generic's proof is proved at
          // every type that meets the concept, not trusted (ADR 0043).
          !fn->hasAttr("pia.generic_proof"))
        trusted.emplace(theoryOf(fn), fn);
    for (auto &[theory, first] : trusted) {
      TheoryCheck c;
      c.theory = theory;
      c.where = formatLoc(first.getLoc());
      Query q = buildTheoryQuery(module, scan, first, theory);
      std::string script = scriptOf(q.smtlib);
      // A session asks once (#334): this can spend its whole budget, seconds,
      // and still not know. An entry's `core` is the status and its reason.
      std::string key;
      if (options.proofMemory) {
        key = goalHash(
            cat("theory is consistent\n", strategyOf(first), "\n", script),
            options.rlimit, std::string(pia::solver::signature()));
        if (auto e = options.proofMemory->find(key)) {
          c.status = e->core[0];
          c.reason = e->core[1];
          st.theories.push_back(std::move(c));
          continue;
        }
      }
      z3::context ctx;
      z3::params p(ctx);
      p.set("timeout", options.timeoutMs);
      // Z3's model search over quantified axioms does not always stop at
      // the timeout: an axiom over a u8, `scaled k = 2 * k`, ran for good
      // (#1027). A budget of its own stops it, as a probe's does, and the
      // check is reported unchecked: piac's own rlimit is a goal's, far
      // more than a witness of consistent axioms takes.
      unsigned budget = kTheoryCheckRlimit;
      if (options.rlimit)
        budget = std::min(budget, options.rlimit);
      p.set("rlimit", budget);
      std::optional<z3::solver> made;
      try {
        made.emplace(solverFor(ctx, strategyOf(first)));
      } catch (const std::exception &) {
        made.emplace(ctx);
      }
      z3::solver &solver = *made;
      solver.set(p);
      try {
        solver.from_string(script.c_str());
        SolverCost before = solverCost(solver);
        z3::check_result r = solver.check();
        SolverCost spent = solverCost(solver) - before;
        st.cost += spent.rlimit;
        st.clauses += spent.clauses;
        if (r == z3::sat) {
          c.status = "consistent";
        } else if (r == z3::unknown) {
          c.status = "unchecked";
          c.reason = solver.reason_unknown();
        } else {
          c.status = "inconsistent";
          if (auto t = tracked(ctx, solver, q, p); t && t->check() == z3::unsat)
            c.core = coreAxioms(*t);
          else
            c.core.assign(q.axioms.begin(), q.axioms.end());
        }
      } catch (const z3::exception &e) {
        c.status = "unchecked";
        c.reason = e.msg();
      }
      if (options.proofMemory && c.status != "inconsistent") {
        ProofMemory::Entry e;
        e.core = {c.status, c.reason};
        options.proofMemory->store(key, std::move(e));
      }
      if (c.status == "inconsistent") {
        contradictory.insert(theory);
        Outcome out;
        out.kind = ObligationKind::assert_;
        out.where = c.where;
        out.function = first.getSymName().str();
        out.claim =
            cat("the axioms of the theory '", theory, "' are consistent");
        out.status = Status::Failed;
        out.method = "they contradict each other:";
        for (size_t i = 0; i < c.core.size(); ++i)
          out.method += (i ? ", " : " ") + c.core[i];
        ++st.goals;
        opOf.push_back(first.getOperation());
        outcomes.push_back(std::move(out));
      }
      st.theories.push_back(std::move(c));
    }
  }
  // Each theory declared here is searched for a one-point model (ADR 0102,
  // section 3). A theory over types is asked once, whatever its instances.
  // --verify-only selects one by its name or its place.
  {
    auto placeOf = [](mlir::func::FuncOp fn) {
      auto at = fn->getAttrOfType<mlir::LocationAttr>("pia.theory_at");
      return formatLoc(at ? mlir::Location(at) : fn.getLoc());
    };
    std::map<std::string, mlir::func::FuncOp> asked;
    for (auto fn : module.getOps<mlir::func::FuncOp>())
      if (fn->hasAttr("pia.one_point") && !contradictory.count(theoryOf(fn))) {
        std::string theory = theoryOf(fn);
        asked.emplace(theory.substr(0, theory.find('<')), fn);
      }
    for (auto &[theory, first] : asked) {
      const std::string where = placeOf(first);
      if (!options.only.empty() &&
          std::none_of(options.only.begin(), options.only.end(),
                       [&, &theory = theory](const std::string &spec) {
                         return selects(spec, where, theory);
                       }))
        continue;
      ++st.theoriesAsked;
      OnePoint point =
          findOnePoint(module, scan, first, theoryOf(first), options, st);
      if (point.result == z3::unsat)
        continue;
      bool allowed =
          first->getAttrOfType<mlir::StringAttr>("pia.one_point") == "allow";
      if (point.result == z3::unknown || allowed) {
        st.onePoints.push_back({theory, where, point.result == z3::sat,
                                point.shown, point.reason});
        continue;
      }
      Outcome out;
      out.kind = ObligationKind::assert_;
      out.where = where;
      out.function = theory;
      out.claim =
          cat("the theory '", theory, "' tells the values of its sorts apart");
      out.status = Status::Failed;
      out.method = cat("trivial_model: its axioms hold when each sort has one "
                       "value",
                       point.shown.empty() ? "" : ", with ", point.shown);
      out.hint = "add the axioms that say how values differ, or accept a "
                 "theory this weak with '@allow(trivial_model)' after its name";
      ++st.goals;
      opOf.push_back(first.getOperation());
      outcomes.push_back(std::move(out));
    }
  }
  // A generic made at another generic proof's stand-ins is its own proof
  // over sorts with the sorts renamed, when it has one: proved by it, like
  // a higher-order function's specialisation (#714). The proof that made
  // it then holds only if that one does (settleGenerics). Without one, it
  // is proved here as part of the proof that made it. So is the copy a
  // recursive generic's own proof calls itself through: the termination
  // goals at its calls of itself are only in that copy. Another copy of a
  // recursive generic, made at other stand-ins (an importer's, at a
  // value type of its own), is that one with the sorts renamed, so it is
  // proved by it like any other (#1670). One in a cycle of two or more is
  // proved here, since the cycle may pass through copies at other
  // stand-ins.
  auto calls = [](mlir::func::FuncOp in, llvm::StringRef callee) {
    return in
        .walk([&](mlir::func::CallOp c) {
          return c.getCallee() == callee ? mlir::WalkResult::interrupt()
                                         : mlir::WalkResult::advance();
        })
        .wasInterrupted();
  };
  const GenericFacts facts(module);
  MetBy metBy;
  for (auto fn : module.getOps<mlir::func::FuncOp>())
    if (auto g = fn->getAttrOfType<mlir::StringAttr>("pia.stand_in_of"))
      if (!fn->hasAttr("pia.recursive_group"))
        if (auto d =
                facts.functions.lookup(("definition of " + g.getValue()).str());
            d && !d.isExternal() &&
            d->getAttrOfType<mlir::StringAttr>("pia.generic_proof") == g &&
            !(calls(fn, fn.getSymName()) && calls(d, fn.getSymName())) &&
            // Its calls may find other functions at these stand-ins, as at an
            // instance's types (#1750).
            dischargedByGeneric(module, fn, g.getValue().str(), facts, metBy))
          fn->setAttr("pia.proved_by", g);
  // ADR 0043: generics' proofs over sorts are solved first, and an instance
  // of a generic whose proof all held is discharged by it (step 2).
  std::vector<mlir::func::FuncOp> fnOrder;
  for (auto fn : module.getOps<mlir::func::FuncOp>())
    if (fn->hasAttr("pia.generic_proof")) fnOrder.push_back(fn);
  size_t firstPass = fnOrder.size();
  for (auto fn : module.getOps<mlir::func::FuncOp>())
    if (!fn->hasAttr("pia.generic_proof")) fnOrder.push_back(fn);
  std::set<std::string> provedOnce;
  unsigned threads = 0;
  // A spec function where a goal under a guard failed: that goal, and every
  // later one, which assumed it without the guard, is asked again with the
  // guards (#973). The earlier goals stand, since they assumed only goals
  // proved without the guards, which hold with them too. A generic's proof
  // is asked again before settleGenerics reads its outcomes, so that a goal
  // the guards prove does not stop the proof (#1165), and before it drops
  // outcomes, which would move the ones specGoals names.
  // The goals asked without what they do not reach that were not proved,
  // asked again with everything (#2112). What the first try took is added
  // to the second's, as askGuarded does.
  auto askWhole = [&]() {
    std::vector<Job> again;
    struct Spent {
      double ms;
      unsigned long long cost, clauses;
    };
    std::vector<Spent> spent;
    for (const WholeGoal &wg : wholeGoals) {
      Outcome &out = outcomes[wg.outcome];
      if (out.status == Status::Proved)
        continue;
      std::vector<Goal> unused;
      Job job{wg.outcome,
              buildQuery(module, scan, wg.fn, wg.width,
                         static_cast<int>(wg.goal), unused, /*allAxioms=*/false,
                         /*vacuity=*/false, options.presburger && !wg.guards,
                         nullptr, /*trackPremises=*/false, wg.guards,
                         /*paramDefs=*/false, /*showBodies=*/true, coreTerms,
                         wg.outcome),
              wg.width, ""};
      job.script = scriptOf(job.query.smtlib);
      job.encoded = !job.query.smtlib.empty() && job.query.reached;
      job.autoSlice = wg.fn->hasAttr(PiaDialect::getRecordBuffersAttrName());
      job.strategy = strategyOf(wg.fn);
      if (job.query.theories) {
        std::vector<Goal> unused2;
        Query all = buildQuery(
            module, scan, wg.fn, wg.width, static_cast<int>(wg.goal), unused2,
            /*allAxioms=*/true, /*vacuity=*/false,
            /*presburgerStage=*/false, nullptr,
            /*trackPremises=*/false, wg.guards,
            /*paramDefs=*/false, /*showBodies=*/true, coreTerms, wg.outcome);
        if (all.axioms.size() > job.query.axioms.size()) {
          job.fallbackScript = scriptOf(all.smtlib);
          job.fallback = std::move(all);
        }
      }
      spent.push_back({out.ms, out.cost, out.clauses});
      Outcome fresh;
      fresh.kind = out.kind;
      fresh.where = out.where;
      fresh.function = out.function;
      fresh.claim = out.claim;
      fresh.generic = out.generic;
      fresh.axioms = job.query.axioms;
      fresh.premises = job.query.assumes;
      for (const std::string &c : job.query.contracts)
        fresh.premises.push_back(cat("contract ", c));
      out = std::move(fresh);
      again.push_back(std::move(job));
    }
    wholeGoals.clear();
    if (again.empty())
      return;
    solveAll(again, outcomes, options, st);
    for (size_t k = 0; k < again.size(); ++k) {
      Outcome &out = outcomes[again[k].outcome];
      out.ms += spent[k].ms;
      if (options.reportCost) {
        out.cost += spent[k].cost;
        out.clauses += spent[k].clauses;
      }
    }
  };
  auto askGuarded = [&]() {
    std::map<Operation *, size_t> firstFailed;
    for (const SpecGoal &sg : specGoals)
      if (sg.guarded && outcomes[sg.outcome].status == Status::Failed) {
        auto [it, fresh] = firstFailed.try_emplace(sg.fn, sg.goal);
        if (!fresh)
          it->second = std::min(it->second, sg.goal);
      }
    for (const SpecGoal &ig : intervalGoals)
      if (auto first = firstFailed.find(ig.fn);
          first != firstFailed.end() && ig.goal > first->second) {
        std::vector<Goal> unused;
        buildQuery(module, scan, ig.fn, ig.width, static_cast<int>(ig.goal),
                   unused, /*allAxioms=*/false, /*vacuity=*/false,
                   /*presburgerStage=*/false, nullptr,
                   /*trackPremises=*/false, /*guards=*/true,
                   /*paramDefs=*/false, /*showBodies=*/false, coreTerms,
                   ig.outcome);
      }
    intervalGoals.clear();
    std::vector<Job> again;
    // What each goal's unguarded attempt took, added to the guarded one's
    // so that --goal-times and --solver-cost show the whole goal (#1198).
    struct Spent {
      double ms;
      unsigned long long cost, clauses;
    };
    std::vector<Spent> spent;
    for (const SpecGoal &sg : specGoals) {
      auto first = firstFailed.find(sg.fn);
      if (first == firstFailed.end() || sg.goal < first->second)
        continue;
      std::vector<Goal> unused;
      Job job{sg.outcome,
              buildQuery(module, scan, sg.fn, sg.width,
                         static_cast<int>(sg.goal), unused, /*allAxioms=*/false,
                         /*vacuity=*/false,
                         /*presburgerStage=*/false, nullptr,
                         /*trackPremises=*/false, /*guards=*/true,
                         /*paramDefs=*/false, /*showBodies=*/true, coreTerms,
                         sg.outcome),
              sg.width, ""};
      job.script = scriptOf(job.query.smtlib);
      job.encoded = !job.query.smtlib.empty() && job.query.reached;
      job.autoSlice = sg.fn->hasAttr(PiaDialect::getRecordBuffersAttrName());
      job.strategy = strategyOf(sg.fn);
      std::vector<Goal> unused2;
      Query all = buildQuery(
          module, scan, sg.fn, sg.width, static_cast<int>(sg.goal), unused2,
          /*allAxioms=*/true, /*vacuity=*/false,
          /*presburgerStage=*/false, nullptr,
          /*trackPremises=*/false, /*guards=*/true,
          /*paramDefs=*/false, /*showBodies=*/true, coreTerms, sg.outcome);
      if (all.axioms.size() > job.query.axioms.size()) {
        job.fallbackScript = scriptOf(all.smtlib);
        job.fallback = std::move(all);
      }
      Outcome &out = outcomes[sg.outcome];
      spent.push_back({out.ms, out.cost, out.clauses});
      Outcome fresh;
      fresh.kind = out.kind;
      fresh.where = out.where;
      fresh.function = out.function;
      fresh.claim = out.claim;
      fresh.generic = out.generic;
      fresh.axioms = job.query.axioms;
      fresh.premises = job.query.assumes;
      for (const std::string &c : job.query.contracts)
        fresh.premises.push_back(cat("contract ", c));
      out = std::move(fresh);
      again.push_back(std::move(job));
    }
    if (!again.empty())
      solveAll(again, outcomes, options, st);
    for (size_t k = 0; k < again.size(); ++k) {
      Outcome &out = outcomes[again[k].outcome];
      out.ms += spent[k].ms;
      if (options.reportCost) {
        out.cost += spent[k].cost;
        out.clauses += spent[k].clauses;
      }
    }
    specGoals.clear();
  };
  auto settleGenerics = [&]() {
    encodePending();
    if (!jobs.empty()) {
      threads = std::max(threads, solveAll(jobs, outcomes, options, st));
      jobs.clear();
    }
    askWhole();
    askGuarded();
    std::map<std::string, bool> held;
    for (size_t k = 0; k < firstPass; ++k)
      if (auto g = fnOrder[k]->getAttrOfType<mlir::StringAttr>("pia.generic_proof"))
        if (!fnOrder[k].isExternal() &&
            !fnOrder[k]->hasAttr(PiaDialect::getAxiomAttrName()))
          held.try_emplace(g.getValue().str(), true);
    for (const Outcome &o : outcomes) {
      if (!o.generic)
        continue;
      auto f = module.lookupSymbol<mlir::func::FuncOp>(o.function);
      if (!f)
        continue;
      // With --emit=goals nothing is solved here: a goal written to a goal
      // file counts as held, so the goal files are those an object build
      // solves, not every instance's too. If the proof fails after all,
      // piac --proofs encodes and solves the instances itself.
      bool encoded = !options.goalsDir.empty() && o.status == Status::Skipped &&
                     !o.goalFile.empty();
      if (auto g = f->getAttrOfType<mlir::StringAttr>("pia.generic_proof"))
        if (o.status != Status::Proved && !encoded)
          held[g.getValue().str()] = false;
    }
    // A proof that --verify-only left goals of is not held, but it did not
    // fail either: a proof that relies on it is checked against its
    // contract, as a call of an unselected function is (#1216).
    std::set<std::string> unchecked;
    std::vector<Operation *> leftOut(partial.begin(), partial.end());
    leftOut.insert(leftOut.end(), unbuilt.begin(), unbuilt.end());
    for (Operation *op : leftOut)
      if (auto f = mlir::isa<mlir::func::FuncOp>(op)
                       ? mlir::cast<mlir::func::FuncOp>(op)
                       : op->getParentOfType<mlir::func::FuncOp>())
        if (auto g = f->getAttrOfType<mlir::StringAttr>("pia.generic_proof")) {
          auto [it, fresh] = held.try_emplace(g.getValue().str(), false);
          if (fresh || it->second)
            unchecked.insert(g.getValue().str());
          it->second = false;
        }
    // The proofs this module's interfaces export, which importers take as
    // proved without seeing whether they held (#1338).
    std::set<std::string> exported;
    for (size_t k = 0; k < firstPass; ++k)
      if (auto g =
              fnOrder[k]->getAttrOfType<mlir::StringAttr>("pia.generic_proof"))
        if (fnOrder[k]->hasAttr("pia.exported_proof"))
          exported.insert(g.getValue().str());
    // A specialisation at a proof's stand-ins of a function proved once,
    // `pia.proved_by`, is not proved again: the proof holds only if that
    // one does, to a fixpoint along the chain of calls.
    for (bool changed = true; changed;) {
      changed = false;
      for (size_t k = 0; k < firstPass; ++k) {
        auto by = fnOrder[k]->getAttrOfType<mlir::StringAttr>("pia.proved_by");
        auto g = fnOrder[k]->getAttrOfType<mlir::StringAttr>("pia.generic_proof");
        if (!by || !g)
          continue;
        auto dep = held.find(by.getValue().str());
        auto own = held.find(g.getValue().str());
        if (own == held.end() || !own->second)
          continue;
        if (dep != held.end() && (dep->second || unchecked.count(dep->first)))
          continue;
        own->second = false;
        changed = true;
        llvm::StringRef name = g.getValue(), on = by.getValue();
        name.consume_back("#proof");
        on.consume_back("#proof");
        std::string why = cat("its proof relies on the one of '", on.str(),
                              "', which did not hold");
        if (!exported.count(g.getValue().str())) {
          st.notParametric.push_back(
              {formatLoc(fnOrder[k].getLoc()), name.str(), why});
          continue;
        }
        // An exported generic is not proved at importers' instances: its
        // proof failing is a failure here (#1338).
        Outcome out;
        out.kind = contract::ObligationKind::ensures;
        out.where = formatLoc(fnOrder[k].getLoc());
        out.function = fnOrder[k].getSymName().str();
        out.claim = cat("the exported '", name.str(),
                        "' is proved for every "
                        "argument: ",
                        why);
        out.generic = true;
        out.status = Status::Failed;
        out.method = "generic";
        ++st.goals;
        opOf.push_back(fnOrder[k].getOperation());
        outcomes.push_back(std::move(out));
      }
    }
    for (auto &[g, ok] : held)
      if (ok)
        provedOnce.insert(g);
    // A higher-order function's proved-once copy, `f#proof` (ADR 0044,
    // step 6), is only a way to share its specialisations' proofs: when it
    // does not hold, its goals are dropped, and each specialisation is
    // proved on its own. Each goal that stopped it is a note, so that a
    // module that only defines the function, with no specialisation of its
    // own, does not pass without saying so.
    std::vector<Outcome> keptOutcomes;
    std::vector<Operation *> keptOps;
    // Where each kept outcome moves, for the proofs that name it.
    std::vector<size_t> movedTo(outcomes.size(), SIZE_MAX);
    for (size_t i = 0; i < outcomes.size(); ++i) {
      bool drop = false, sized = false;
      if (auto f = module.lookupSymbol<mlir::func::FuncOp>(outcomes[i].function))
        if (auto g = f->getAttrOfType<mlir::StringAttr>("pia.generic_proof")) {
          // An exported proof's goals stay, failures and all: importers
          // take it as proved and do not prove their instances (#1338).
          // So does one over a type parameter's unknown size (#1513); a
          // private one that fails is proved at each instance instead.
          sized = f->hasAttr("pia.sized");
          drop = (g.getValue().ends_with("#proof") || sized) &&
                 !provedOnce.count(g.getValue().str()) &&
                 !exported.count(g.getValue().str());
        }
      llvm::StringRef name = outcomes[i].function;
      name.consume_front("definition of ");
      name.consume_back("#proof");
      // A copy at another function's stand-in, `f[...]`, is f's to note.
      if (drop && outcomes[i].status != Status::Proved && !name.contains('[')) {
        st.notParametric.push_back(
            {outcomes[i].where, name.str(),
             cat(std::string(sized ? "its proof over any size of a type "
                                     "parameter did not hold here: "
                                   : "its proof over any function argument did "
                                     "not hold here: "),
                 outcomes[i].claim, " is ",
                 (outcomes[i].status == Status::Failed ? "false or unknown"
                                                       : "unchecked"))});
      }
      if (drop)
        continue;
      if (outcomes[i].status != Status::Proved && outcomes[i].hint.empty() &&
          !name.contains('['))
        if (auto f =
                module.lookupSymbol<mlir::func::FuncOp>(outcomes[i].function))
          if (auto g =
                  f->getAttrOfType<mlir::StringAttr>("pia.generic_proof")) {
            if (f->hasAttr("pia.sized") && exported.count(g.getValue().str()))
              outcomes[i].hint = cat(
                  "'", name.str(),
                  "' is exported, so it must hold at every size of its type "
                  "parameters: importers do not prove their instances; guard "
                  "on 'size_of', or keep the function out of the interface");
            else if (g.getValue().ends_with("#proof") &&
                     exported.count(g.getValue().str()))
              outcomes[i].hint =
                  cat("'", name.str(),
                      "' is exported, so its contract must hold "
                      "for any function argument: importers do not prove their "
                      "instances; strengthen the parameter's contract, or keep "
                      "the function out of the interface");
          }
      movedTo[i] = keptOutcomes.size();
      keptOutcomes.push_back(std::move(outcomes[i]));
      keptOps.push_back(opOf[i]);
    }
    outcomes = std::move(keptOutcomes);
    opOf = std::move(keptOps);
    std::vector<Proof> keptProofs;
    for (Proof pr : proofs)
      if (pr.outcome < movedTo.size() && movedTo[pr.outcome] != SIZE_MAX) {
        pr.outcome = movedTo[pr.outcome];
        keptProofs.push_back(pr);
      }
    proofs = std::move(keptProofs);
    std::map<std::pair<size_t, bool>, core::Asked> keptTerms;
    for (auto &[of, asked] : coreTermsOf.goals)
      if (of.first < movedTo.size() && movedTo[of.first] != SIZE_MAX)
        keptTerms[{movedTo[of.first], of.second}] = asked;
    coreTermsOf.goals = std::move(keptTerms);
  };
  // Each function's goals. Listing them walks the function as encoding one
  // does, and with every proof cached it is most of what is left to do, so
  // the next functions' are listed together, on --jobs threads.
  struct Listing {
    unsigned width = 0;
    std::vector<Goal> goals;
  };
  llvm::DenseMap<Operation *, Listing> listings;
  auto known = [&](mlir::func::FuncOp fn) {
    return options.known && options.known->count(fn.getSymName().str());
  };
  auto dischargedInstance = [&](mlir::func::FuncOp fn) {
    auto inst = fn->getAttrOfType<mlir::StringAttr>("pia.instance_of");
    return inst && provedOnce.count(inst.getValue().str()) &&
           dischargedByGeneric(module, fn, inst.getValue().str(), facts, metBy);
  };
  auto listFrom = [&](size_t idx) {
    constexpr size_t kListChunk = 64;
    // Which instances need no listing is known only once settleGenerics has
    // run, so one pass does not list the next one's functions.
    size_t end = idx < firstPass ? firstPass : fnOrder.size();
    std::vector<mlir::func::FuncOp> batch;
    for (size_t k = idx; k < end && batch.size() < kListChunk; ++k) {
      mlir::func::FuncOp fn = fnOrder[k];
      if (provedElsewhere(fn) || fn->hasAttr("pia.lean") ||
          fn->hasAttr(PiaDialect::getAxiomAttrName()) ||
          dischargedInstance(fn) || known(fn) ||
          (!options.only.empty() && !selectsAny(options.only, fn)))
        continue;
      batch.push_back(fn);
    }
    std::vector<Listing> made(batch.size());
    onThreads(module, options, batch.size(), [&](size_t k) {
      made[k].width = encodingWidth(module, batch[k], &symbols);
      buildQuery(module, scan, batch[k], made[k].width, -1, made[k].goals);
    });
    for (size_t k = 0; k < batch.size(); ++k)
      listings[batch[k].getOperation()] = std::move(made[k]);
  };
  for (size_t idx = 0; idx < fnOrder.size(); ++idx) {
    if (options.budget && options.budget->stopped())
      break;
    if (idx == firstPass) settleGenerics();
    mlir::func::FuncOp fn = fnOrder[idx];
    if (provedElsewhere(fn) || known(fn))
      continue;
    // A lemma proved in Lean is proved by its receipt, which `piac`
    // checked against the statement it has now (ADR 0061).
    if (auto theorem = fn->getAttrOfType<mlir::StringAttr>("pia.lean")) {
      std::string lemma =
          fn->getAttrOfType<mlir::StringAttr>("pia.lean_lemma").str();
      Outcome out;
      out.kind = contract::ObligationKind::ensures;
      out.where = formatLoc(fn.getLoc());
      out.function = fn.getSymName().str();
      out.claim =
          cat("the Lean theorem '", theorem.str(), "' proves '", lemma, "'");
      auto proof = options.leanProofs.find(lemma);
      if (proof != options.leanProofs.end() && proof->second.proved) {
        out.status = Status::Proved;
        out.method = "lean";
      } else {
        out.status = Status::Failed;
        out.method = proof == options.leanProofs.end() ? "no receipt"
                                                       : proof->second.why;
        out.hint = proof == options.leanProofs.end()
                       ? "build its pia_lean_proof target and pass the "
                         "receipt with --lean-receipt=<file>"
                       : proof->second.hint;
      }
      if (!options.only.empty() &&
          std::none_of(options.only.begin(), options.only.end(),
                       [&](const std::string &spec) {
                         return selects(spec, out.where, out.function);
                       })) {
        ++st.unselected;
        continue;
      }
      ++st.goals;
      opOf.push_back(fn.getOperation());
      outcomes.push_back(std::move(out));
      continue;
    }
    // Made only so that its theory's axioms are (irgen/Theories.h).
    if (fn->hasAttr("pia.searched"))
      continue;
    // An axiom is not proved: without a model it is trusted (ADR 0036).
    if (fn->hasAttr(PiaDialect::getAxiomAttrName())) {
      std::vector<std::string> texts;
      for (const Trigger &t : axiomTriggers(module, fn).triggers)
        texts.push_back(t.text);
      st.triggers.emplace_back(fn.getSymName().str(), std::move(texts));
      continue;
    }
    // An instance of a generic proved over sorts is proved by that proof.
    if (auto inst = fn->getAttrOfType<mlir::StringAttr>("pia.instance_of"))
      if (dischargedInstance(fn)) {
        Outcome out;
        out.kind = contract::ObligationKind::ensures;
        out.where = formatLoc(fn.getLoc());
        out.function = fn.getSymName().str();
        out.claim =
            cat("'", shownInstance(fn.getSymName()), "' is an instance of ",
                "the generic proof of '", inst.getValue().str(), "'");
        out.generic = true;
        out.status = Status::Proved;
        out.method = "generic";
        if (!options.only.empty() &&
            std::none_of(options.only.begin(), options.only.end(),
                         [&](const std::string &spec) {
                           return selects(spec, out.where, out.function);
                         })) {
          ++st.unselected;
          continue;
        }
        ++st.goals;
        ++st.instances;
        opOf.push_back(fn.getOperation());
        outcomes.push_back(std::move(out));
        continue;
      }
    // A goal's place is its op's, in this function, so a function none of
    // whose ops --verify-only selects has no goal it would keep: building
    // its queries only to drop them cost most of a partial run (#1423).
    if (!options.only.empty() && !selectsAny(options.only, fn)) {
      unbuilt.insert(fn.getOperation());
      ++st.unselected;
      continue;
    }
    if (!listings.count(fn.getOperation()))
      listFrom(idx);
    const Listing listed = std::move(listings[fn.getOperation()]);
    listings.erase(fn.getOperation());
    const unsigned width = listed.width;
    const std::vector<Goal> &goals = listed.goals;
    // Found when the function's first SMT goal asks for it.
    std::string digest;
    auto keyOf = [&](size_t goal, const Outcome &out) -> std::string {
      if (!keys)
        return "";
      if (digest.empty())
        digest = keys->function(fn, witnessOf.count(fn.getSymName().str())
                                        ? witnessOf[fn.getSymName().str()]
                                        : mlir::func::FuncOp());
      return goalKey(digest, goal, width,
                     contract::stringifyObligationKind(out.kind), out.claim);
    };
    bool encodeGuarded =
        !options.goalsDir.empty() && fn->hasAttr(PiaDialect::getSpecAttrName());
    if (options.narrowTrust) {
      std::vector<Operation *> &ops = goalOps[fn.getOperation()];
      for (const Goal &g : goals)
        ops.push_back(g.op);
    }
    for (size_t i = 0; i < goals.size(); ++i) {
      const Goal &g = goals[i];
      // A probe is solved after the proofs, on its own budget, and only
      // marks its arm: it is not an outcome (#685).
      if (g.probeArm >= 0) {
        Probe probe{fn, i, width, g.op, g.probeArm};
        if (g.probeArm < kHazard)
          probes.push_back(probe);
        else if (options.only.empty() ||
                 std::any_of(options.only.begin(), options.only.end(),
                             [&](const std::string &spec) {
                               return selects(spec, formatLoc(g.op->getLoc()),
                                              fn.getSymName().str());
                             }))
          hazards.push_back(probe);
        continue;
      }
      Outcome out;
      out.kind = g.kind;
      out.where = formatLoc(g.op->getLoc());
      auto promiser = fn->getAttrOfType<mlir::StringAttr>("pia.promise_of");
      out.function = (promiser ? promiser : fn.getSymNameAttr()).str();
      out.claim = g.claim;
      out.generic = fn->hasAttr("pia.generic_proof");
      if (!options.only.empty() &&
          std::none_of(options.only.begin(), options.only.end(),
                       [&](const std::string &spec) {
                         return selects(spec, out.where, out.function);
                       })) {
        ++st.unselected;
        partial.insert(g.op);
        continue;
      }
      // The question whether an axiom can apply is one goal. What its
      // `requires` raises is proved with the axiom.
      if (auto axiom = fn->getAttrOfType<mlir::StringAttr>("pia.applies")) {
        std::string theory = axiom.getValue().rsplit('.').first.str();
        if (g.kind != ObligationKind::ensures || contradictory.count(theory) ||
            !checkApplies(module, scan, fn, width, i, options, st, out))
          continue;
        ++st.goals;
        opOf.push_back(g.op);
        outcomes.push_back(std::move(out));
        continue;
      }
      // An axiom, or a function's contract without its body, is asked only
      // for its steps' guards (ADR 0144, section 1).
      if ((fn->hasAttr("pia.guards") || fn->hasAttr("pia.promise_of")) &&
          !asksGuard(symbols, g.op))
        continue;
      // One in a postcondition is asked there, of less. pia-check looks for it
      // at the call.
      if (g.op->hasAttr("pia.guard_twin") && !coreTerms &&
          g.kind == ObligationKind::requires_)
        continue;
      if (fn->hasAttr("pia.refutable") && g.kind == ObligationKind::ensures) {
        ++st.goals;
        mlir::func::FuncOp wf;
        int wgoal = -1;
        unsigned wwidth = 0;
        if (auto w = witnessOf.find(fn.getSymName().str());
            w != witnessOf.end()) {
          wf = w->second;
          wwidth = encodingWidth(module, wf, &symbols);
          std::vector<Goal> wgoals;
          buildQuery(module, scan, wf, wwidth, -1, wgoals);
          for (size_t k = 0; k < wgoals.size(); ++k)
            if (wgoals[k].kind == g.kind && !wgoals[k].skipped)
              wgoal = static_cast<int>(k);
        }
        checkRefutable(module, scan, fn, wf, wgoal, width, wwidth, i, options,
                       st, out);
        opOf.push_back(g.op);
        outcomes.push_back(std::move(out));
        continue;
      }
      ++st.goals;
      std::string key;
      std::optional<GoalProof> known;
      if (fn->hasAttr("pia.carrier") && g.kind == ObligationKind::ensures &&
          !g.skipped) {
        checkCarrier(module, scan, fn, width, i, options, st, out);
      } else if (g.skipped) {
        ++st.skipped;
        out.status = Status::Skipped;
        out.method = g.reason;
      } else if (g.byIntervals) {
        ++st.intervals;
        out.status = Status::Proved;
        out.method = "intervals";
        // The core file says what the goal asks, as it does of the others,
        // so that a fact which repeats it can be checked.
        if (coreTerms) {
          std::vector<Goal> unused;
          buildQuery(module, scan, fn, width, static_cast<int>(i), unused,
                     /*allAxioms=*/false, /*vacuity=*/false,
                     /*presburgerStage=*/false, nullptr,
                     /*trackPremises=*/false, /*guards=*/false,
                     /*paramDefs=*/false, /*showBodies=*/false, coreTerms,
                     outcomes.size());
          if (fn->hasAttr(PiaDialect::getSpecAttrName()))
            intervalGoals.push_back({outcomes.size(), fn, i, width, g.guarded});
        }
      } else if (std::optional<solve::Verdict> v =
                     signedProof(fn, i, width, out)) {
        // Proved by a builder-signed verdict for the goal file the signed
        // manifest names: neither encoded nor solved (ADR 0115).
        ++st.signedVerdicts;
        out.status = Status::Proved;
        out.method = v->method;
        out.cost = v->cost;
        out.clauses = v->clauses;
        out.axiomsUsed = std::move(v->axiomsUsed);
        const solve::Manifest::Entry &e =
            given->goals.at(manifestKey(fn, i, width, out));
        out.axioms = e.axioms;
        out.premises = e.premises;
        if (v->fallback) {
          out.fallback = true;
          out.axioms = *e.fallbackAxioms;
        }
        if (fn->hasAttr(PiaDialect::getSpecAttrName()))
          specGoals.push_back({outcomes.size(), fn, i, width, g.guarded});
        // The vacuity check and trust narrowing build the queries they
        // ask themselves, for the few goals that rest on a trusted item.
        if (options.checkVacuity || options.narrowTrust)
          proofs.push_back({outcomes.size(), fn, i, width, nullptr});
      } else if (key = keyOf(i, out),
                 known = key.empty() ? std::nullopt
                                     : readGoalProof(options.cacheDir, key);
                 known && !options.checkGoalKeys) {
        // Proved before from everything its encoding reads: neither encoded
        // nor solved (#1086). It is reported as a goal whose query the proof
        // cache answers.
        ++st.cached;
        ++st.keyed;
        out.cached = true;
        st.cachedCost += known->totalCost;
        st.cachedClauses += known->totalClauses;
        out.status = Status::Proved;
        out.method = known->method;
        if (options.reportCost) {
          out.cost = known->cost;
          out.clauses = known->clauses;
        }
        out.fallback = known->fallback;
        out.axioms = std::move(known->axioms);
        out.premises = std::move(known->premises);
        out.axiomsUsed = std::move(known->axiomsUsed);
        if (fn->hasAttr(PiaDialect::getSpecAttrName()))
          specGoals.push_back({outcomes.size(), fn, i, width, g.guarded});
        if (options.checkVacuity || options.narrowTrust)
          proofs.push_back({outcomes.size(), fn, i, width, nullptr});
      } else {
        // The goal's queries are encoded later, with the other goals',
        // on --jobs threads (encodePending). Only what needs this walk's
        // shared state is found here: the goal in the witness copy.
        PendingJob p{jobs.size(), fn, i, width};
        p.trackPremises =
            options.narrowTrust && (options.narrowAll || narrowsFact(g.kind));
        p.guardedSpec = g.guarded && fn->hasAttr(PiaDialect::getSpecAttrName());
        p.guards = encodeGuarded && g.guarded;
        if (auto w = witnessOf.find(fn.getSymName().str());
            w != witnessOf.end()) {
          mlir::func::FuncOp wf = w->second;
          auto &wgoals = witnessGoals[wf.getOperation()];
          unsigned wwidth = encodingWidth(module, wf, &symbols);
          if (wgoals.empty())
            buildQuery(module, scan, wf, wwidth, -1, wgoals);
          // A call may ask several goals of one kind at one place, such as
          // two preconditions, so its copy's are told apart by their order.
          auto alike = [&](const Goal &o) {
            return o.kind == g.kind && !o.skipped && o.probeArm == g.probeArm &&
                   o.op->getLoc() == g.op->getLoc();
          };
          auto before = std::count_if(goals.begin(), goals.begin() + i, alike);
          for (size_t k = 0; k < wgoals.size(); ++k)
            if (alike(wgoals[k]) && before-- == 0) {
              p.witnessFn = wf;
              p.witnessGoal = static_cast<int>(k);
              p.witnessWidth = wwidth;
              break;
            }
        }
        Job job{outcomes.size(), Query{}, width, ""};
        job.autoSlice = fn->hasAttr(PiaDialect::getRecordBuffersAttrName());
        job.strategy = strategyOf(fn);
        job.unguarded = p.guardedSpec && !p.guards;
        job.cells = g.op->hasAttr("pia.cells");
        job.key = std::move(key);
        // An entry made without --check-goal-keys has no hash to check.
        if (known)
          job.provedQuery = std::move(known->query);
        jobs.push_back(std::move(job));
        pending.push_back(p);
        if (writeManifest)
          manifestGoals.emplace_back(outcomes.size(),
                                     manifestKey(fn, i, width, out));
        if (fn->hasAttr(PiaDialect::getSpecAttrName()))
          specGoals.push_back({outcomes.size(), fn, i, width, g.guarded});
      }
      opOf.push_back(g.op);
      outcomes.push_back(std::move(out));
      // Encoded queries are large, a whole function's context each, so a
      // module with thousands of goals is encoded and solved in batches
      // and each batch's queries freed, rather than all held at once.
      if (pending.size() >= kEncodeChunk) {
        encodePending();
        if (jobs.size() >= kGoalBatch || scriptBytes(jobs) >= kBatchBytes) {
          threads = std::max(threads, solveAll(jobs, outcomes, options, st));
          jobs.clear();
          askWhole();
        }
      }
    }
  }
  if (firstPass == fnOrder.size()) settleGenerics();
  encodePending();
  st.threads = std::max(threads, solveAll(jobs, outcomes, options, st));
  askWhole();
  askGuarded();
  if (writeManifest) {
    for (auto &[o, key] : manifestGoals) {
      auto e = manifestEntries.find(o);
      if (e == manifestEntries.end() || outcomes[o].goalFile.empty())
        continue;
      e->second.goal = outcomes[o].goalFile;
      written.goals.emplace(key, std::move(e->second));
    }
    std::string text = solve::writeManifest(written);
    // The object names the manifest by what is sealed, not by the seal:
    // the seal is hedged, so two runs seal the same bytes differently, and
    // a cache may pair the object of one with the manifest of another
    // (#1525).
    std::string textHash = solve::sha256(text);
    if (options.manifestKey && !text.empty()) {
      std::optional<std::string> sealed =
          sign::seal(solve::kManifestKind, text, *options.manifestKey);
      text = sealed ? std::move(*sealed) : std::string();
    }
    // Beside the goal files, or in `manifestsDir`, so that a directory of
    // goal files, which a solving action is keyed by, is the same when only
    // the compiler changed (ADR 0115).
    llvm::SmallString<256> path(
        options.manifestsDir.empty() ? options.goalsDir : options.manifestsDir);
    llvm::sys::path::append(path, cat(manifestName, ".manifest"));
    if (text.empty() || !writeAtomically(std::string(path), text)) {
      llvm::errs() << "piac: the manifest " << path
                   << " could not be written\n";
    } else {
      st.manifestHash = textHash;
      // The object compiled in this run counts the goals the manifest
      // lists as proved: --check-proofs holds it to that. A goal written
      // but not listed stays unproved, so no code is generated.
      if (options.assumeEncoded)
        for (auto &[o, key] : manifestGoals)
          if (written.goals.count(key) &&
              written.goals.at(key).goal == outcomes[o].goalFile &&
              outcomes[o].status == Status::Skipped) {
            // Which engine proves it is the verdict's to say: the report
            // names the goal file until --check-proofs puts the engine in
            // (#1522). Every axiom it was given counts as used, so a goal
            // given a trusted item is never taken to rest on none.
            outcomes[o].status = Status::Proved;
            outcomes[o].method =
                std::string(kSignedMethod) + outcomes[o].goalFile;
            outcomes[o].axiomsUsed = outcomes[o].axioms;
          }
    }
  }
  // Batches are solved as goals are encoded, so encoding is the time
  // spent outside solveAll, which counts its own (#1198).
  st.encodeMs = std::max(0.0, msSince(start) - st.solveMs);
  for (const Outcome &o : outcomes) {
    bool smt = o.method != "intervals" && o.method != "presburger" &&
               o.status != Status::Skipped;
    if (isContractGoal(o.kind)) {
      ++st.contractGoals;
      st.contractSmt += smt;
      st.contractCost += o.cost;
    } else {
      ++st.typeGoals;
      st.typeSmt += smt;
      st.typeCost += o.cost;
    }
  }
  // A generated test case that fails says what its failure means
  // (ADR 0056): for a specification check, that the contract cannot be met.
  for (size_t i = 0; i < outcomes.size(); ++i) {
    if (outcomes[i].status != Status::Failed)
      continue;
    auto fn = opOf[i]->getParentOfType<mlir::func::FuncOp>();
    if (!fn)
      fn = mlir::dyn_cast<mlir::func::FuncOp>(opOf[i]);
    if (!fn)
      continue;
    if (auto h = fn->getAttrOfType<mlir::StringAttr>("pia.case_failure"))
      outcomes[i].hint = h.getValue().str();
    // A loop that yields forgets how many it had yielded before (#77).
    if (outcomes[i].kind == ObligationKind::nooverflow &&
        opOf[i]->hasAttr("pia.yielded") && outcomes[i].hint.empty())
      outcomes[i].hint = "bound them in the invariant of the loop that yields, "
                         "as in 'invariant len yielded <= i'";
  }
  if (!options.coreFile.empty()) {
    for (mlir::func::FuncOp f : whole)
      module.push_back(f);
    std::set<std::string> exported;
    for (auto fn : module.getOps<mlir::func::FuncOp>())
      if (fn->hasAttr("pia.exported_proof"))
        if (auto g = fn->getAttrOfType<mlir::StringAttr>("pia.generic_proof"))
          exported.insert(g.getValue().str());
    // As settleGenerics drops them.
    auto dropped = [&](mlir::func::FuncOp fn) {
      auto g = fn->getAttrOfType<mlir::StringAttr>("pia.generic_proof");
      return g &&
             (g.getValue().ends_with("#proof") || fn->hasAttr("pia.sized")) &&
             !provedOnce.count(g.getValue().str()) &&
             !exported.count(g.getValue().str());
    };
    if (!writeAtomically(options.coreFile,
                         core::write(coreOf(module, outcomes, opOf, dropped,
                                            coreTermsOf, scan, metBy))))
      st.coreUnwritten = true;
  }
  if (options.checkVacuity) {
    checkVacuity(module, proofs, outcomes, opOf, options, st);
    for (Wrong &w : checkExterns(module, options, st)) {
      opOf.push_back(w.op);
      outcomes.push_back(std::move(w.outcome));
    }
  }
  // `--emit=goals` writes goals, not code: the build that compiles the
  // module asks the probes (ADR 0115).
  bool compiling = options.goalsDir.empty() || options.assumeEncoded;
  if (compiling) {
    probeArms(module, probes, options, st);
    for (Wrong &w : probeHazards(module, hazards, options, st)) {
      opOf.push_back(w.op);
      outcomes.push_back(std::move(w.outcome));
    }
  }
  module->removeAttr(kProbeArms);
  // The same builds ask which accesses never meet (#807).
  if (options.probeArms && compiling)
    probeAccesses(module, options, st);
  // Per op: whether every goal it raises holds, and how.
  // The strongest engine an op's goals needed: intervals, then Presburger,
  // then SMT (ADR 0020).
  enum Engine { Intervals, Presburger, Smt };
  struct OpState {
    bool all = true;
    Engine engine = Intervals;
  };
  llvm::DenseMap<Operation *, OpState> proved;
  llvm::SmallVector<Operation *> order;
  for (size_t i = 0; i < outcomes.size(); ++i) {
    auto [it, fresh] = proved.try_emplace(opOf[i], OpState{});
    if (fresh) order.push_back(opOf[i]);
    if (outcomes[i].status != Status::Proved)
      it->second.all = false;
    if (outcomes[i].method == "smt" || !outcomes[i].goalFile.empty())
      it->second.engine = Smt;
    if (outcomes[i].method == "presburger")
      it->second.engine = std::max(it->second.engine, Presburger);
  }
  // Each op that raised a goal also gets its stable id (ADR 0079, section
  // 5; ADR 0098): its index among its function's goal ops, in the order
  // they were raised, so a fact can name the goals it rests on.
  llvm::DenseMap<Operation *, int64_t> goalIndex;
  llvm::DenseMap<Operation *, llvm::SmallVector<size_t>> outcomesOf;
  for (size_t i = 0; i < outcomes.size(); ++i)
    outcomesOf[opOf[i]].push_back(i);
  for (Operation *op : order) {
    Operation *fn = mlir::isa<mlir::func::FuncOp>(op)
                        ? op
                        : op->getParentOfType<mlir::func::FuncOp>();
    int64_t index = goalIndex[fn]++;
    for (size_t i : outcomesOf.lookup(op))
      outcomes[i].goal = op == fn ? -1 : index;
    if (op != fn)
      op->setAttr("pia.goal",
                  mlir::IntegerAttr::get(
                      mlir::IntegerType::get(module.getContext(), 64), index));
    OpState state = proved.lookup(op);
    static const char *const kEngine[] = {"intervals", "presburger", "smt"};
    if (state.all && !partial.contains(op))
      op->setAttr("pia.proved", mlir::StringAttr::get(module.getContext(),
                                                      kEngine[state.engine]));
  }
  for (Operation *op : partial)
    if (!op->hasAttr("pia.goal") && !mlir::isa<mlir::func::FuncOp>(op))
      op->setAttr("pia.goal",
                  mlir::IntegerAttr::get(
                      mlir::IntegerType::get(module.getContext(), 64), -1));
  // ADR 0043: the goals proved over sorts, and the generics proved only at
  // their instances.
  for (const Outcome &o : outcomes)
    if (o.generic) ++st.genericGoals;
  if (auto notes = module->getAttrOfType<mlir::ArrayAttr>("pia.not_parametric"))
    for (mlir::Attribute a : notes) {
      llvm::SmallVector<llvm::StringRef, 3> parts;
      mlir::cast<mlir::StringAttr>(a).getValue().split(parts, '\t', 2);
      if (parts.size() == 3)
        st.notParametric.push_back(
            {parts[0].str(), parts[1].str(), parts[2].str()});
    }
  if (options.narrowTrust)
    narrowTrust(module, proofs, goalOps, outcomes, options, st);
  // What shows a step's guard in a contract or an axiom (ADR 0144, section
  // 1), where the function's own code cannot.
  for (size_t i = 0; i < outcomes.size() && i < opOf.size(); ++i) {
    if (outcomes[i].status != Status::Failed || !opOf[i])
      continue;
    auto of = mlir::isa<mlir::func::FuncOp>(opOf[i])
                  ? mlir::cast<mlir::func::FuncOp>(opOf[i])
                  : opOf[i]->getParentOfType<mlir::func::FuncOp>();
    if (!of)
      continue;
    if (of->hasAttr("pia.promise_of"))
      outcomes[i].hint =
          "a contract takes a step only where the contract itself shows its "
          "guard, not the function's body: say it in a 'requires', or in an "
          "'ensures' before this one or to the left of '&&' or '==>'";
    else if (of->hasAttr("pia.guards"))
      outcomes[i].hint = "an axiom takes a step only under its guard, shown "
                         "from the axioms before it: add the guard to its "
                         "'requires'";
  }
  // The report names type parameters as they are written, not stand-ins.
  if (auto names =
          module->getAttrOfType<mlir::DictionaryAttr>("pia.stand_ins")) {
    std::map<std::string, std::string> standIns;
    for (mlir::NamedAttribute a : names)
      standIns[a.getName().str()] =
          mlir::cast<mlir::StringAttr>(a.getValue()).getValue().str();
    for (Outcome &o : outcomes) {
      o.claim = sema::asWritten(o.claim, standIns);
      o.hint = sema::asWritten(o.hint, standIns);
    }
  }
  if (stats) *stats = st;
  return outcomes;
}

bool isTrustedAxiom(Operation *fn) {
  return fn->hasAttr(PiaDialect::getAxiomAttrName()) &&
         !fn->hasAttr("pia.modelled") && !fn->hasAttr("pia.generic_proof");
}

// Whether a value of type `t` holds an integer of a type narrower than its
// storage, such as `int{0..1000}` in an `i16`: a promise that whoever made
// the value may have broken.
static bool holdsRange(Type t) {
  return t
      .walk([](IntType i) {
        return i.fillsStorage() ? mlir::WalkResult::advance()
                                : mlir::WalkResult::interrupt();
      })
      .wasInterrupted();
}

// Whether a call of `f` gives its caller values whose types promise a
// range: results, which an `inout` scalar is one of, or the elements of a
// buffer `f` may write.
static bool givesRanges(mlir::func::FuncOp f) {
  if (llvm::any_of(f.getResultTypes(), holdsRange))
    return true;
  for (unsigned i = 0; i < f.getNumArguments(); ++i)
    if (auto m = f.getArgAttrOfType<mlir::StringAttr>(i, "pia.modifiers"))
      if ((m.getValue().contains("out") || m.getValue().contains("mutable")) &&
          mlir::isa<ArrayType, SliceType>(f.getArgumentTypes()[i]) &&
          holdsRange(f.getArgumentTypes()[i]))
        return true;
  return false;
}

// Whether `f` is code that runs and is compiled here: not an extern's stub,
// an import, or what only proofs read.
static bool runsHere(mlir::func::FuncOp f) {
  return !f.isExternal() && !f->hasAttr("pia.extern") &&
         !f->hasAttr(PiaDialect::getImportAttrName()) &&
         !f->hasAttr(PiaDialect::getSpecAttrName()) &&
         !f->hasAttr(PiaDialect::getLemmaAttrName()) &&
         !f->hasAttr(PiaDialect::getAxiomAttrName()) &&
         !f->hasAttr("pia.generic_proof");
}

// The functions `f` calls or names, each once, in order.
static llvm::SetVector<mlir::StringRef> functionsUsed(mlir::func::FuncOp f) {
  llvm::SetVector<mlir::StringRef> out;
  f.walk([&](Operation *op) {
    if (auto c = mlir::dyn_cast<mlir::func::CallOp>(op))
      out.insert(c.getCallee());
    else if (auto c = mlir::dyn_cast<mlir::func::ConstantOp>(op))
      out.insert(c.getValue());
  });
  return out;
}

// The trusted items each proved outcome may rest on (classifyTrust), and, in
// `values`, those behind the ranges of the values each function is given by
// what it calls. An item that only stands for the proofs of some functions of
// the module is listed with them in `through`.
std::vector<std::set<std::string>>
trustItems(mlir::ModuleOp module, const std::vector<Outcome> &outcomes,
           const std::set<std::string> &trustedFunctions,
           std::map<std::string, std::set<std::string>> *values,
           std::map<std::string, std::set<std::string>> *through) {
  // Looked up for every premise of every outcome, round after round: a
  // module's lookupSymbol scans all its functions each time.
  mlir::SymbolTable symbols(module);
  // The proofs of each generic, by the name its instances give it.
  std::map<std::string, std::vector<std::string>> proofsOf;
  for (auto f : module.getOps<mlir::func::FuncOp>())
    if (auto g = f->getAttrOfType<mlir::StringAttr>("pia.generic_proof"))
      proofsOf[g.getValue().str()].push_back(f.getSymName().str());
  // Functions some proof of which rests on a trusted item, to a fixpoint:
  // a contract is as good as the proof behind it.
  std::set<std::string> trusted;
  std::vector<std::set<std::string>> items(outcomes.size());
  // The outcomes of each goal op, by function and `pia.goal`, which a
  // narrowed proof names as `goal <id>` (#758).
  std::map<std::pair<std::string, int64_t>, std::vector<size_t>> byGoal;
  for (size_t i = 0; i < outcomes.size(); ++i)
    byGoal[{outcomes[i].function, outcomes[i].goal}].push_back(i);
  auto trustedAxiom = [&](const std::string &a) {
    auto f = symbols.lookup<mlir::func::FuncOp>(a);
    return f && isTrustedAxiom(f);
  };
  // The use checks of each concept, by its name without its module: the
  // outcomes of those proved here, and those its module proved
  // (`pia.certified`), which rest on the contracts they call.
  auto conceptOf = [](llvm::StringRef name) {
    return name.split('<').first.rsplit('.').second.empty()
               ? name.split('<').first.str()
               : name.split('<').first.rsplit('.').second.str();
  };
  std::map<std::string, std::vector<size_t>> checksOf;
  std::map<std::string, std::vector<mlir::func::FuncOp>> certifiedOf;
  std::map<std::string, std::string> keyOf; // a use check's key
  {
    std::map<std::string, std::string> conceptOfFn;
    for (auto f : module.getOps<mlir::func::FuncOp>())
      if (auto c = f->getAttrOfType<mlir::StringAttr>("pia.use_check")) {
        conceptOfFn[f.getSymName().str()] = conceptOf(c.getValue());
        keyOf[f.getSymName().str()] = c.getValue().str();
        if (f->hasAttr("pia.certified"))
          certifiedOf[conceptOf(c.getValue())].push_back(f);
      }
    for (size_t i = 0; i < outcomes.size(); ++i)
      if (auto c = conceptOfFn.find(outcomes[i].function);
          c != conceptOfFn.end())
        checksOf[c->second].push_back(i);
  }
  // Whether the use check `check` may be one an instance with the types
  // `args` rests on: a concept's arguments are built from the instance's
  // types, so one of them is spelled in its key. Without its types, any.
  auto atTypes = [&](const std::string &check, mlir::ArrayAttr args) {
    if (!args)
      return true;
    llvm::StringRef key(keyOf[check]);
    llvm::StringRef types = key.split('<').second;
    for (mlir::Attribute a : args)
      if (types.contains(mlir::cast<mlir::StringAttr>(a).getValue()))
        return true;
    return false;
  };
  // The concepts each generic's proof takes laws and requirement
  // contracts of, as axioms (`pia.concepts`).
  std::map<std::string, std::set<std::string>> conceptsOf;
  for (auto f : module.getOps<mlir::func::FuncOp>())
    if (auto g = f->getAttrOfType<mlir::StringAttr>("pia.generic_proof"))
      if (auto cs = f->getAttrOfType<mlir::ArrayAttr>("pia.concepts"))
        for (mlir::Attribute c : cs)
          conceptsOf[g.getValue().str()].insert(
              conceptOf(mlir::cast<mlir::StringAttr>(c).getValue()));
  // A use check its concept's module proved rests on the contracts it
  // calls, which that module's interface marks if they are trusted.
  auto certifiedTrusted = [&](mlir::func::FuncOp u) {
    bool found = false;
    u.walk([&](mlir::func::CallOp c) {
      auto callee = symbols.lookup<mlir::func::FuncOp>(c.getCallee());
      found |=
          callee && (callee->hasAttr("pia.trusted_contract") ||
                     callee->hasAttr("pia.extern") || isTrustedAxiom(callee));
    });
    return found;
  };
  // The item `item`, which stands for the proof of `function`.
  auto proofOf = [&](std::string item, const std::string &function) {
    if (through)
      (*through)[item].insert(function);
    return item;
  };
  // What the contract of `callee` rests on, if that is a trusted item.
  auto contractItem = [&](const std::string &callee) -> std::string {
    auto f = symbols.lookup<mlir::func::FuncOp>(callee);
    if (f && f->hasAttr("pia.extern"))
      return cat("the contract of the extern '", callee, "'");
    // A lowering not proved to refine its body (ADR 0065, section 3).
    if (trustedFunctions.contains(callee) ||
        (f && f->hasAttr("pia.lower") && !f->hasAttr("pia.lower_proved")))
      return cat("the lowering of '", callee, "'");
    if (trusted.contains(callee))
      return proofOf(cat("the contract of '", shownCallee(callee), "'"),
                     callee);
    // An import whose interface marks it trusted in its own module.
    if (f && f->hasAttr("pia.trusted_contract"))
      return cat("the contract of '", callee, "', trusted in its module");
    return "";
  };
  // The type of a value is part of the contract of the function that gave
  // it: every proof in the caller, by intervals too, takes `int{0..1000}`
  // from C at its word, and no query names that as a premise (#2532). So
  // each goal of a function rests on the contract of every function that
  // gives it such a value, and so does what the function gives its own
  // callers, whether or not it raised a goal.
  std::map<std::string, std::vector<std::string>> givenBy;
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    if (f.isExternal() || f->hasAttr("pia.extern") ||
        f->hasAttr(PiaDialect::getImportAttrName()))
      continue;
    for (llvm::StringRef name : functionsUsed(f)) {
      auto callee = symbols.lookup<mlir::func::FuncOp>(name);
      if (callee && !callee->hasAttr(PiaDialect::getSpecAttrName()) &&
          !callee->hasAttr(PiaDialect::getLemmaAttrName()) &&
          !callee->hasAttr(PiaDialect::getAxiomAttrName()) &&
          givesRanges(callee))
        givenBy[f.getSymName().str()].push_back(name.str());
    }
  }
  std::map<std::string, std::set<std::string>> given;
  auto itemsOf = [&](const Outcome &o) {
    std::set<std::string> out;
    if (auto g = given.find(o.function); g != given.end())
      out = g->second;
    if (!o.narrowed)
      for (const std::string &a : o.axioms)
        if (trustedAxiom(a))
          out.insert(cat("the axiom '", a, "'"));
    for (const std::string &p : o.premises) {
      llvm::StringRef r(p);
      if (r.starts_with("assume ")) {
        out.insert(cat("the '", r.split('#').first.str(), "'"));
        continue;
      }
      if (r.consume_front("axiom ")) {
        if (trustedAxiom(r.str()))
          out.insert(cat("the axiom '", r.str(), "'"));
        continue;
      }
      // A goal of the function the proof used is as good as its own
      // proof: it carries over what that rests on.
      if (r.consume_front("goal ")) {
        int64_t id = 0;
        if (r.getAsInteger(10, id))
          continue;
        auto it = byGoal.find({o.function, id});
        if (it != byGoal.end())
          for (size_t j : it->second)
            out.insert(items[j].begin(), items[j].end());
        continue;
      }
      if (!r.consume_front("contract "))
        continue;
      if (std::string item = contractItem(r.str()); !item.empty())
        out.insert(std::move(item));
    }
    // An instance discharged by a generic's proof is as good as that proof,
    // and as the use checks that proved its laws and requirement contracts
    // at the instance's types, which the proof took as axioms.
    if (o.goal < 0)
      if (auto f = symbols.lookup<mlir::func::FuncOp>(o.function))
        if (auto inst = f->getAttrOfType<mlir::StringAttr>("pia.instance_of")) {
          std::string generic = inst.getValue().str();
          for (const std::string &g : proofsOf[generic])
            if (trusted.count(g))
              out.insert(
                  proofOf(cat("the generic proof of '", generic, "'"), g));
          auto args = f->getAttrOfType<mlir::ArrayAttr>("pia.type_args");
          for (const std::string &c : conceptsOf[generic]) {
            for (size_t j : checksOf[c])
              if (!items[j].empty() && atTypes(outcomes[j].function, args))
                out.insert(proofOf(
                    cat("the use check of '", outcomes[j].function, "'"),
                    outcomes[j].function));
            for (mlir::func::FuncOp u : certifiedOf[c])
              if (atTypes(u.getSymName().str(), args) && certifiedTrusted(u))
                out.insert(cat("the use check of '", u.getSymName().str(),
                               "', proved in its module"));
          }
        }
    return out;
  };
  // Items only grow, so this ends.
  for (bool changed = true; changed;) {
    changed = false;
    for (const auto &[f, callees] : givenBy)
      for (const std::string &callee : callees)
        if (std::string item = contractItem(callee);
            !item.empty() && given[f].insert(std::move(item)).second) {
          trusted.insert(f);
          changed = true;
        }
    for (size_t i = 0; i < outcomes.size(); ++i) {
      if (outcomes[i].status != Status::Proved)
        continue;
      std::set<std::string> now = itemsOf(outcomes[i]);
      if (now.size() != items[i].size()) {
        items[i] = std::move(now);
        changed = true;
      }
      if (!items[i].empty() && trusted.insert(outcomes[i].function).second)
        changed = true;
    }
  }
  if (values)
    *values = std::move(given);
  return items;
}

// What reaches each function from outside it that may rest on a trusted item:
// an argument some call in the module passes, and the module state that
// another function wrote. A proof takes both at the word of the function's
// `requires` and types, which are as good as the calls' goals and the values'
// sources (#2532). A call from another module is that module's promise, as a C
// caller's is (docs/codegen.md, "Assumes"). `values` is trustItems's, and each
// goal's op has its `pia.trusted`.
static std::map<std::string, std::set<std::string>>
trustedInputs(mlir::ModuleOp module, const mlir::SymbolTable &symbols,
              const std::map<std::string, std::set<std::string>> &values) {
  std::map<std::string, std::set<std::string>> in, states;
  struct Use {
    std::string callee;
    std::set<std::string> items; // those of the call's `requires` goals
    bool checked = false;        // the call raised a goal
    bool ranges = false;         // it passes a value whose type has a range
    bool gives = false;          // it gives back such a value
  };
  struct Code {
    std::string name;
    std::vector<Use> uses;
    std::vector<std::string> states; // those that hold such values
  };
  std::vector<Code> code;
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    if (!runsHere(f))
      continue;
    Code c{f.getSymName().str(), {}, {}};
    f.walk([&](Operation *op) {
      llvm::StringRef name;
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
        name = call.getCallee();
      else if (auto ref = mlir::dyn_cast<mlir::func::ConstantOp>(op))
        name = ref.getValue();
      else
        return;
      auto callee = symbols.lookup<mlir::func::FuncOp>(name);
      if (!callee || !runsHere(callee))
        return;
      Use u{name.str(), {}, op->hasAttr("pia.goal")};
      if (auto t = op->getAttrOfType<mlir::ArrayAttr>("pia.trusted"))
        for (auto a : t.getAsRange<mlir::StringAttr>())
          u.items.insert(a.str());
      u.ranges = llvm::any_of(callee.getArgumentTypes(), holdsRange);
      u.gives = givesRanges(callee);
      if (u.checked || u.ranges || u.gives)
        c.uses.push_back(std::move(u));
    });
    if (auto names = f->getAttrOfType<mlir::ArrayAttr>("pia.statics")) {
      bool any = false;
      for (unsigned i = 0; i < f.getNumArguments(); ++i)
        any |= f.getArgAttr(i, "pia.static") &&
               holdsRange(f.getArgumentTypes()[i]);
      if (any)
        for (auto n : names.getAsRange<mlir::StringAttr>())
          c.states.push_back(n.str());
    }
    code.push_back(std::move(c));
  }
  auto add = [](std::set<std::string> &to, const std::set<std::string> &from) {
    size_t before = to.size();
    to.insert(from.begin(), from.end());
    return to.size() != before;
  };
  // Items only grow, so this ends.
  for (bool changed = true; changed;) {
    changed = false;
    for (const Code &c : code) {
      for (const Use &u : c.uses) {
        changed |= u.gives && add(in[c.name], in[u.callee]);
        changed |= add(in[u.callee], u.items);
        if (u.checked || u.ranges)
          changed |= add(in[u.callee], in[c.name]);
        if (auto v = values.find(c.name); u.ranges && v != values.end())
          changed |= add(in[u.callee], v->second);
      }
      for (const std::string &s : c.states) {
        if (auto v = values.find(c.name); v != values.end())
          changed |= add(states[s], v->second);
        changed |= add(states[s], in[c.name]);
        changed |= add(in[c.name], states[s]);
      }
    }
  }
  return in;
}

void classifyTrust(mlir::ModuleOp module, const std::vector<Outcome> &outcomes,
                   const std::set<std::string> &trustedFunctions) {
  mlir::MLIRContext *ctx = module.getContext();
  mlir::SymbolTable symbols(module);
  std::map<std::string, std::set<std::string>> values;
  std::vector<std::set<std::string>> items =
      trustItems(module, outcomes, trustedFunctions, &values);
  // Each goal op, and each function with a trusted goal about it as a
  // whole, lists the trusted items its proofs may rest on.
  std::map<std::string, llvm::DenseMap<int64_t, Operation *>> ops;
  auto opFor = [&](const Outcome &o) -> Operation * {
    auto f = symbols.lookup<mlir::func::FuncOp>(o.function);
    if (!f)
      return nullptr;
    if (o.goal < 0)
      return f;
    auto inserted = ops.try_emplace(o.function);
    llvm::DenseMap<int64_t, Operation *> &byGoal = inserted.first->second;
    if (inserted.second)
      f.walk([&](Operation *op) {
        if (auto g = op->getAttrOfType<mlir::IntegerAttr>("pia.goal"))
          byGoal[g.getInt()] = op;
      });
    return byGoal.lookup(o.goal);
  };
  auto mark = [&](Operation *op, llvm::StringRef attr,
                  std::set<std::string> all) {
    if (auto old = op->getAttrOfType<mlir::ArrayAttr>(attr))
      for (mlir::Attribute a : old)
        all.insert(mlir::cast<mlir::StringAttr>(a).str());
    llvm::SmallVector<mlir::Attribute> list;
    for (const std::string &t : all)
      list.push_back(mlir::StringAttr::get(ctx, t));
    op->setAttr(attr, mlir::ArrayAttr::get(ctx, list));
  };
  for (size_t i = 0; i < outcomes.size(); ++i)
    if (!items[i].empty())
      if (Operation *op = opFor(outcomes[i]))
        mark(op, "pia.trusted", items[i]);
  for (const auto &[f, from] : values)
    if (auto fn = symbols.lookup<mlir::func::FuncOp>(f); fn && !from.empty())
      mark(fn, "pia.trusted", from);
  // An arm's probe is no outcome: it rests on the contracts it assumed.
  std::set<std::string> trusted;
  for (size_t i = 0; i < outcomes.size(); ++i)
    if (!items[i].empty())
      trusted.insert(outcomes[i].function);
  for (const auto &[f, from] : values)
    if (!from.empty())
      trusted.insert(f);
  module.walk([&](Operation *op) {
    auto on = op->getAttrOfType<mlir::ArrayAttr>("pia.dead_arms_on");
    if (!on)
      return;
    op->removeAttr("pia.dead_arms_on");
    std::set<std::string> from;
    for (auto c : on.getAsRange<mlir::StringAttr>())
      if (trusted.contains(c.str()))
        from.insert(cat("the contract of '", shownCallee(c.getValue()), "'"));
    if (!from.empty())
      mark(op, "pia.trusted", from);
  });
  for (const auto &[f, from] : trustedInputs(module, symbols, values))
    if (auto fn = symbols.lookup<mlir::func::FuncOp>(f); fn && !from.empty())
      mark(fn, "pia.trusted_inputs", from);
}

std::vector<std::set<std::string>>
trustSources(mlir::ModuleOp module, const std::vector<Outcome> &outcomes) {
  std::map<std::string, std::set<std::string>> values, through;
  std::vector<std::set<std::string>> items =
      trustItems(module, outcomes, {}, &values, &through);
  // Each function's items, those of all its proofs and of its values.
  std::map<std::string, std::set<std::string>> of = std::move(values);
  for (size_t i = 0; i < outcomes.size(); ++i)
    of[outcomes[i].function].insert(items[i].begin(), items[i].end());
  for (std::set<std::string> &from : items) {
    std::set<std::string> sources, seen;
    std::vector<std::string> todo(from.begin(), from.end());
    while (!todo.empty()) {
      std::string item = std::move(todo.back());
      todo.pop_back();
      if (!seen.insert(item).second)
        continue;
      auto t = through.find(item);
      if (t == through.end()) {
        sources.insert(std::move(item));
        continue;
      }
      for (const std::string &f : t->second)
        todo.insert(todo.end(), of[f].begin(), of[f].end());
    }
    from = std::move(sources);
  }
  return items;
}

std::set<std::string> trustBehind(mlir::ModuleOp module,
                                  const std::vector<Outcome> &outcomes,
                                  const std::string &function) {
  std::set<std::string> out;
  if (auto f = module.lookupSymbol<mlir::func::FuncOp>(function)) {
    if (f->hasAttr("pia.extern"))
      out.insert(cat("the contract of the extern '", function, "'"));
    else if (f->hasAttr("pia.trusted_contract"))
      out.insert(
          cat("the contract of '", function, "', trusted in its module"));
  }
  std::map<std::string, std::set<std::string>> values;
  std::vector<std::set<std::string>> items =
      trustItems(module, outcomes, {}, &values);
  out.insert(values[function].begin(), values[function].end());
  for (size_t i = 0; i < outcomes.size(); ++i)
    if (outcomes[i].function == function)
      out.insert(items[i].begin(), items[i].end());
  return out;
}

std::string solverVersion() {
  unsigned major = 0, minor = 0, build = 0, revision = 0;
  Z3_get_version(&major, &minor, &build, &revision);
  return cat(major, ".", minor, ".", build);
}

}  // namespace pia::verify
