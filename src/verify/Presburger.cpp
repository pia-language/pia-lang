// The Presburger stage (ADR 0020). A goal's query is read back from the
// smt dialect, before it is exported for Z3, as a formula over integers:
// linear atoms joined by `and` and `or`, put in disjunctive normal form.
// Each disjunct is an integer polyhedron, and the query holds no solution
// when FPL finds every disjunct empty.

#include "verify/Presburger.h"

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <vector>

#include "mlir/Analysis/Presburger/IntegerRelation.h"
#include "mlir/Analysis/Presburger/PresburgerSpace.h"
#include "mlir/Analysis/Presburger/Simplex.h"
#include "mlir/Dialect/SMT/IR/SMTOps.h"
#include "mlir/Dialect/SMT/IR/SMTTypes.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DynamicAPInt.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::verify::presburger {
namespace detail {

using llvm::DynamicAPInt;
using mlir::Operation;
using mlir::Value;
namespace fpl = mlir::presburger;
namespace smt = mlir::smt;

// An affine term: the sum of coefficient times variable, plus a constant.
struct Lin {
  std::map<unsigned, DynamicAPInt> coef;
  DynamicAPInt c{0};

  static Lin constant(DynamicAPInt v) {
    Lin l;
    l.c = std::move(v);
    return l;
  }
  static Lin var(unsigned v) {
    Lin l;
    l.coef[v] = DynamicAPInt(1);
    return l;
  }
  Lin &add(const Lin &o, const DynamicAPInt &k) {
    for (const auto &[v, a] : o.coef) {
      DynamicAPInt &x = coef[v];
      x += k * a;
      if (x == 0)
        coef.erase(v);
    }
    c += k * o.c;
    return *this;
  }
  Lin scaled(const DynamicAPInt &k) const {
    Lin l;
    return l.add(*this, k);
  }
  bool isConstant() const { return coef.empty(); }
};

Lin minus(const Lin &a, const Lin &b) {
  Lin l = a;
  return l.add(b, DynamicAPInt(-1));
}

// `e >= 0`, or `e = 0` when `eq` is set.
struct Atom {
  Lin e;
  bool eq = false;
};
using Conj = std::vector<Atom>;
// A formula in disjunctive normal form: no disjunct is false, and one
// empty disjunct is true.
using Dnf = std::vector<Conj>;

Dnf truth() { return Dnf{Conj{}}; }

// The atom as a formula, with a constant atom decided on the spot.
Dnf atom(Atom a) {
  if (a.e.isConstant()) {
    bool holds = a.eq ? a.e.c == 0 : a.e.c >= 0;
    return holds ? truth() : Dnf{};
  }
  return Dnf{Conj{std::move(a)}};
}

// Kept per thread, since every bit vector's range asks for one and a
// query has thousands (#2112).
DynamicAPInt pow2(unsigned w) {
  thread_local std::vector<DynamicAPInt> powers{DynamicAPInt(1)};
  while (powers.size() <= w)
    powers.push_back(powers.back() * DynamicAPInt(2));
  return powers[w];
}

// A closed interval; an absent end is unbounded.
struct Range {
  std::optional<DynamicAPInt> lo, hi;
};

// Counts one level of a recursive walk while it is in scope.
struct Deeper {
  explicit Deeper(unsigned &d) : d(d) { ++d; }
  ~Deeper() { --d; }
  unsigned &d;
};

class Translator {
public:
  explicit Translator(const Limits &limits) : limits_(limits) {}

  struct Var {
    Range range;
    // For a declared bit-vector or Int constant: its SMT-LIB name and
    // width (0 for Int), so a model of the problem can name it.
    std::string name;
    unsigned width = 0;
  };
  std::vector<Var> vars;
  // Definitions of the fresh variables that stand for `ite` terms and wrap-
  // arounds: they hold in every model, so they join the goal's cone.
  std::vector<Dnf> defs;
  // The variables that stand for a minimum or maximum the ranges did not
  // decide: a clamp, such as a saturating add's.
  std::set<unsigned> clamps;
  // The clamps whose bound is a constant, as a saturating counter's is:
  // the mark of a cost goal, which gets congruence and the wider cone. A
  // minimum of two lengths is a clamp but not this.
  std::set<unsigned> saturations;

  // The formula `v`, or its negation when `pos` is unset.
  Dnf formula(Value v, bool pos) {
    v = canon(v);
    auto key = std::make_pair(v.getAsOpaquePointer(), pos);
    if (auto it = formulas_.find(key); it != formulas_.end())
      return it->second;
    // A term nested deeper than this is read as `true` (or, below, a free
    // variable): weaker, and the walk stays within a small stack, as in
    // tests/irgen/long_chains.pia.
    Deeper guard(depth_);
    Dnf d = tooDeep() ? truth() : formulaUncached(v, pos);
    // Replacing a subformula of the negation normal form by `true` only
    // weakens the query, so a formula too large to expand is dropped.
    if (d.size() > limits_.disjuncts)
      d = truth();
    formulas_[key] = d;
    return d;
  }

  // The integer that a bit-vector or Int term stands for.
  Lin term(Value v) {
    v = canon(v);
    if (auto it = terms_.find(v); it != terms_.end())
      return it->second;
    Deeper guard(depth_);
    Lin l = tooDeep() ? opaque(v) : termUncached(v);
    terms_[v] = l;
    return l;
  }

  Range rangeOf(const Lin &l) const {
    Range r{l.c, l.c};
    for (const auto &[v, a] : l.coef) {
      const Range &x = vars[v].range;
      const std::optional<DynamicAPInt> &lo = a > 0 ? x.lo : x.hi;
      const std::optional<DynamicAPInt> &hi = a > 0 ? x.hi : x.lo;
      if (r.lo && lo)
        *r.lo += a * *lo;
      else
        r.lo.reset();
      if (r.hi && hi)
        *r.hi += a * *hi;
      else
        r.hi.reset();
    }
    return r;
  }

  // Collects a top-level fact between symbols and constants, `x < y` or
  // `x = c`, whose bounds propagate to the symbols' ranges, so a sum over
  // them that cannot wrap gets no wrap-around variable. Only leaves: a
  // compound side would be read (and its wrap-around decided) before
  // every range is known.
  void collectBound(Value v) {
    auto leaf = [](Value x) {
      Operation *op = x.getDefiningOp();
      return op && mlir::isa<smt::DeclareFunOp, smt::BVConstantOp,
                             smt::ArraySelectOp, smt::ApplyFuncOp>(op);
    };
    if (auto c = v.getDefiningOp<smt::BVCmpOp>()) {
      if (!isSigned(c.getPred()) || !leaf(c.getLhs()) || !leaf(c.getRhs()))
        return;
      Dnf d = compare(c.getPred(), term(c.getLhs()), term(c.getRhs()), true);
      if (d.size() == 1)
        bounds_.insert(bounds_.end(), d[0].begin(), d[0].end());
      return;
    }
    if (auto e = v.getDefiningOp<smt::EqOp>()) {
      if (e.getInputs().size() != 2 ||
          !mlir::isa<smt::BitVectorType>(e.getInputs()[0].getType()) ||
          !leaf(e.getInputs()[0]) || !leaf(e.getInputs()[1]))
        return;
      bounds_.push_back(
          {minus(term(e.getInputs()[0]), term(e.getInputs()[1])), true});
    }
  }

  // Narrows a symbol's range by a top-level comparison with a compound
  // other side, such as a spread's `i < len xs - 1`, from that side's range
  // (#2035): `i + 1` then needs no wrap-around variable. The side is not
  // read as a term: a term read now would keep the wrap-around variables
  // and `ite` cases of ranges not yet narrowed, where the goal, read later,
  // needs none. Returns whether a range changed.
  bool narrowBy(Value v) {
    auto c = v.getDefiningOp<smt::BVCmpOp>();
    if (!c || !isSigned(c.getPred()))
      return false;
    auto symbol = [&](Value x) -> std::optional<unsigned> {
      x = canon(x);
      if (!x.getDefiningOp<smt::DeclareFunOp>())
        return std::nullopt;
      Lin l = term(x);
      if (l.coef.size() != 1 || l.c != 0 || l.coef.begin()->second != 1)
        return std::nullopt;
      return l.coef.begin()->first;
    };
    using P = smt::BVCmpPredicate;
    P p = c.getPred();
    Value other = c.getRhs();
    std::optional<unsigned> x = symbol(c.getLhs());
    if (!x) {
      // Read `a op x` as `x op' a`.
      x = symbol(c.getRhs());
      other = c.getLhs();
      p = p == P::slt   ? P::sgt
          : p == P::sle ? P::sge
          : p == P::sgt ? P::slt
                        : P::sle;
    }
    if (!x || symbol(other))
      return false;
    Range r = rangeOfValue(other);
    Range &rg = vars[*x].range;
    bool changed = false;
    auto lower = [&](const DynamicAPInt &lo) {
      if (!rg.lo || *rg.lo < lo)
        rg.lo = lo, changed = true;
    };
    auto upper = [&](const DynamicAPInt &hi) {
      if (!rg.hi || *rg.hi > hi)
        rg.hi = hi, changed = true;
    };
    if (p == P::slt && r.hi)
      upper(*r.hi - 1);
    if (p == P::sle && r.hi)
      upper(*r.hi);
    if (p == P::sgt && r.lo)
      lower(*r.lo + 1);
    if (p == P::sge && r.lo)
      lower(*r.lo);
    return changed;
  }

  // The range of a bit-vector term from its leaves' ranges, without
  // reading it: a sum that could wrap, or anything else not read already,
  // has its sort's range.
  Range rangeOfValue(Value v, unsigned depth = 0) {
    v = canon(v);
    if (auto it = terms_.find(v); it != terms_.end())
      return rangeOf(it->second);
    Operation *op = v.getDefiningOp();
    Range all = rangeOfType(v.getType());
    if (!op || depth > 16)
      return all;
    if (mlir::isa<smt::DeclareFunOp, smt::BVConstantOp>(op))
      return rangeOf(term(v));
    auto fit = [&](Range r) {
      if (r.lo && r.hi && all.lo && all.hi && *r.lo >= *all.lo &&
          *r.hi <= *all.hi)
        return r;
      return all;
    };
    auto add = [](const Range &a, const Range &b) {
      Range r;
      if (a.lo && b.lo)
        r.lo = *a.lo + *b.lo;
      if (a.hi && b.hi)
        r.hi = *a.hi + *b.hi;
      return r;
    };
    auto scale = [](const Range &a, const DynamicAPInt &k) {
      Range r;
      const std::optional<DynamicAPInt> &lo = k > 0 ? a.lo : a.hi;
      const std::optional<DynamicAPInt> &hi = k > 0 ? a.hi : a.lo;
      if (lo)
        r.lo = *lo * k;
      if (hi)
        r.hi = *hi * k;
      return r;
    };
    auto constant = [&](Value x) -> std::optional<DynamicAPInt> {
      if (x.getDefiningOp<smt::BVConstantOp>())
        return term(x).c;
      return std::nullopt;
    };
    if (auto a = mlir::dyn_cast<smt::BVAddOp>(op))
      return fit(add(rangeOfValue(a.getLhs(), depth + 1),
                     rangeOfValue(a.getRhs(), depth + 1)));
    if (auto n = mlir::dyn_cast<smt::BVNegOp>(op))
      return fit(
          scale(rangeOfValue(n.getInput(), depth + 1), DynamicAPInt(-1)));
    if (auto m = mlir::dyn_cast<smt::BVMulOp>(op)) {
      if (std::optional<DynamicAPInt> k = constant(m.getLhs()))
        return fit(scale(rangeOfValue(m.getRhs(), depth + 1), *k));
      if (std::optional<DynamicAPInt> k = constant(m.getRhs()))
        return fit(scale(rangeOfValue(m.getLhs(), depth + 1), *k));
      return all;
    }
    if (auto ite = mlir::dyn_cast<smt::IteOp>(op))
      return hull(rangeOfValue(ite.getThenValue(), depth + 1),
                  rangeOfValue(ite.getElseValue(), depth + 1), v.getType());
    return all;
  }

  // Interval propagation over the collected facts, a few rounds.
  void propagateBounds() {
    for (unsigned round = 0; round < 4; ++round) {
      bool changed = false;
      for (const Atom &a : bounds_)
        for (int sign : {1, -1}) {
          if (sign < 0 && !a.eq)
            break;
          Lin e = a.e.scaled(DynamicAPInt(sign)); // e >= 0
          for (const auto &[x, k] : e.coef) {
            // k x >= -(rest), with rest = e - k x.
            Lin rest = e;
            rest.coef.erase(x);
            Range rr = rangeOf(rest);
            if (!rr.hi)
              continue;
            Range &rg = vars[x].range;
            if (k > 0) {
              DynamicAPInt lo = llvm::ceilDiv(-*rr.hi, k);
              if (!rg.lo || *rg.lo < lo)
                rg.lo = lo, changed = true;
            } else {
              DynamicAPInt hi = llvm::floorDiv(*rr.hi, -k);
              if (!rg.hi || *rg.hi > hi)
                rg.hi = hi, changed = true;
            }
          }
        }
      if (!changed)
        break;
    }
  }

  // A declared constant the query defines as an application of an
  // uninterpreted function, `(= c (f a b))`, as the verifier names a spec
  // call's result: read as the application, so two constants defined by
  // the same function of the same arguments are one variable. Without
  // that, `scan (full tags n) w` at a call and in a bound are two unknowns
  // that FPL cannot relate (congruence). But not one whose application
  // reads the constant, `n = sum xs n`, itself or through others so
  // defined: the constant would then stand for the application in some
  // places and not in others, and two copies of one term be two unknowns.
  void defineAs(Value c, Value app) {
    if (!definedAs_.contains(c) && !reads(app, c))
      definedAs_[c] = app;
  }

  // Whether a term reads the constant `c`, through definitions too.
  bool reads(Value term, Value c) const {
    llvm::SmallVector<Value> work{term};
    llvm::DenseSet<Value> seen;
    while (!work.empty()) {
      Value v = work.pop_back_val();
      if (v == c)
        return true;
      if (!seen.insert(v).second)
        continue;
      if (Value d = definedAs_.lookup(v))
        work.push_back(d);
      if (Operation *op = v.getDefiningOp())
        work.append(op->operand_begin(), op->operand_end());
    }
    return false;
  }

  // The first of the values computed the same way: the encoder builds a
  // term again in each assertion that uses it, such as `select a i`, and
  // they must be one variable for the facts about them to meet.
  Value canon(Value v) {
    if (auto it = canon_.find(v); it != canon_.end())
      return it->second;
    if (auto d = definedAs_.find(v); d != definedAs_.end()) {
      Value rep = canon(d->second);
      canon_[v] = rep;
      return rep;
    }
    Deeper guard(depth_);
    Operation *op = v.getDefiningOp();
    Value rep = v;
    if (op && op->getNumRegions() == 0 && !mlir::isa<smt::DeclareFunOp>(op) &&
        !tooDeep()) {
      // What the operation is, without the source text a call may carry
      // (`pia.text`): with it, a call named in a quantifier and the same
      // call elsewhere were two unknowns.
      mlir::Attribute what = op->getPropertiesStorageSize() != 0
                                 ? op->getPropertiesAsAttribute()
                                 : mlir::Attribute();
      std::vector<const void *> key{
          op->getName().getAsOpaquePointer(), what.getAsOpaquePointer(),
          v.getType().getAsOpaquePointer(),
          reinterpret_cast<const void *>(
              uintptr_t(mlir::cast<mlir::OpResult>(v).getResultNumber()))};
      for (Value x : op->getOperands())
        key.push_back(canon(x).getAsOpaquePointer());
      rep = shapes_.try_emplace(std::move(key), v).first->second;
    }
    canon_[v] = rep;
    return rep;
  }

private:
  static bool isSigned(smt::BVCmpPredicate p) {
    return p == smt::BVCmpPredicate::slt || p == smt::BVCmpPredicate::sle ||
           p == smt::BVCmpPredicate::sgt || p == smt::BVCmpPredicate::sge;
  }

  unsigned fresh(Range r) {
    vars.push_back({std::move(r), "", 0});
    return vars.size() - 1;
  }

  static Range rangeOfType(mlir::Type t) {
    if (auto bv = mlir::dyn_cast<smt::BitVectorType>(t)) {
      DynamicAPInt half = pow2(bv.getWidth() - 1);
      return {-half, half - 1};
    }
    if (mlir::isa<smt::BoolType>(t))
      return {DynamicAPInt(0), DynamicAPInt(1)};
    return {};
  }

  // The smallest interval holding `a` and `b`, within the range of `t`.
  static Range hull(const Range &a, const Range &b, mlir::Type t) {
    Range r = rangeOfType(t);
    if (a.lo && b.lo) {
      DynamicAPInt lo = std::min(*a.lo, *b.lo);
      if (!r.lo || *r.lo < lo)
        r.lo = lo;
    }
    if (a.hi && b.hi) {
      DynamicAPInt hi = std::max(*a.hi, *b.hi);
      if (!r.hi || *r.hi > hi)
        r.hi = hi;
    }
    return r;
  }

  // A variable for a value the stage does not model: it can be anything
  // its sort holds, which over-approximates the term.
  static bool isCostSum(Value f) {
    auto d = f.getDefiningOp<smt::DeclareFunOp>();
    std::optional<llvm::StringRef> name = d ? d.getNamePrefix() : std::nullopt;
    return name && *name == "spec.Pia.Math.Cost.sadd";
  }

  Lin opaque(Value v) {
    v = canon(v);
    auto it = opaque_.find(v);
    if (it != opaque_.end())
      return Lin::var(it->second);
    unsigned x = fresh(rangeOfType(v.getType()));
    opaque_[v] = x;
    return Lin::var(x);
  }

  // `e` reduced into the w-bit signed range, exactly: e itself when its
  // range already fits, else t = e - 2^w k with t in range.
  Lin wrap(Lin e, unsigned w) {
    DynamicAPInt half = pow2(w - 1), mod = pow2(w);
    Range r = rangeOf(e);
    if (r.lo && r.hi && *r.lo >= -half && *r.hi <= half - 1)
      return e;
    unsigned t = fresh({-half, half - 1});
    Range kr;
    // k = (e - t) / 2^w, so floor((lo - max) / 2^w) <= k <= ceil((hi - min) /
    // 2^w).
    if (r.lo)
      kr.lo = floorDiv(*r.lo - (half - 1), mod);
    if (r.hi)
      kr.hi = ceilDiv(*r.hi + half, mod);
    unsigned k = fresh(kr);
    Lin def = minus(Lin::var(t), e);
    def.add(Lin::var(k), mod); // t - e + 2^w k = 0
    defs.push_back(atom({def, true}));
    return Lin::var(t);
  }

  static DynamicAPInt floorDiv(const DynamicAPInt &a, const DynamicAPInt &b) {
    return llvm::floorDiv(a, b);
  }
  static DynamicAPInt ceilDiv(const DynamicAPInt &a, const DynamicAPInt &b) {
    return llvm::ceilDiv(a, b);
  }

  // `a = d q + r` with 0 <= r < d, for a non-negative `a` and constant d > 0:
  // the quotient, or the remainder when `rem` is set.
  Lin divide(const Lin &a, const DynamicAPInt &d, bool rem) {
    Range ar = rangeOf(a);
    Range qr, rr{DynamicAPInt(0), d - 1};
    if (ar.lo)
      qr.lo = floorDiv(*ar.lo, d);
    if (ar.hi)
      qr.hi = floorDiv(*ar.hi, d);
    unsigned q = fresh(qr), r = fresh(rr);
    Lin def = a;
    def.add(Lin::var(q), -d);
    def.add(Lin::var(r), DynamicAPInt(-1)); // a - d q - r = 0
    defs.push_back(atom({def, true}));
    return Lin::var(rem ? r : q);
  }

  Lin termUncached(Value v) {
    Operation *op = v.getDefiningOp();
    if (!op)
      return opaque(v);
    if (auto c = mlir::dyn_cast<smt::BVConstantOp>(op))
      return Lin::constant(DynamicAPInt(c.getValue().getValue()));
    if (auto c = mlir::dyn_cast<smt::IntConstantOp>(op))
      return Lin::constant(DynamicAPInt(c.getValue()));
    if (auto d = mlir::dyn_cast<smt::DeclareFunOp>(op)) {
      if (!mlir::isa<smt::BitVectorType, smt::IntType>(d.getType()))
        return opaque(v);
      auto it = declared_.find(v);
      if (it != declared_.end())
        return Lin::var(it->second);
      unsigned x = fresh(rangeOfType(d.getType()));
      declared_[v] = x;
      if (std::optional<llvm::StringRef> name = d.getNamePrefix()) {
        vars[x].name = name->str();
        if (auto bv = mlir::dyn_cast<smt::BitVectorType>(d.getType()))
          vars[x].width = bv.getWidth();
      }
      return Lin::var(x);
    }
    auto bvWidth = [&]() -> unsigned {
      return mlir::cast<smt::BitVectorType>(v.getType()).getWidth();
    };
    if (auto a = mlir::dyn_cast<smt::BVAddOp>(op)) {
      Lin e = term(a.getLhs());
      e.add(term(a.getRhs()), DynamicAPInt(1));
      return wrap(std::move(e), bvWidth());
    }
    if (auto n = mlir::dyn_cast<smt::BVNegOp>(op))
      return wrap(term(n.getInput()).scaled(DynamicAPInt(-1)), bvWidth());
    if (auto m = mlir::dyn_cast<smt::BVMulOp>(op)) {
      Lin l = term(m.getLhs()), r = term(m.getRhs());
      if (l.isConstant())
        return wrap(r.scaled(l.c), bvWidth());
      if (r.isConstant())
        return wrap(l.scaled(r.c), bvWidth());
      return opaque(v);
    }
    // Division and remainder of a non-negative value by a positive
    // constant: signed and unsigned agree there, and both are floor's.
    if (mlir::isa<smt::BVSDivOp, smt::BVUDivOp, smt::BVSRemOp, smt::BVURemOp>(
            op)) {
      Lin a = term(op->getOperand(0)), d = term(op->getOperand(1));
      Range ar = rangeOf(a);
      if (d.isConstant() && d.c > 0 && ar.lo && *ar.lo >= 0)
        return divide(a, d.c, mlir::isa<smt::BVSRemOp, smt::BVURemOp>(op));
      return opaque(v);
    }
    if (auto a = mlir::dyn_cast<smt::IntAddOp>(op)) {
      Lin e;
      for (Value x : a.getInputs())
        e.add(term(x), DynamicAPInt(1));
      return e;
    }
    if (auto s = mlir::dyn_cast<smt::IntSubOp>(op))
      return minus(term(s.getLhs()), term(s.getRhs()));
    if (auto m = mlir::dyn_cast<smt::IntMulOp>(op)) {
      // A product with at most one factor that is not a constant.
      DynamicAPInt k(1);
      std::optional<Lin> rest;
      for (Value x : m.getInputs()) {
        Lin t = term(x);
        if (t.isConstant()) {
          k *= t.c;
        } else if (rest) {
          return opaque(v);
        } else {
          rest = std::move(t);
        }
      }
      return rest ? rest->scaled(k) : Lin::constant(k);
    }
    if (mlir::isa<smt::IntDivOp, smt::IntModOp>(op)) {
      Lin a = term(op->getOperand(0)), d = term(op->getOperand(1));
      // SMT-LIB's div and mod are Euclidean: for d > 0, floor's, at any a.
      if (!d.isConstant() || d.c <= 0)
        return opaque(v);
      Range ar = rangeOf(a);
      Range qr, rr{DynamicAPInt(0), d.c - 1};
      if (ar.lo)
        qr.lo = floorDiv(*ar.lo, d.c);
      if (ar.hi)
        qr.hi = floorDiv(*ar.hi, d.c);
      unsigned q = fresh(qr), r = fresh(rr);
      Lin def = a;
      def.add(Lin::var(q), -d.c);
      def.add(Lin::var(r), DynamicAPInt(-1));
      defs.push_back(atom({def, true}));
      return Lin::var(mlir::isa<smt::IntModOp>(op) ? r : q);
    }
    // `Pia.Math.Cost.sadd a b`, which cost counters and bounds sum with
    // (#1441): min(a + b, 2^64 - 1), a clamp like a saturating add's, so
    // a cost goal stays linear. Its variable is the call's own, so two
    // calls on the same terms are one.
    if (auto app = mlir::dyn_cast<smt::ApplyFuncOp>(op))
      if (app.getArgs().size() == 2 && isCostSum(app.getFunc())) {
        Lin s = term(app.getArgs()[0]);
        s.add(term(app.getArgs()[1]), DynamicAPInt(1));
        DynamicAPInt max = pow2(64) - DynamicAPInt(1);
        Value cv = canon(v);
        unsigned t;
        if (auto it = opaque_.find(cv); it != opaque_.end()) {
          t = it->second;
        } else {
          t = fresh({DynamicAPInt(0), max});
          opaque_[cv] = t;
        }
        Lin x = Lin::var(t), hi = Lin::constant(max);
        Range rs = rangeOf(s);
        if (rs.hi && *rs.hi <= max) {
          defs.push_back(atom({minus(x, s), true}));
          return x;
        }
        clamps.insert(t);
        saturations.insert(t);
        defs.push_back(atom({minus(s, x), false}));
        defs.push_back(atom({minus(hi, x), false}));
        Dnf either = atom({minus(x, s), true});
        Dnf other = atom({minus(x, hi), true});
        either.insert(either.end(), other.begin(), other.end());
        defs.push_back(std::move(either));
        return x;
      }
    if (auto ite = mlir::dyn_cast<smt::IteOp>(op)) {
      // A fresh t with (c and t = a) or (not c and t = b), within the
      // hull of the branches' ranges.
      Lin a = term(ite.getThenValue()), b = term(ite.getElseValue());
      // A condition the ranges decide, as a clamp of a sum that cannot
      // reach the bound, picks its branch: no variable, no disjunction.
      if (std::optional<bool> c = decided(ite.getCond()))
        return *c ? a : b;
      Range ra = rangeOf(a), rb = rangeOf(b);
      // The minimum or maximum of two terms, as a saturating add clamps
      // its sum, `ite(x > hi, hi, x)` (#1043): t is also bounded by both,
      // as units. Those are what a bound on a sum of clamped counters
      // needs, and without them the search branched on every clamp of a
      // three-call cost bound and ran out of checks.
      if (int m = minOrMax(ite.getCond(), a, b)) {
        // m < 0: t = min(a, b); m > 0: t = max(a, b).
        unsigned t = fresh(hull(ra, rb, v.getType()));
        clamps.insert(t);
        if (a.coef.empty() || b.coef.empty())
          saturations.insert(t);
        Lin x = Lin::var(t);
        defs.push_back(atom({m < 0 ? minus(a, x) : minus(x, a), false}));
        defs.push_back(atom({m < 0 ? minus(b, x) : minus(x, b), false}));
        Dnf either = atom({minus(x, a), true});
        Dnf other = atom({minus(x, b), true});
        either.insert(either.end(), other.begin(), other.end());
        defs.push_back(std::move(either));
        return x;
      }
      // Without the hull a sum of two clamped counters, known only to lie
      // in their sort's range, needed a wrap-around variable, whose
      // rational relaxation lets the sum be anything.
      unsigned t = fresh(hull(ra, rb, v.getType()));
      Dnf yes = conjoin(formula(ite.getCond(), true),
                        atom({minus(Lin::var(t), a), true}));
      Dnf no = conjoin(formula(ite.getCond(), false),
                       atom({minus(Lin::var(t), b), true}));
      yes.insert(yes.end(), no.begin(), no.end());
      if (yes.size() <= limits_.disjuncts)
        defs.push_back(std::move(yes));
      // Otherwise t is only known to lie in its sort's range: weaker, sound.
      return Lin::var(t);
    }
    if (mlir::isa<smt::ApplyFuncOp, smt::ArraySelectOp>(op))
      return appTerm(op, v);
    return opaque(v);
  }

  // An application whose arguments choose, `f (ite c a b)`, is the choice of
  // the applications, `ite c (f a) (f b)`, which holds of any function: a
  // record merged where two paths meet, such as a table that a branch may
  // have rebuilt, is passed to the specs of its fields in every fact after
  // the merge, while the facts from before it name the fields themselves.
  // Each case is the variable of the application to its own arguments, the
  // same variable wherever those arguments recur, so the facts meet; Z3 does
  // this by congruence, and without it the stage's problem had a point the
  // query does not (NodeHash's room). At most kCases cases, else the
  // application is one unknown, as before.
  static constexpr unsigned kCases = 8;
  struct AppCase {
    Dnf cond;
    unsigned var;
  };
  bool appCases(Operation *app, std::vector<Value> args, Dnf cond,
                std::vector<AppCase> &out) {
    for (Value a : args) {
      auto ite = a.getDefiningOp<smt::IteOp>();
      if (!ite)
        continue;
      Value c = canon(ite.getCond());
      std::vector<Value> yes = args, no = args;
      for (size_t i = 0; i < args.size(); ++i)
        if (auto other = args[i].getDefiningOp<smt::IteOp>())
          if (canon(other.getCond()) == c) {
            yes[i] = canon(other.getThenValue());
            no[i] = canon(other.getElseValue());
          }
      return appCases(app, std::move(yes), conjoin(cond, formula(c, true)),
                      out) &&
             appCases(app, std::move(no), conjoin(cond, formula(c, false)),
                      out);
    }
    if (out.size() >= kCases || cond.size() > limits_.disjuncts)
      return false;
    out.push_back({std::move(cond), appVar(app, args)});
    return true;
  }

  // What an operation is, as canon keys it: its properties, without the
  // source text a call may carry.
  static mlir::Attribute what(Operation *op) {
    return op->getPropertiesStorageSize() != 0 ? op->getPropertiesAsAttribute()
                                               : mlir::Attribute();
  }

  // The variable of the application of app's function to args, which an
  // application of the query with the same arguments shares.
  unsigned appVar(Operation *app, llvm::ArrayRef<Value> args) {
    Value v = app->getResult(0);
    std::vector<const void *> key{app->getName().getAsOpaquePointer(),
                                  what(app).getAsOpaquePointer(),
                                  v.getType().getAsOpaquePointer(), nullptr};
    for (Value x : args)
      key.push_back(canon(x).getAsOpaquePointer());
    unsigned x;
    bool added = false;
    if (auto it = shapes_.find(key); it != shapes_.end()) {
      Value rep = it->second;
      if (auto o = opaque_.find(rep); o != opaque_.end())
        return o->second;
      x = fresh(rangeOfType(v.getType()));
      opaque_[rep] = x;
      added = true;
    } else {
      auto [slot, isNew] = lifted_.try_emplace(key, 0u);
      if (isNew)
        slot->second = fresh(rangeOfType(v.getType()));
      x = slot->second;
      added = isNew;
    }
    if (added)
      noteInstance(app, args, x);
    return x;
  }

  // Congruence (Ackermann): two applications of one function whose
  // arguments are equal are equal. Each application's variable is noted
  // with its arguments; congruence() states, for two that differ only in
  // a few numeric arguments, that one of those differs or the two are
  // equal. Z3 has this from its congruence closure; without it, a fact
  // about `full tags n` meets nothing about `full tags len` where the path
  // says `n = len`.
  struct Instance {
    std::vector<Value> args;
    unsigned var;
  };
  static constexpr unsigned kInstances = 12, kDiffering = 2, kWide = 128;
  void noteInstance(Operation *app, llvm::ArrayRef<Value> args, unsigned x) {
    std::vector<const void *> key{
        app->getName().getAsOpaquePointer(), what(app).getAsOpaquePointer(),
        app->getResult(0).getType().getAsOpaquePointer()};
    if (auto a = mlir::dyn_cast<smt::ApplyFuncOp>(app))
      key.push_back(canon(a.getFunc()).getAsOpaquePointer());
    else if (!args.empty())
      key.push_back(canon(args[0]).getAsOpaquePointer()); // a select's array
    std::vector<Value> canonArgs;
    for (Value a : args)
      canonArgs.push_back(canon(a));
    instances_[key].push_back({std::move(canonArgs), x});
  }

  // A linear term up to its sign, so `x - y` and `y - x` are one key.
  using LinKey = std::pair<std::map<unsigned, DynamicAPInt>, DynamicAPInt>;
  static LinKey linKey(const Lin &l) {
    bool flip = !l.coef.empty() && l.coef.begin()->second < 0;
    LinKey k{l.coef, l.c};
    if (flip) {
      for (auto &[v, c] : k.first)
        c = -c;
      k.second = -k.second;
    }
    return k;
  }

public:
  // facts: the query's translated facts, whose equalities say which
  // arguments of a wide group may meet.
  void congruence(const std::vector<Dnf> &facts) {
    // The differences the query equates somewhere, `x = y` under some
    // guard: in a group of more than kInstances applications, as the
    // `scan 8 t` at every level of a B+ tree descent's bound, only a pair
    // whose differing arguments are among these gets a fact, so the
    // pairs stay few where the query relates the arguments.
    std::set<LinKey> stated;
    auto collect = [&](const Dnf &f) {
      for (const Conj &c : f)
        for (const Atom &a : c)
          if (a.eq && !a.e.isConstant())
            stated.insert(linKey(a.e));
    };
    for (const Dnf &f : facts)
      collect(f);
    for (const Dnf &f : defs)
      collect(f);
    // A copy: reading an argument may note more applications.
    auto groups = instances_;
    for (auto &[key, list] : groups) {
      if (list.size() < 2 || list.size() > kWide)
        continue;
      bool wide = list.size() > kInstances;
      for (size_t i = 0; i < list.size(); ++i)
        for (size_t j = i + 1; j < list.size(); ++j) {
          const Instance &a = list[i], &b = list[j];
          if (a.args.size() != b.args.size() || a.var == b.var)
            continue;
          Dnf d;
          bool ok = true;
          unsigned differing = 0;
          for (size_t k = 0; k < a.args.size() && ok; ++k) {
            if (a.args[k] == b.args[k])
              continue;
            if (!numeric(a.args[k].getType())) {
              ok = false;
              break;
            }
            // Arguments whose difference the ranges keep from 0, such as
            // `n` and `n - 1` in a recursive spec's unfolding, never meet:
            // the pair needs no fact, and a disjunction per such pair made
            // the search run out of checks. A difference of 0 is no case.
            Lin diff = minus(term(a.args[k]), term(b.args[k]));
            Range r = rangeOf(diff);
            if ((r.lo && *r.lo > 0) || (r.hi && *r.hi < 0)) {
              ok = false;
              break;
            }
            if (diff.coef.empty())
              continue;
            if (wide && !stated.count(linKey(diff))) {
              ok = false;
              break;
            }
            if (++differing > kDiffering) {
              ok = false;
              break;
            }
            Dnf u = unequal(term(a.args[k]), term(b.args[k]));
            d.insert(d.end(), u.begin(), u.end());
          }
          if (!ok)
            continue;
          Dnf e = equal(Lin::var(a.var), Lin::var(b.var));
          d.insert(d.end(), e.begin(), e.end());
          defs.push_back(std::move(d));
        }
    }
  }

private:
  // The cases of an application, or none where it chooses nothing or has
  // too many.
  std::vector<AppCase> casesOf(Operation *app) {
    std::vector<Value> args;
    bool chooses = false;
    // Only a choice of a buffer, a record's part or a value of a sort,
    // which the stage cannot name otherwise: a choice of numbers, such as
    // the guarded argument of a recursive spec's unfolding, stays one
    // unknown, as its cases only lengthened the search (spec_out_of_range).
    for (Value a : app->getOperands()) {
      args.push_back(canon(a));
      chooses |= args.back().getDefiningOp<smt::IteOp>() &&
                 !numeric(args.back().getType()) &&
                 !mlir::isa<smt::BoolType>(args.back().getType());
    }
    std::vector<AppCase> cases;
    if (!chooses || !appCases(app, std::move(args), truth(), cases))
      cases.clear();
    return cases;
  }

  Lin appTerm(Operation *app, Value v) {
    std::vector<AppCase> cases = casesOf(app);
    if (cases.empty()) {
      Value c = canon(v);
      bool known = opaque_.count(c);
      Lin x = opaque(v);
      if (!known)
        noteInstance(app, llvm::to_vector(app->getOperands()),
                     x.coef.begin()->first);
      return x;
    }
    Range r;
    for (size_t i = 0; i < cases.size(); ++i)
      r = i ? hull(r, vars[cases[i].var].range, v.getType())
            : vars[cases[i].var].range;
    unsigned t = fresh(r);
    Dnf def;
    for (AppCase &c : cases) {
      Dnf d =
          conjoin(c.cond, atom({minus(Lin::var(t), Lin::var(c.var)), true}));
      def.insert(def.end(), d.begin(), d.end());
    }
    if (def.size() <= limits_.disjuncts)
      defs.push_back(std::move(def));
    return Lin::var(t);
  }

  // A boolean application, by its cases: a 0/1 variable equal to the
  // application's in the case that holds, defined beside the facts, so a
  // formula that uses it gains no disjuncts.
  Dnf appFormula(Operation *app, Value v, bool pos) {
    Value key = canon(v);
    unsigned b;
    if (auto it = choices_.find(key); it != choices_.end()) {
      b = it->second;
    } else {
      std::vector<AppCase> cases = casesOf(app);
      if (cases.empty()) {
        Value c = canon(v);
        bool known = opaque_.count(c);
        Dnf d = unknown(v, pos);
        if (!known)
          noteInstance(app, llvm::to_vector(app->getOperands()),
                       opaque_.lookup(c));
        return d;
      }
      b = fresh(rangeOfType(v.getType()));
      choices_[key] = b;
      Dnf def;
      for (AppCase &c : cases) {
        Dnf d =
            conjoin(c.cond, atom({minus(Lin::var(b), Lin::var(c.var)), true}));
        def.insert(def.end(), d.begin(), d.end());
      }
      if (def.size() <= limits_.disjuncts)
        defs.push_back(std::move(def));
    }
    Lin x = Lin::var(b);
    return pos ? atom({minus(x, Lin::constant(DynamicAPInt(1))), false})
               : atom({x.scaled(DynamicAPInt(-1)), false});
  }

  // The value of the signed comparison `c` when the ranges of its sides
  // decide it.
  std::optional<bool> decided(Value c) {
    auto cmp = canon(c).getDefiningOp<smt::BVCmpOp>();
    if (!cmp || !isSigned(cmp.getPred()))
      return std::nullopt;
    using P = smt::BVCmpPredicate;
    Range l = rangeOf(term(cmp.getLhs())), r = rangeOf(term(cmp.getRhs()));
    // Whether x < y (or x <= y) always, and whether never.
    auto below = [](const Range &x, const Range &y,
                    bool strict) -> std::optional<bool> {
      if (x.hi && y.lo && (strict ? *x.hi < *y.lo : *x.hi <= *y.lo))
        return true;
      if (x.lo && y.hi && (strict ? *x.lo >= *y.hi : *x.lo > *y.hi))
        return false;
      return std::nullopt;
    };
    switch (cmp.getPred()) {
    case P::slt:
      return below(l, r, true);
    case P::sle:
      return below(l, r, false);
    case P::sgt:
      return below(r, l, true);
    case P::sge:
      return below(r, l, false);
    default:
      return std::nullopt;
    }
  }

  // Whether `ite(c, a, b)` is the minimum of a and b (-1), their maximum
  // (1), or neither (0): `c` compares a with b as signed integers.
  int minOrMax(Value c, const Lin &a, const Lin &b) {
    auto cmp = canon(c).getDefiningOp<smt::BVCmpOp>();
    if (!cmp || !isSigned(cmp.getPred()))
      return 0;
    using P = smt::BVCmpPredicate;
    Lin l = term(cmp.getLhs()), r = term(cmp.getRhs());
    // c says `hi > lo` (or `>=`): rewrite `l < r` as `r > l`.
    bool greater = cmp.getPred() == P::sgt || cmp.getPred() == P::sge;
    const Lin &hi = greater ? l : r, &lo = greater ? r : l;
    if (same(a, lo) && same(b, hi))
      return -1; // the smaller when hi > lo, else hi, which is no larger
    if (same(a, hi) && same(b, lo))
      return 1;
    return 0;
  }

  static bool same(const Lin &x, const Lin &y) {
    return x.c == y.c && x.coef == y.coef;
  }

public:
  static Dnf conjoin(const Dnf &a, const Dnf &b) {
    Dnf out;
    for (const Conj &x : a)
      for (const Conj &y : b) {
        Conj c = x;
        c.insert(c.end(), y.begin(), y.end());
        out.push_back(std::move(c));
      }
    return out;
  }

private:
  Dnf conjoinCapped(const Dnf &a, const Dnf &b) {
    if (a.size() * b.size() > limits_.disjuncts)
      return truth();
    return conjoin(a, b);
  }

  // `l < r`, `l <= r` and so on, as atoms.
  static Dnf less(const Lin &l, const Lin &r, bool strict) {
    Lin d = minus(r, l);
    if (strict)
      d.c -= 1;
    return atom({d, false});
  }
  static Dnf equal(const Lin &l, const Lin &r) {
    return atom({minus(l, r), true});
  }
  static Dnf unequal(const Lin &l, const Lin &r) {
    Dnf d = less(l, r, true), g = less(r, l, true);
    d.insert(d.end(), g.begin(), g.end());
    return d;
  }

  bool numeric(mlir::Type t) {
    return mlir::isa<smt::BitVectorType, smt::IntType>(t);
  }

  // A boolean the stage does not model: a 0/1 variable, so each of its
  // occurrences agrees with the others.
  Dnf unknown(Value v, bool pos) {
    Lin x = opaque(v);
    return pos ? atom({minus(x, Lin::constant(DynamicAPInt(1))), false})
               : atom({x.scaled(DynamicAPInt(-1)), false});
  }

  Dnf formulaUncached(Value v, bool pos) {
    Operation *op = v.getDefiningOp();
    if (!op)
      return unknown(v, pos);
    if (auto c = mlir::dyn_cast<smt::BoolConstantOp>(op))
      return c.getValue() == pos ? truth() : Dnf{};
    if (auto n = mlir::dyn_cast<smt::NotOp>(op))
      return formula(n.getInput(), !pos);
    bool isAnd = mlir::isa<smt::AndOp>(op), isOr = mlir::isa<smt::OrOp>(op);
    if (isAnd || isOr) {
      // A conjunction when `and` is asserted or `or` denied.
      if (isAnd == pos) {
        Dnf acc = truth();
        for (Value x : op->getOperands()) {
          acc = conjoinCapped(acc, formula(x, pos));
          if (acc.empty())
            break;
        }
        return acc;
      }
      Dnf acc;
      for (Value x : op->getOperands()) {
        Dnf d = formula(x, pos);
        acc.insert(acc.end(), d.begin(), d.end());
      }
      return acc;
    }
    if (auto i = mlir::dyn_cast<smt::ImpliesOp>(op)) {
      if (pos) {
        Dnf a = formula(i.getLhs(), false), b = formula(i.getRhs(), true);
        a.insert(a.end(), b.begin(), b.end());
        return a;
      }
      return conjoinCapped(formula(i.getLhs(), true),
                           formula(i.getRhs(), false));
    }
    if (auto ite = mlir::dyn_cast<smt::IteOp>(op)) {
      if (!mlir::isa<smt::BoolType>(v.getType()))
        return unknown(v, pos);
      Dnf a = conjoinCapped(formula(ite.getCond(), true),
                            formula(ite.getThenValue(), pos));
      Dnf b = conjoinCapped(formula(ite.getCond(), false),
                            formula(ite.getElseValue(), pos));
      a.insert(a.end(), b.begin(), b.end());
      return a;
    }
    // Two booleans equal (or, denied, different), and xor of two.
    auto iff = [&](Value a, Value b, bool same) {
      Dnf x = conjoinCapped(formula(a, true), formula(b, same));
      Dnf y = conjoinCapped(formula(a, false), formula(b, !same));
      x.insert(x.end(), y.begin(), y.end());
      return x;
    };
    if (auto x = mlir::dyn_cast<smt::XOrOp>(op)) {
      if (x.getInputs().size() != 2)
        return unknown(v, pos);
      return iff(x.getInputs()[0], x.getInputs()[1], !pos);
    }
    if (mlir::isa<smt::EqOp, smt::DistinctOp>(op)) {
      bool eq = mlir::isa<smt::EqOp>(op);
      auto in = op->getOperands();
      mlir::Type t = in[0].getType();
      if (mlir::isa<smt::BoolType>(t)) {
        if (in.size() != 2)
          return unknown(v, pos);
        return iff(in[0], in[1], eq == pos);
      }
      if (!numeric(t))
        return unknown(v, pos);
      std::vector<Lin> ls;
      for (Value x : in)
        ls.push_back(term(x));
      if (eq) {
        if (pos) {
          Dnf acc = truth();
          for (size_t k = 1; k < ls.size(); ++k)
            acc = conjoinCapped(acc, equal(ls[0], ls[k]));
          return acc;
        }
        Dnf acc;
        for (size_t k = 1; k < ls.size(); ++k) {
          Dnf d = unequal(ls[0], ls[k]);
          acc.insert(acc.end(), d.begin(), d.end());
        }
        return acc;
      }
      // distinct: every pair differs; denied, some pair is equal.
      Dnf acc = pos ? truth() : Dnf{};
      for (size_t a = 0; a < ls.size(); ++a)
        for (size_t b = a + 1; b < ls.size(); ++b) {
          if (pos) {
            acc = conjoinCapped(acc, unequal(ls[a], ls[b]));
          } else {
            Dnf d = equal(ls[a], ls[b]);
            acc.insert(acc.end(), d.begin(), d.end());
          }
        }
      return acc;
    }
    if (auto c = mlir::dyn_cast<smt::BVCmpOp>(op)) {
      Lin l = term(c.getLhs()), r = term(c.getRhs());
      smt::BVCmpPredicate p = c.getPred();
      if (!isSigned(p)) {
        // Unsigned order is signed order where both sides are non-negative.
        Range lr = rangeOf(l), rr = rangeOf(r);
        if (!lr.lo || *lr.lo < 0 || !rr.lo || *rr.lo < 0)
          return unknown(v, pos);
      }
      return compare(p, l, r, pos);
    }
    if (auto c = mlir::dyn_cast<smt::IntCmpOp>(op)) {
      Lin l = term(c.getLhs()), r = term(c.getRhs());
      switch (c.getPred()) {
      case smt::IntPredicate::lt:
        return pos ? less(l, r, true) : less(r, l, false);
      case smt::IntPredicate::le:
        return pos ? less(l, r, false) : less(r, l, true);
      case smt::IntPredicate::gt:
        return pos ? less(r, l, true) : less(l, r, false);
      case smt::IntPredicate::ge:
        return pos ? less(r, l, false) : less(l, r, true);
      }
    }
    if (mlir::isa<smt::ApplyFuncOp, smt::ArraySelectOp>(op))
      return appFormula(op, v, pos);
    return unknown(v, pos);
  }

  static Dnf compare(smt::BVCmpPredicate p, const Lin &l, const Lin &r,
                     bool pos) {
    using P = smt::BVCmpPredicate;
    bool lt = p == P::slt || p == P::ult, le = p == P::sle || p == P::ule;
    bool gt = p == P::sgt || p == P::ugt;
    if (lt)
      return pos ? less(l, r, true) : less(r, l, false);
    if (le)
      return pos ? less(l, r, false) : less(r, l, true);
    if (gt)
      return pos ? less(r, l, true) : less(l, r, false);
    return pos ? less(r, l, false) : less(l, r, true); // ge
  }

  // The walk stops at this depth, or once it has used this much of the
  // stack since the translator was made: the translation runs on encoding
  // threads, whose stacks are small (512 KiB on macOS), and a frame's size
  // depends on the build.
  static constexpr unsigned kMaxDepth = 96;
  static constexpr uintptr_t kStackBudget = 256 * 1024;
  bool tooDeep() const {
    auto here = reinterpret_cast<uintptr_t>(__builtin_frame_address(0));
    return depth_ > kMaxDepth ||
           (here < stackTop_ && stackTop_ - here > kStackBudget);
  }
  uintptr_t stackTop_ = reinterpret_cast<uintptr_t>(__builtin_frame_address(0));
  unsigned depth_ = 0;
  const Limits &limits_;
  std::vector<Atom> bounds_;
  llvm::DenseMap<Value, Value> canon_;
  llvm::DenseMap<Value, Value> definedAs_;
  std::map<std::vector<const void *>, Value> shapes_;
  std::map<std::pair<void *, bool>, Dnf> formulas_;
  llvm::DenseMap<Value, Lin> terms_;
  llvm::DenseMap<Value, unsigned> declared_, opaque_;
  // The applications that arguments chose (appVar) and the query lacks.
  std::map<std::vector<const void *>, unsigned> lifted_;
  // The 0/1 variables of boolean applications that arguments chose.
  llvm::DenseMap<Value, unsigned> choices_;
  // In the order the query names them: the key is addresses, whose order
  // changes from run to run, and the problem is part of a .goal file's name.
  llvm::MapVector<std::vector<const void *>, std::vector<Instance>,
                  std::map<std::vector<const void *>, unsigned>>
      instances_;
};

// The polyhedron's row for `e` over the cone's variables, renumbered.
llvm::SmallVector<DynamicAPInt, 8>
row(const Lin &e, const llvm::DenseMap<unsigned, unsigned> &at, unsigned n) {
  llvm::SmallVector<DynamicAPInt, 8> r(n + 1, DynamicAPInt(0));
  for (const auto &[v, a] : e.coef)
    r[at.lookup(v)] = a;
  r[n] = e.c;
  return r;
}

void addAtom(fpl::IntegerPolyhedron &p, const Atom &a,
             const llvm::DenseMap<unsigned, unsigned> &at, unsigned n) {
  auto r = row(a.e, at, n);
  if (a.eq)
    p.addEquality(r);
  else
    p.addInequality(r);
}

void varsOf(const Dnf &d, std::set<unsigned> &out) {
  for (const Conj &c : d)
    for (const Atom &a : c)
      for (const auto &[v, k] : a.e.coef)
        out.insert(v);
}

} // namespace detail
using namespace detail;

// A goal's query, translated: the atoms that always hold (ranges and
// unit facts) and the facts with a choice of disjuncts.
struct Problem {
  unsigned n = 0;
  llvm::DenseMap<unsigned, unsigned> at; // a variable's column
  std::vector<Atom> base;
  std::vector<Dnf> branch;
  Limits limits;
  unsigned variables = 0;
  unsigned clamps = 0; // clamps in the cone
  std::vector<Named> named; // the declared constants in the cone
};

std::shared_ptr<const Problem> prepare(mlir::Block &block, smt::AssertOp goal,
                                       Result &res, const Limits &limits) {
  Translator tr(limits);
  std::vector<smt::AssertOp> asserts;
  for (Operation &op : block)
    if (auto a = mlir::dyn_cast<smt::AssertOp>(op))
      asserts.push_back(a);
  // Constants defined as applications, before any term is read.
  for (smt::AssertOp a : asserts) {
    if (a == goal)
      continue;
    auto eq = a.getInput().getDefiningOp<smt::EqOp>();
    if (!eq || eq.getInputs().size() != 2)
      continue;
    for (unsigned i = 0; i < 2; ++i) {
      Value c = eq.getInputs()[i], t = eq.getInputs()[1 - i];
      // A value of a sort the verifier names, `(= c xs.[i])` as a `let`
      // of a buffer's element, is read as its definition too: the stage
      // has no other way to see that a call on c is the call on the
      // element, as a cost ceiling over the element states it (B+ tree
      // leaf_step's compare).
      bool sorted = !mlir::isa<smt::BitVectorType, smt::IntType, smt::BoolType>(
                        c.getType()) &&
                    t.getDefiningOp<smt::ArraySelectOp>();
      if (c.getDefiningOp<smt::DeclareFunOp>() &&
          (sorted ||
           (t.getDefiningOp<smt::ApplyFuncOp>() &&
            mlir::isa<smt::BitVectorType, smt::IntType>(c.getType())))) {
        tr.defineAs(c, t);
        break;
      }
    }
  }
  // Ranges first, from the top-level facts between symbols, so a sum that
  // cannot wrap gets no wrap-around variable.
  for (smt::AssertOp a : asserts) {
    llvm::SmallVector<Value> work{a.getInput()};
    while (!work.empty()) {
      Value v = work.pop_back_val();
      if (auto andOp = v.getDefiningOp<smt::AndOp>())
        work.append(andOp.getOperands().begin(), andOp.getOperands().end());
      else
        tr.collectBound(v);
    }
  }
  tr.propagateBounds();
  // Then the comparisons with a compound side, from its range, in rounds
  // while one narrows another's symbols.
  for (unsigned round = 0; round < 4; ++round) {
    bool changed = false;
    for (smt::AssertOp a : asserts) {
      llvm::SmallVector<Value> work{a.getInput()};
      while (!work.empty()) {
        Value v = work.pop_back_val();
        if (auto andOp = v.getDefiningOp<smt::AndOp>())
          work.append(andOp.getOperands().begin(), andOp.getOperands().end());
        else
          changed |= tr.narrowBy(v);
      }
    }
    if (!changed)
      break;
    tr.propagateBounds();
  }
  std::vector<Dnf> facts;
  size_t goalAt = asserts.size();
  for (size_t i = 0; i < asserts.size(); ++i) {
    if (asserts[i] == goal)
      goalAt = facts.size();
    facts.push_back(tr.formula(asserts[i].getInput(), true));
  }
  if (goalAt == asserts.size()) {
    res.why = "no goal assertion";
    return nullptr;
  }
  if (facts[goalAt].empty()) {
    res.kind = Result::Kind::Proved; // the negation is false outright
    return nullptr;
  }
  // A goal over a saturated sum, in itself or in a fact that shares one
  // of its variables, such as a counter the query names: a cost goal. It gets
  // congruence and the wider cone (Limits); other goals keep the stage's
  // shorter search, which the pairs only lengthened (tests/verify/sediment).
  bool clamped = false;
  {
    std::set<unsigned> near;
    varsOf(facts[goalAt], near);
    auto scan = [&](const Dnf &f) {
      std::set<unsigned> vs;
      varsOf(f, vs);
      bool touches = false;
      for (unsigned v : vs)
        touches |= near.count(v) > 0;
      if (touches)
        for (unsigned v : vs)
          clamped |= tr.saturations.count(v) > 0;
    };
    for (const Dnf &f : facts)
      scan(f);
    for (const Dnf &f : tr.defs)
      scan(f);
  }
  if (clamped)
    tr.congruence(facts);
  facts.insert(facts.end(), tr.defs.begin(), tr.defs.end());
  // The cone of influence: the facts that share a variable with the goal,
  // directly or through other facts.
  std::vector<std::set<unsigned>> varsOfFact(facts.size());
  for (size_t i = 0; i < facts.size(); ++i)
    varsOf(facts[i], varsOfFact[i]);
  std::set<unsigned> cone = varsOfFact[goalAt];
  // A breadth-first walk, so each fact's distance from the goal orders
  // the search below: the facts near the goal are branched on first.
  constexpr unsigned kOut = ~0u;
  std::vector<unsigned> dist(facts.size(), kOut);
  dist[goalAt] = 0;
  for (unsigned d = 0, grew = 1; grew; ++d) {
    grew = 0;
    std::set<unsigned> next = cone;
    for (size_t i = 0; i < facts.size(); ++i) {
      if (dist[i] != kOut)
        continue;
      // A fact that is false outright is in every cone.
      bool touches = facts[i].empty();
      for (unsigned v : varsOfFact[i])
        if (cone.count(v)) {
          touches = true;
          break;
        }
      if (!touches)
        continue;
      dist[i] = d + 1;
      grew = 1;
      next.insert(varsOfFact[i].begin(), varsOfFact[i].end());
    }
    cone = std::move(next);
  }
  if (cone.empty() && !facts[goalAt].empty()) {
    res.why = "the goal has no affine variable";
    return nullptr;
  }
  unsigned cap = clamped ? std::max(limits.variables, limits.clampedVariables)
                         : limits.variables;
  // Past the limit, the cone keeps the facts nearest the goal, layer by
  // layer, while their variables fit: fewer facts only weaken the query,
  // so an empty set still proves the goal. A cost goal needs little more
  // than its own sums, whose callee costs are named (ADR 0128), while the
  // path conditions around them reach the whole body.
  if (cone.size() > cap) {
    std::set<unsigned> kept = varsOfFact[goalAt];
    unsigned depth = 0;
    for (unsigned d = 1;; ++d) {
      std::set<unsigned> next = kept;
      bool any = false;
      for (size_t i = 0; i < facts.size(); ++i)
        if (dist[i] == d) {
          any = true;
          next.insert(varsOfFact[i].begin(), varsOfFact[i].end());
        }
      if (!any || next.size() > cap)
        break;
      kept = std::move(next);
      depth = d;
    }
    for (size_t i = 0; i < facts.size(); ++i)
      if (dist[i] != kOut && dist[i] > depth)
        dist[i] = kOut;
    cone = std::move(kept);
  }
  res.variables = cone.size();
  if (cone.size() > cap) {
    res.why = "too many variables";
    return nullptr;
  }
  llvm::DenseMap<unsigned, unsigned> at;
  unsigned n = 0;
  for (unsigned v : cone)
    at[v] = n++;
  std::vector<const Dnf *> chosen;
  std::map<const Dnf *, unsigned> distOf;
  for (size_t i = 0; i < facts.size(); ++i)
    if (dist[i] != kOut) {
      distOf[&facts[i]] = dist[i];
      if (facts[i].empty()) { // a hypothesis that is false
        res.kind = Result::Kind::Proved;
        return nullptr;
      }
      if (facts[i].size() == 1 && facts[i][0].empty())
        continue; // true
      chosen.push_back(&facts[i]);
    }
  // Units first; then the facts nearest the goal, which a contradiction
  // most likely involves, and among those the ones with fewest disjuncts.
  std::stable_sort(chosen.begin(), chosen.end(),
                   [&](const Dnf *a, const Dnf *b) {
                     bool ua = a->size() == 1, ub = b->size() == 1;
                     if (ua != ub)
                       return ua;
                     if (distOf[a] != distOf[b])
                       return distOf[a] < distOf[b];
                     return a->size() < b->size();
                   });
  auto prob = std::make_shared<Problem>();
  prob->n = n;
  prob->at = std::move(at);
  prob->limits = limits;
  prob->variables = res.variables;
  for (unsigned v : cone) {
    prob->clamps += tr.clamps.count(v);
    const Translator::Var &x = tr.vars[v];
    if (!x.name.empty())
      prob->named.push_back({prob->at[v], x.name, x.width});
  }
  for (unsigned v : cone) {
    const Range &r = tr.vars[v].range;
    Lin x = Lin::var(v);
    if (r.lo)
      prob->base.push_back({minus(x, Lin::constant(*r.lo)), false});
    if (r.hi)
      prob->base.push_back({minus(Lin::constant(*r.hi), x), false});
  }
  for (const Dnf *d : chosen) {
    if (d->size() == 1)
      prob->base.insert(prob->base.end(), (*d)[0].begin(), (*d)[0].end());
    else
      prob->branch.push_back(*d);
  }
  return prob;
}

// The atoms known to hold, kept so that a disjunct one of them refutes on
// its face is dropped without an emptiness check: `e >= 0` against a known
// `-e + u >= 0` with `e`'s constant plus `u` below 0. An implication under
// a branch, `if c then ...`, reads `not c or ...`, and the goal itself, or
// the path the search took, says `c`. Without this every call's ensures
// under that branch is a fact to branch on, which costs a check or more
// each, and a function that calls a few callees with long contracts ran
// the search out of checks and left the goal to the bit-blaster (#1070: an
// assert after two calls, 24 s at 132 bits, where the linear facts alone
// are unsatisfiable).
class Known {
public:
  void add(const Atom &a) {
    push(keyOf(a.e, false), a.e.c);
    if (a.eq)
      push(keyOf(a.e, true), -a.e.c);
  }
  bool refutes(const Atom &a) const {
    if (a.e.coef.empty())
      return false;
    return clashes(a.e, false) || (a.eq && clashes(a.e, true));
  }
  bool refutes(const Conj &c) const {
    return llvm::any_of(c, [&](const Atom &a) { return refutes(a); });
  }
  size_t mark() const { return undo_.size(); }
  void rollback(size_t m) {
    while (undo_.size() > m) {
      units_[undo_.back()].pop_back();
      undo_.pop_back();
    }
  }

private:
  using Key = std::vector<std::pair<unsigned, DynamicAPInt>>;
  static Key keyOf(const Lin &e, bool negated) {
    Key k;
    for (const auto &[v, a] : e.coef)
      k.emplace_back(v, negated ? -a : a);
    return k;
  }
  void push(Key k, const DynamicAPInt &c) {
    units_[k].push_back(c);
    undo_.push_back(std::move(k));
  }
  // `L + c >= 0` (or, negated, `-L - c >= 0`) against `-L + u >= 0`.
  bool clashes(const Lin &e, bool negated) const {
    auto it = units_.find(keyOf(e, !negated));
    if (it == units_.end())
      return false;
    DynamicAPInt c = negated ? -e.c : e.c;
    return llvm::any_of(it->second,
                        [&](const DynamicAPInt &u) { return c + u < 0; });
  }
  // For each linear part L, the constants u of the known L + u >= 0.
  std::map<Key, std::vector<DynamicAPInt>> units_;
  std::vector<Key> undo_;
};

// Drops the disjuncts the base refutes on its face, to a fixed point: a
// fact left with one disjunct joins the base. Returns false when a fact
// has no disjunct left, so the base refutes it.
bool dropRefuted(std::vector<Atom> &base, std::vector<Dnf> &branch,
                 Known &known) {
  for (const Atom &a : base)
    known.add(a);
  for (bool grew = true; grew;) {
    grew = false;
    std::vector<Dnf> left;
    for (Dnf &d : branch) {
      Dnf kept;
      for (Conj &c : d)
        if (!known.refutes(c))
          kept.push_back(std::move(c));
      if (kept.empty())
        return false;
      if (kept.size() > 1) {
        left.push_back(std::move(kept));
        continue;
      }
      for (const Atom &a : kept[0]) {
        known.add(a);
        base.push_back(a);
      }
      grew = true;
    }
    branch = std::move(left);
  }
  return true;
}

Result solve(const Problem &prob) {
  Result res;
  res.variables = prob.variables;
  const Limits &limits = prob.limits;
  unsigned n = prob.n;
  const llvm::DenseMap<unsigned, unsigned> &at = prob.at;
  // A depth-first search over one disjunct of each fact, on one simplex
  // tableau that is rolled back on the way up: a branch whose rational
  // relaxation is empty has no integer point either, and is cut there.
  fpl::Simplex simplex(n);
  std::vector<Atom> path;
  Known known;
  auto add = [&](const Atom &a) {
    auto r = row(a.e, at, n);
    if (a.eq)
      simplex.addEquality(r);
    else
      simplex.addInequality(r);
    path.push_back(a);
    known.add(a);
  };
  std::vector<Atom> base = prob.base;
  std::vector<Dnf> branch = prob.branch;
  if (!dropRefuted(base, branch, known)) {
    res.kind = Result::Kind::Proved;
    return res;
  }
  {
    // `known` holds the base already.
    size_t m = known.mark();
    for (const Atom &a : base)
      add(a);
    known.rollback(m);
  }
  unsigned checks = 1;
  if (simplex.isEmpty()) {
    res.kind = Result::Kind::Proved;
    return res;
  }
  enum class Leaf { Empty, Open, Limit };
  // A leaf whose rational relaxation is not empty: whether it holds an
  // integer point. Integer emptiness (generalised basis reduction) can be
  // slow on wide ranges, so it is only asked of small polyhedra.
  auto integerEmpty = [&]() {
    res.unasked = true;
    if (n > limits.integerVariables)
      return false;
    for (const Atom &a : path) {
      if (a.e.c > limits.integerMagnitude || a.e.c < -limits.integerMagnitude)
        return false;
      for (const auto &[v, k] : a.e.coef)
        if (k > limits.integerMagnitude || k < -limits.integerMagnitude)
          return false;
    }
    res.unasked = false;
    fpl::IntegerPolyhedron p(fpl::PresburgerSpace::getSetSpace(n));
    for (const Atom &a : path)
      addAtom(p, a, at, n);
    ++res.disjuncts;
    return p.isIntegerEmpty();
  };
  // Whether the path since the last check may have emptied the tableau: a
  // fact the path leaves one disjunct of is taken without a check.
  bool unchecked = false;
  std::function<Leaf(size_t)> search = [&](size_t i) -> Leaf {
    if (i == branch.size()) {
      if (unchecked) {
        if (++checks > limits.checks)
          return Leaf::Limit;
        if (simplex.isEmpty())
          return Leaf::Empty;
      }
      return integerEmpty() ? Leaf::Empty : Leaf::Open;
    }
    // The disjuncts the path does not refute on its face.
    llvm::SmallVector<const Conj *, 4> open;
    for (const Conj &c : branch[i])
      if (!known.refutes(c))
        open.push_back(&c);
    if (open.empty())
      return Leaf::Empty;
    if (open.size() == 1) {
      unsigned snap = simplex.getSnapshot();
      size_t depth = path.size(), m = known.mark();
      bool was = unchecked;
      for (const Atom &a : *open[0])
        add(a);
      unchecked = true;
      Leaf r = search(i + 1);
      unchecked = was;
      simplex.rollback(snap);
      path.resize(depth);
      known.rollback(m);
      return r;
    }
    // Before a real choice, whether the facts taken unchecked emptied the
    // tableau already: one check here saves one for each disjunct below.
    if (unchecked) {
      if (++checks > limits.checks)
        return Leaf::Limit;
      if (simplex.isEmpty())
        return Leaf::Empty;
      unchecked = false;
    }
    // A fact one of whose single-atom disjuncts the path already implies
    // holds wherever the path does: no branch on it.
    for (const Conj *o : open) {
      const Conj &c = *o;
      if (c.size() != 1 || c[0].eq)
        continue;
      if (++checks > limits.checks)
        return Leaf::Limit;
      unsigned snap = simplex.getSnapshot();
      Lin neg = c[0].e.scaled(DynamicAPInt(-1));
      neg.c -= 1; // e <= -1
      simplex.addInequality(row(neg, at, n));
      bool implied = simplex.isEmpty();
      simplex.rollback(snap);
      if (implied)
        return search(i + 1);
    }
    for (const Conj *c : open) {
      if (++checks > limits.checks)
        return Leaf::Limit;
      unsigned snap = simplex.getSnapshot();
      size_t depth = path.size(), m = known.mark();
      bool was = unchecked;
      for (const Atom &a : *c)
        add(a);
      unchecked = false;
      Leaf r = simplex.isEmpty() ? Leaf::Empty : search(i + 1);
      unchecked = was;
      simplex.rollback(snap);
      path.resize(depth);
      known.rollback(m);
      if (r != Leaf::Empty)
        return r;
    }
    return Leaf::Empty;
  };
  Leaf r = search(0);
  res.checks = checks;
  switch (r) {
  case Leaf::Empty:
    break;
  case Leaf::Open:
    res.kind = Result::Kind::Open;
    return res;
  case Leaf::Limit:
    res.why = "too many emptiness checks";
    res.limited = true;
    return res;
  }
  res.kind = Result::Kind::Proved;
  return res;
}

bool hasClamps(const Problem &prob) { return prob.clamps > 0; }

const std::vector<Named> &named(const Problem &prob) { return prob.named; }

Result decide(mlir::Block &block, smt::AssertOp goal, const Limits &limits) {
  Result early;
  std::shared_ptr<const Problem> p = prepare(block, goal, early, limits);
  return p ? solve(*p) : early;
}

// A problem as text (ADR 0115): a goal file carries it, so pia-solve runs
// the search without the smt dialect it was translated from. The output
// is a function of the problem alone: variables and terms are written in
// increasing order, so it is the same on every run and any --jobs.
std::string serialize(const Problem &prob) {
  std::string out;
  llvm::raw_string_ostream os(out);
  const Limits &l = prob.limits;
  os << "fpl 3\n"
     << "n " << prob.n << " variables " << prob.variables << " clamps "
     << prob.clamps << "\n"
     << "limits " << l.disjuncts << " " << l.variables << " " << l.checks << " "
     << l.integerVariables << " " << l.integerMagnitude << "\n";
  std::vector<std::pair<unsigned, unsigned>> at(prob.at.begin(), prob.at.end());
  std::sort(at.begin(), at.end());
  os << "at " << at.size();
  for (auto [v, col] : at)
    os << " " << v << " " << col;
  os << "\n";
  os << "named " << prob.named.size();
  for (const Named &d : prob.named)
    os << " " << d.column << " " << d.name << " " << d.width;
  os << "\n";
  auto atom = [&](const Atom &a) {
    os << (a.eq ? "= " : ">= ") << a.e.c << " " << a.e.coef.size();
    for (const auto &[v, k] : a.e.coef)
      os << " " << v << " " << k;
    os << "\n";
  };
  os << "base " << prob.base.size() << "\n";
  for (const Atom &a : prob.base)
    atom(a);
  os << "branch " << prob.branch.size() << "\n";
  for (const Dnf &d : prob.branch) {
    os << "dnf " << d.size() << "\n";
    for (const Conj &c : d) {
      os << "conj " << c.size() << "\n";
      for (const Atom &a : c)
        atom(a);
    }
  }
  return out;
}

namespace {

// Reads serialize()'s text back, a token at a time.
struct Reader {
  llvm::StringRef rest;
  bool ok = true;

  llvm::StringRef word() {
    rest = rest.ltrim();
    size_t end = rest.find_first_of(" \n");
    llvm::StringRef w = rest.take_front(end);
    rest = rest.drop_front(w.size());
    if (w.empty())
      ok = false;
    return w;
  }
  void expect(llvm::StringRef w) {
    if (word() != w)
      ok = false;
  }
  template <typename T> T number() {
    T v{};
    if (word().getAsInteger(10, v))
      ok = false;
    return v;
  }
  // A decimal integer of any size.
  DynamicAPInt big() {
    llvm::StringRef w = word();
    bool negative = w.consume_front("-");
    if (w.empty())
      ok = false;
    DynamicAPInt v(0);
    for (char ch : w) {
      if (ch < '0' || ch > '9') {
        ok = false;
        return v;
      }
      v = v * DynamicAPInt(10) + DynamicAPInt(ch - '0');
    }
    return negative ? -v : v;
  }
  Atom atom() {
    Atom a;
    llvm::StringRef rel = word();
    if (rel != "=" && rel != ">=")
      ok = false;
    a.eq = rel == "=";
    a.e.c = big();
    size_t terms = number<size_t>();
    for (size_t i = 0; ok && i < terms; ++i) {
      unsigned v = number<unsigned>();
      a.e.coef[v] = big();
    }
    return a;
  }
};

} // namespace

std::string smtlib(const Problem &prob) {
  std::string out;
  llvm::raw_string_ostream os(out);
  // A negative constant as SMT-LIB writes it, `(- 5)`.
  auto number = [&](const DynamicAPInt &v) {
    if (v < 0)
      os << "(- " << -v << ")";
    else
      os << v;
  };
  auto atom = [&](const Atom &a) {
    os << (a.eq ? "(= (+ " : "(>= (+ ");
    number(a.e.c);
    for (const auto &[v, k] : a.e.coef) {
      os << " (* ";
      number(k);
      os << " x" << prob.at.lookup(v) << ")";
    }
    os << ") 0)";
  };
  for (unsigned i = 0; i < prob.n; ++i)
    os << "(declare-const x" << i << " Int)\n";
  for (const Atom &a : prob.base) {
    os << "(assert ";
    atom(a);
    os << ")\n";
  }
  for (const Dnf &d : prob.branch) {
    os << "(assert (or";
    for (const Conj &c : d) {
      os << " (and true";
      for (const Atom &a : c) {
        os << " ";
        atom(a);
      }
      os << ")";
    }
    os << "))\n";
  }
  return out;
}

std::shared_ptr<const Problem> deserialize(llvm::StringRef text) {
  Reader r{text};
  auto prob = std::make_shared<Problem>();
  r.expect("fpl");
  r.expect("3");
  r.expect("n");
  prob->n = r.number<unsigned>();
  r.expect("variables");
  prob->variables = r.number<unsigned>();
  r.expect("clamps");
  prob->clamps = r.number<unsigned>();
  r.expect("limits");
  prob->limits.disjuncts = r.number<unsigned>();
  prob->limits.variables = r.number<unsigned>();
  prob->limits.checks = r.number<unsigned>();
  prob->limits.integerVariables = r.number<unsigned>();
  prob->limits.integerMagnitude = r.number<int64_t>();
  r.expect("at");
  size_t at = r.number<size_t>();
  for (size_t i = 0; r.ok && i < at; ++i) {
    unsigned v = r.number<unsigned>();
    prob->at[v] = r.number<unsigned>();
  }
  r.expect("named");
  size_t named = r.number<size_t>();
  for (size_t i = 0; r.ok && i < named; ++i) {
    Named d;
    d.column = r.number<unsigned>();
    d.name = r.word().str();
    d.width = r.number<unsigned>();
    prob->named.push_back(std::move(d));
  }
  r.expect("base");
  size_t base = r.number<size_t>();
  for (size_t i = 0; r.ok && i < base; ++i)
    prob->base.push_back(r.atom());
  r.expect("branch");
  size_t branch = r.number<size_t>();
  for (size_t i = 0; r.ok && i < branch; ++i) {
    r.expect("dnf");
    Dnf d(r.number<size_t>());
    for (Conj &c : d) {
      r.expect("conj");
      c.resize(r.number<size_t>());
      for (Atom &a : c)
        a = r.atom();
    }
    prob->branch.push_back(std::move(d));
  }
  if (!r.ok || !r.rest.trim().empty())
    return nullptr;
  return prob;
}

} // namespace pia::verify::presburger
