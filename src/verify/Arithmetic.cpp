// Encoder's methods for integer arithmetic and indices.
#include "verify/Encoder.h"

namespace pia::verify {

// `clz`, `ctz`, `popcount`, `bswap`, `rotl` and `rotr` on the w storage
// bits of an unsigned operand, which the encoding holds exactly as a
// non-negative value below 2^w. Each is written with constant shifts and
// masks, so no intermediate value needs more than w + 1 bits, and the
// encoding width is unchanged. A rotation's amount is below w, its goal.
Value Encoder::bitSemantics(Operation *op, llvm::ArrayRef<Value> in) {
  if (!mlir::isa<ClzOp, CtzOp, PopcountOp, BSwapOp, RotlOp, RotrOp>(op))
    return {};
  auto t = mlir::cast<IntType>(op->getOperand(0).getType());
  int64_t w = t.getStorageWidth();
  Value x = in[0];
  auto bit = [&](int64_t i) {
    return eq(bvBin("and", bvBin("ashr", x, bv(i)), bv(1)), bv(1));
  };
  // The SWAR count: bits summed in pairs, then nibbles, then bytes, and
  // the bytes folded into the low one. Every partial sum stays below
  // 2^w and no field carries into the next, so the value is exact. A
  // dozen operations, where adding the w bits one by one made a circuit
  // that was costly (and noisy) to bit-blast at 64 bits.
  if (mlir::isa<PopcountOp>(op)) {
    uint64_t all = w == 64 ? ~0ull : (1ull << w) - 1;
    auto mask = [&](uint64_t m) {
      return bv(static_cast<int64_t>(m & all & 0x7fffffffffffffffull));
    };
    Value v = bvBin(
        "sub", x,
        bvBin("and", bvBin("ashr", x, bv(1)), mask(0x5555555555555555ull)));
    v = bvBin(
        "add", bvBin("and", v, mask(0x3333333333333333ull)),
        bvBin("and", bvBin("ashr", v, bv(2)), mask(0x3333333333333333ull)));
    v = bvBin("and", bvBin("add", v, bvBin("ashr", v, bv(4))),
              mask(0x0f0f0f0f0f0f0f0full));
    for (int64_t s = 8; s < w; s *= 2)
      v = bvBin("add", v, bvBin("ashr", v, bv(s)));
    return bvBin("and", v, bv(127));
  }
  if (mlir::isa<ClzOp>(op)) {
    Value r = bv(w);
    for (int64_t i = 0; i < w; ++i)
      r = ite(bit(i), bv(w - 1 - i), r);
    return r;
  }
  if (mlir::isa<CtzOp>(op)) {
    Value r = bv(w);
    for (int64_t i = w - 1; i >= 0; --i)
      r = ite(bit(i), bv(i), r);
    return r;
  }
  if (mlir::isa<BSwapOp>(op)) {
    int64_t k = w / 8;
    Value r = bv(0);
    for (int64_t i = 0; i < k; ++i) {
      Value byte = bvBin("and", bvBin("ashr", x, bv(8 * i)), bv(255));
      r = bvBin("or", r, bvBin("shl", byte, bv(8 * (k - 1 - i))));
    }
    return r;
  }
  // rotl x n = (x mod 2^(w-n)) * 2^n + x / 2^(w-n), and rotr x n is the
  // same with w - n for n, which also holds for n = 0. With the amount in
  // [0, w], every term stays below 2^w.
  Value n = in[1];
  Value ww = bv(w);
  Value left = mlir::isa<RotlOp>(op) ? n : bvBin("sub", ww, n);
  Value right = bvBin("sub", ww, left); // w - left
  Value mask = bvBin("sub", bvBin("shl", bv(1), right), bv(1));
  Value r = bvBin("or", bvBin("shl", bvBin("and", x, mask), left),
                  bvBin("ashr", x, right));
  return r;
}

// What a contract's shift or rotation gives, where `r` is its term. In code
// a goal keeps the amount below the width, but a contract has none, and the
// encoding holds `a << n` only for the amounts counted in its width
// (contractShift): past them `bvshl` drops bits, and gives 0 in the end, for
// a number that is not 0 (#2086). So where the amount may be outside, the
// result is a number that nothing is said of, the same one for the same
// operands. A shift by a constant has the bits it needs (encodingWidth), and
// `a >> n` is 0 or -1 for any n that is large enough.
Value Encoder::shiftedInWidth(Operation *op, llvm::ArrayRef<Value> in,
                              Value r) {
  using P = mlir::smt::BVCmpPredicate;
  if (!isSpecOp(op))
    return r;
  std::optional<Interval> amount = everywhere(op->getOperand(1));
  bool right = mlir::isa<ShrOp>(op);
  unsigned most = contractShift(op);
  bool fromZero = amount && !amount->first.isNegative();
  bool below = right || (amount && amount->second.sle(APInt(kRangeBits, most)));
  if (mlir::isa<ShlOp>(op) && amount && amount->first == amount->second)
    below = true;
  if (fromZero && below)
    return r;
  Value inside;
  if (!fromZero)
    inside = cmp(P::sge, in[1], bv(0));
  // One end is said with the other, so that pia-check, which reads the term
  // and works out no ranges, has the most that the amount can be.
  if (!below || (!fromZero && !right)) {
    Value under = cmp(P::sle, in[1], bv(static_cast<int64_t>(most)));
    inside = inside ? andOf(inside, under) : under;
  }
  llvm::StringRef name = right                   ? "pia.shr.outside"
                         : mlir::isa<ShlOp>(op)  ? "pia.shl.outside"
                         : mlir::isa<RotlOp>(op) ? "pia.rotl.outside"
                                                 : "pia.rotr.outside";
  return ite(inside, r, apply(name, {in[0], in[1]}, r.getType()));
}

// The values `v`'s term can take on every path, or none where that is
// not known. Code's arithmetic is exact, and a goal keeps its result in
// its type only on the path that computes it: in `if k = 0 then 0 else
// f (k - 1)`, the argument is -1 at k = 0. A contract's arithmetic has
// no goal at all. So a fact asserted on every path must not rest on the
// type of such a value (#1843), only on this, where valueRange's answer
// is for the path that computes it.
std::optional<Encoder::Interval> Encoder::everywhere(Value v) {
  auto type = mlir::dyn_cast<IntType>(v.getType());
  if (!type)
    return std::nullopt;
  if (auto o = v.getDefiningOp<contract::OldOp>())
    return everywhere(o.getOperand());
  if (auto c = v.getDefiningOp<ConvertOp>(); c && c.isWidening())
    return everywhere(c.getInput());
  if (auto k = v.getDefiningOp<ConstantOp>()) {
    APInt x = k.getValue().sextOrTrunc(kRangeBits);
    return Interval{x, x};
  }
  // A callee's body, or this function's own at a call of itself, is read
  // at that call's arguments.
  bool callee = cur_ && cur_->call;
  Operation *def = v.getDefiningOp();
  if (!def) {
    if (callee || (cur_ && cur_->values.count(v)))
      return cur_->values.count(v) && !cur_->computed.contains(v)
                 ? std::optional(rangeOf(type))
                 : std::nullopt;
    auto arg = mlir::cast<mlir::BlockArgument>(v);
    // What a while loop's body gets is what its condition passed on.
    if (auto w =
            mlir::dyn_cast<mlir::scf::WhileOp>(arg.getOwner()->getParentOp());
        w && arg.getOwner() == &w.getAfter().front())
      return everywhere(w.getConditionOp().getArgs()[arg.getArgNumber()]);
    return fn_->isAncestor(arg.getOwner()->getParentOp())
               ? std::optional(rangeOf(type))
               : std::nullopt;
  }
  // Kept in their types where they are made.
  if (mlir::isa<LoadOp, ArbitraryOp, RecPayloadOp, RecTagOp>(def))
    return rangeOf(type);
  if (auto from = mlir::dyn_cast<FromIndexOp>(def))
    return everywhereIndex(from.getInput(), type);
  if (callee || !fn_->isAncestor(def))
    return computedRange(v, type);
  if (auto w = mlir::dyn_cast<mlir::scf::WhileOp>(def))
    return everywhere(
        w.getConditionOp()
            .getArgs()[mlir::cast<mlir::OpResult>(v).getResultNumber()]);
  if (mlir::isa<mlir::func::CallOp, mlir::LoopLikeOpInterface, ForeignOp>(def))
    return rangeOf(type);
  // A loop's carried value is what the demand binds it to.
  bool known = !cur_ || cur_->computed.empty();
  if (known)
    if (auto it = everywhere_.find(v); it != everywhere_.end())
      return it->second;
  std::optional<Interval> range = computedRange(v, type);
  // What code computes in the function's own block is computed on every
  // path, so its goal holds on every path.
  bool always = !spec_.contains(def) && !isSpecFunction(fn_) &&
                def->getBlock() == &fn_.getBody().front();
  if (always && !(range && within(*range, type)))
    range = rangeOf(type);
  if (known)
    everywhere_[v] = range;
  return range;
}

// `everywhere` for an index read as a `type`.
std::optional<Encoder::Interval> Encoder::everywhereIndex(Value index,
                                                          IntType type) {
  if (auto t = index.getDefiningOp<ToIndexOp>())
    return everywhere(t.getInput());
  if (auto l = index.getDefiningOp<LenOp>())
    return maybeOutside(l.getBuffer()) ? std::nullopt
                                       : std::optional(rangeOf(type));
  auto arg = mlir::dyn_cast<mlir::BlockArgument>(index);
  auto loop =
      arg ? mlir::dyn_cast<mlir::scf::ForOp>(arg.getOwner()->getParentOp())
          : nullptr;
  // An arbitrary iteration's index is a constant of its own, which only
  // the loop's path bounds: some value of its type satisfies what is said
  // of it on every other path. `at` says which other values it takes.
  if (!loop || arg != loop.getInductionVar() || !fn_->isAncestor(loop) ||
      (cur_ && cur_->computed.contains(index)))
    return std::nullopt;
  for (Value bound : {loop.getLowerBound(), loop.getUpperBound()}) {
    APInt c;
    if (auto t = bound.getDefiningOp<ToIndexOp>()) {
      if (!within(rangeOf(mlir::cast<IntType>(t.getInput().getType())), type))
        return std::nullopt;
    } else if (!bound.getDefiningOp<LenOp>() &&
               !(mlir::matchPattern(bound, mlir::m_ConstantInt(&c)) &&
                 within({c.sextOrTrunc(kRangeBits), c.sextOrTrunc(kRangeBits)},
                        type))) {
      return std::nullopt;
    }
  }
  return rangeOf(type);
}

// Whether an index a loop starts, ends or steps by may be outside the
// type it is computed in on some path.
bool Encoder::maybeOutsideIndex(Value index) {
  if (auto t = index.getDefiningOp<ToIndexOp>())
    return maybeOutside(t.getInput());
  if (auto l = index.getDefiningOp<LenOp>())
    return maybeOutside(l.getBuffer());
  return !index.getDefiningOp<mlir::arith::ConstantIndexOp>();
}

// `everywhere` for an op's result, from its operands' alone.
std::optional<Encoder::Interval> Encoder::computedRange(Value v, IntType type) {
  Operation *op = v.getDefiningOp();
  // Either arm's value, on any path.
  if (auto ifOp = mlir::dyn_cast<mlir::scf::IfOp>(op)) {
    std::optional<Interval> either;
    for (mlir::Region *arm : {&ifOp.getThenRegion(), &ifOp.getElseRegion()}) {
      if (arm->empty())
        return std::nullopt;
      for (auto [result, yielded] :
           llvm::zip(ifOp.getResults(),
                     arm->front().getTerminator()->getOperands())) {
        if (result != v)
          continue;
        std::optional<Interval> one = everywhere(yielded);
        if (!one)
          return std::nullopt;
        if (!either)
          either = one;
        else
          either = Interval{
              one->first.slt(either->first) ? one->first : either->first,
              one->second.sgt(either->second) ? one->second : either->second};
      }
    }
    return either;
  }
  // A conversion that neither wraps nor saturates is its operand, exact.
  if (auto c = mlir::dyn_cast<ConvertOp>(op))
    return c.getOverflow() == OverflowMode::wrap ||
                   c.getOverflow() == OverflowMode::saturate
               ? std::optional(rangeOf(type))
               : everywhere(c.getInput());
  auto mode = arithMode(op);
  if (!mode)
    return std::nullopt;
  if ((*mode == OverflowMode::wrap || *mode == OverflowMode::saturate) &&
      !op->hasAttr("pia.exact"))
    return rangeOf(type);
  std::optional<Interval> a = everywhere(op->getOperand(0));
  std::optional<Interval> c = everywhere(op->getOperand(1));
  // `x & 0xFF` lies in 0 .. 255 whatever x is.
  if (mlir::isa<BAndOp>(op)) {
    std::optional<Interval> masked;
    for (const std::optional<Interval> &m : {a, c})
      if (m && !m->first.isNegative() &&
          (!masked || m->second.slt(masked->second)))
        masked = Interval{APInt(kRangeBits, 0), m->second};
    if (masked)
      return masked;
  }
  if (!a || !c)
    return std::nullopt;
  if (mlir::isa<DivOp, RemOp>(op) &&
      (a->first.isNegative() || !c->first.isStrictlyPositive()))
    return std::nullopt;
  if (mlir::isa<RemOp>(op))
    return Interval{APInt(kRangeBits, 0), c->second - 1};
  if (mlir::isa<ShlOp, ShrOp>(op) &&
      (c->first.isNegative() ||
       c->second.sge(APInt(kRangeBits, shiftWidth(op)))))
    return std::nullopt;
  std::optional<Interval> range = exactRange(op, *a, *c);
  // A result the encoding cannot hold wraps in it.
  if (!range || range->first.getSignificantBits() > width_ ||
      range->second.getSignificantBits() > width_)
    return std::nullopt;
  return range;
}

// Whether `v` may hold a value outside its type on some path.
bool Encoder::maybeOutside(Value v) {
  if (auto type = mlir::dyn_cast<IntType>(v.getType())) {
    std::optional<Interval> range = everywhere(v);
    return !range || !within(*range, type);
  }
  while (auto o = v.getDefiningOp<contract::OldOp>())
    v = o.getOperand();
  bool callee = cur_ && cur_->call;
  if (callee && cur_->computed.contains(v))
    return true;
  auto slice = v.getDefiningOp<SliceOp>();
  if (!slice)
    return false;
  return callee || !fn_->isAncestor(slice) || spec_.contains(slice) ||
         isSpecFunction(fn_) || slice->getBlock() != &fn_.getBody().front();
}

// Where `v` is in its type because code computed it: the path being
// walked, on which its goals keep it there, or none for a value no goal
// speaks of. The path is a better condition for a fact that needs the
// type than the type itself: every goal on the path has it at hand, where
// `0 <= k - 1` would have to be worked out. A parameter of a callee read
// at a call of code's has the call's path.
Value Encoder::typedOn(Value v) {
  while (auto c = v.getDefiningOp<ConvertOp>()) {
    if (!c.isWidening())
      break;
    v = c.getInput();
  }
  if (cur_)
    return cur_->onPath.contains(v) ? cur_->path : Value();
  Operation *def = v.getDefiningOp();
  if (def && (spec_.contains(def) || !fn_->isAncestor(def) ||
              mlir::isa<contract::OldOp>(def)))
    return Value();
  return pathCondition();
}

// `t`, the term of `v`, where it is in `type`, and the type's least value
// where it is not: what memory or a record holds on the path that
// computes `v`, and on every other path a value it may hold. A load
// assumes its element's type everywhere (#1843).
Value Encoder::heldTo(Value t, Value v, IntType type) {
  if (!t || !maybeOutside(v))
    return t;
  Value path = typedOn(v);
  return ite(path ? path : inRange(t, type), t, bv(type.getLo()));
}

// That the quotient `q` and the remainder `m` rebuild the dividend.
Value Encoder::rebuilds(Value a, Value c, Value q, Value m) {
  return eq(bvBin("add", bvBin("mul", q, c), m), a);
}

// Where `r`, the quotient or the remainder of operands that are not negative,
// lies.
Value Encoder::divided(Value a, Value c, Value r, bool remainder) {
  using P = mlir::smt::BVCmpPredicate;
  Value range = andOf(cmp(P::sge, r, bv(0)), cmp(P::sle, r, a));
  return remainder ? andOf(range, cmp(P::slt, r, c)) : range;
}

// What else holds of `q`, the quotient of any operands. It rounds towards
// zero, so it lies between zero and the dividend, or its negation: equal to it
// when the divisor is 1 or -1, and strictly inside when it is larger. That
// decides whether a quotient fits its type without bit-blasting the divider.
Value Encoder::signedQuotient(Value facts, Value a, Value c, Value q) {
  using P = mlir::smt::BVCmpPredicate;
  Value zero = bv(0);
  Value negA = bvBin("sub", zero, a);
  Value one = bv(1), minusOne = bv(-1);
  auto between = [&](Value lo, Value hi) {
    return andOf(cmp(P::sle, lo, q), cmp(P::sle, q, hi));
  };
  auto inside = [&](Value lo, Value hi) {
    return andOf(cmp(P::slt, lo, q), cmp(P::slt, q, hi));
  };
  Value posA = cmp(P::sge, a, zero), negAq = cmp(P::sle, a, zero);
  Value posC = cmp(P::sgt, c, zero), negC = cmp(P::slt, c, zero);
  facts = andOf(facts, implies(andOf(posA, posC), between(zero, a)));
  facts = andOf(facts, implies(andOf(negAq, posC), between(a, zero)));
  facts = andOf(facts, implies(andOf(posA, negC), between(negA, zero)));
  facts = andOf(facts, implies(andOf(negAq, negC), between(zero, negA)));
  facts = andOf(facts, implies(eq(c, one), eq(q, a)));
  facts = andOf(facts, implies(eq(c, minusOne), eq(q, negA)));
  Value wide = andOf(notOf(eq(c, one)), notOf(eq(c, minusOne)));
  facts =
      andOf(facts, implies(andOf(wide, cmp(P::sgt, a, zero)), inside(negA, a)));
  return andOf(facts,
               implies(andOf(wide, cmp(P::slt, a, zero)), inside(a, negA)));
}

// What else holds of `m`, the remainder: |m| < |c|, as two linear cases rather
// than with ite, which is the shape contracts state it in, and its sign.
Value Encoder::signedRemainder(Value facts, Value a, Value c, Value m) {
  using P = mlir::smt::BVCmpPredicate;
  Value zero = bv(0);
  Value negC = bvBin("sub", zero, c);
  facts = andOf(facts, implies(cmp(P::sgt, c, zero),
                               andOf(cmp(P::slt, negC, m), cmp(P::slt, m, c))));
  facts = andOf(facts, implies(cmp(P::slt, c, zero),
                               andOf(cmp(P::slt, c, m), cmp(P::slt, m, negC))));
  facts = andOf(facts, implies(cmp(P::sge, a, zero), cmp(P::sge, m, zero)));
  return andOf(facts, implies(cmp(P::sle, a, zero), cmp(P::sle, m, zero)));
}

// What divisionLemma says, over constants for the operands (--core-file): of
// any, of ones whose types have no negative value, and of the quotient and the
// remainder of others. tests/lean/Division.lean proves it.
void Encoder::runDivision(Division of) {
  using P = mlir::smt::BVCmpPredicate;
  Value a = declare(bvType(), "", false), c = declare(bvType(), "", false);
  Value zero = bv(0);
  Value q = bvBin("sdiv", a, c), m = bvBin("srem", a, c);
  auto state = [&](Value p, llvm::StringRef what) {
    assertTerm(p)->setAttr("pia.axiom", b_.getStringAttr(what));
  };
  auto given = [&](Value facts) {
    state(implies(notOf(eq(c, zero)), facts), "ensures");
  };
  Value whole = rebuilds(a, c, q, m);
  // The least value has no negation.
  Value least =
      bv(APInt::getSignedMinValue(width_).sextOrTrunc(kRangeBits) + 1);
  switch (of) {
  // Two parts of what is said of two operands that are not negative, for a
  // fact that says them apart, under a condition that gives the signs.
  case Division::Any:
    state(whole, "always");
    break;
  case Division::Positive:
    state(cmp(P::sle, zero, a), "requires");
    state(cmp(P::sgt, c, zero), "requires");
    state(divided(a, c, q, /*remainder=*/false), "ensures");
    state(divided(a, c, m, /*remainder=*/true), "ensures");
    break;
  case Division::Unsigned:
    state(cmp(P::sle, zero, a), "requires");
    state(cmp(P::sle, zero, c), "requires");
    given(andOf(whole, divided(a, c, q, /*remainder=*/false)));
    given(andOf(whole, divided(a, c, m, /*remainder=*/true)));
    break;
  case Division::Quotient:
    state(cmp(P::sle, least, a), "requires");
    given(signedQuotient(whole, a, c, q));
    break;
  case Division::Remainder:
    state(cmp(P::sle, least, c), "requires");
    given(signedRemainder(whole, a, c, m));
    break;
  }
}

// Bit-blasting a division is slow: Z3 cannot show `a mod b < b` for
// 68-bit values within its timeout, nor `(a / b) * b + a mod b = a` for
// 32-bit ones. So the facts of truncating division are stated beside the
// term, when the divisor is not zero: the quotient and the remainder
// rebuild the dividend, the remainder has the dividend's sign and is
// smaller than the divisor in magnitude, and, for non-negative operands,
// the quotient and remainder lie in [0, a]. Each holds of the encoding,
// which is wide enough that none of these terms overflows. Inside a
// quantifier the operands may be bound variables, which a top-level fact
// cannot mention, so none is stated there.
//
// An operand's type bounds it only where the operand is computed: at
// k = 0 the `k - 1` of a branch not taken is -1, though a u8. These facts
// are asserted on every path, so what they say of an operand that may be
// outside its type is said only where it is inside (#1843). The identity
// holds of every value.
void Encoder::divisionLemma(Operation *op, Value a, Value c, Value r) {
  using P = mlir::smt::BVCmpPredicate;
  if (quantifierDepth_ > 0 || !mlir::isa<DivOp, RemOp>(op))
    return;
  bool nonNegative = true;
  for (Value operand : op->getOperands()) {
    auto t = mlir::dyn_cast<IntType>(operand.getType());
    if (!t)
      return;
    nonNegative = nonNegative && !t.getLo().isNegative();
  }
  Value zero = bv(0);
  Value q = mlir::isa<DivOp>(op) ? r : bvBin("sdiv", a, c);
  Value m = mlir::isa<RemOp>(op) ? r : bvBin("srem", a, c);
  Value facts = rebuilds(a, c, q, m);
  std::optional<Interval> rangeA = everywhere(op->getOperand(0));
  std::optional<Interval> rangeC = everywhere(op->getOperand(1));
  if (nonNegative) {
    Value range = divided(a, c, r, mlir::isa<RemOp>(op));
    Value inside, path;
    if (!rangeA || rangeA->first.isNegative()) {
      path = typedOn(op->getOperand(0));
      if (!path)
        inside = cmp(P::sge, a, zero);
    }
    if (!rangeC || rangeC->first.isNegative()) {
      if (Value p = typedOn(op->getOperand(1))) {
        path = p;
      } else {
        Value positive = cmp(P::sgt, c, zero);
        inside = inside ? andOf(inside, positive) : positive;
      }
    }
    if (path)
      inside = inside ? andOf(path, inside) : path;
    facts = andOf(facts, inside ? implies(inside, range) : range);
  } else if (mlir::isa<DivOp>(op)) {
    facts = signedQuotient(facts, a, c, q);
  } else if (mlir::isa<RemOp>(op)) {
    facts = signedRemainder(facts, a, c, m);
  }
  Value given = notOf(eq(c, zero));
  // The least value has no negation, which the signed facts use. No type
  // reaches it, but a value outside its type may.
  if (!nonNegative) {
    Value least = bv(APInt::getSignedMinValue(width_).sextOrTrunc(kRangeBits));
    if (!rangeA)
      given = andOf(given, notOf(eq(a, least)));
    if (!rangeC)
      given = andOf(given, notOf(eq(c, least)));
  }
  assertTerm(implies(given, facts));
}

// Whether `t` holds every value of its bits: [0, 2^k - 1] or
// [-2^(k-1), 2^(k-1) - 1].
bool Encoder::wholeWidth(IntType t) {
  APInt lo = bound(t.getLo(), kRangeBits), hi = bound(t.getHi(), kRangeBits);
  APInt size = hi - lo + 1;
  if (!size.isPowerOf2())
    return false;
  return lo.isZero() || lo == -(size.ashr(1));
}

// The values a cost counter's add (IRGen marks it `pia.cost_add`) can
// take: the sum of its operands' type bounds. None for any other op:
// code's own saturating arithmetic keeps both tests, which the solver
// searches faster beside the code they guard (Inflate took 1.6 times the
// cost without them).
std::optional<std::pair<APInt, APInt>> Encoder::sumRange(Operation *op) {
  if (!mlir::isa<AddOp>(op) || op->getNumOperands() != 2 ||
      !op->hasAttr("pia.cost_add"))
    return std::nullopt;
  auto a = mlir::dyn_cast<IntType>(op->getOperand(0).getType());
  auto b = mlir::dyn_cast<IntType>(op->getOperand(1).getType());
  if (!a || !b)
    return std::nullopt;
  return std::make_pair(
      bound(a.getLo(), kRangeBits) + bound(b.getLo(), kRangeBits),
      bound(a.getHi(), kRangeBits) + bound(b.getHi(), kRangeBits));
}

// `x` reduced into `t` by the overflow mode. `range`, when given, is
// what x can be: a side of `t` it cannot pass gets no test. A cost counter's
// saturating add of two usize values cannot go below 0, and each test it does
// not need is one more case for the solver to split on in every cost goal
// (#1441).
Value Encoder::applyMode(Value x, IntType t, OverflowMode mode,
                         std::optional<std::pair<APInt, APInt>> range) {
  using P = mlir::smt::BVCmpPredicate;
  switch (mode) {
  case OverflowMode::proof:
  case OverflowMode::trap:
    return x;
  case OverflowMode::saturate: {
    Value lo = bv(t.getLo()), hi = bv(t.getHi());
    bool below = true, above = true;
    if (range) {
      below = range->first.slt(bound(t.getLo(), kRangeBits));
      above = range->second.sgt(bound(t.getHi(), kRangeBits));
    }
    // Built in the order it always was when both tests stay, so that
    // every other query is the same term for term.
    if (below && above)
      return ite(cmp(P::slt, x, lo), lo, ite(cmp(P::sgt, x, hi), hi, x));
    if (above)
      return ite(cmp(P::sgt, x, hi), hi, x);
    if (below)
      return ite(cmp(P::slt, x, lo), lo, x);
    return x;
  }
  case OverflowMode::wrap: {
    APInt size =
        bound(t.getHi(), kRangeBits) - bound(t.getLo(), kRangeBits) + 1;
    Value lo = bv(t.getLo());
    return bvBin("add", lo, bvBin("smod", bvBin("sub", x, lo), bv(size)));
  }
  }
  return x;
}

// Where element `i` of `buffer` lives in its root buffer: `i` itself, or
// the slice's offset plus `i`. Null when a slice's offset is unknown.
// A view of a face (ADR 0130) has its byte offset in `views` and its
// elements `size` bytes apart there.
Value Encoder::elementIndex(Value buffer, Value i,
                            llvm::DenseMap<Value, Value> &views) {
  if (!i)
    return Value();
  bool faced = faceKey(buffer) != Value() ||
               (cur_ && cur_->faced.count(buffer)) || walkFaced_.count(buffer);
  if (!faced && !buffer.getDefiningOp<SliceOp>())
    return i;
  Value off = views.lookup(buffer);
  if (!off)
    off = views_.lookup(buffer);
  if (!off)
    return Value();
  unsigned k = strideOf(buffer);
  return bvBin("add", off, k == 1 ? i : bvBin("mul", i, bv(k)));
}

// `forall i. 0 <= i < len ==> f(i)`.
Value Encoder::forallIndex(llvm::function_ref<Value(Value)> body) {
  auto build = [&](OpBuilder &ob, Location, mlir::ValueRange vars) -> Value {
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
    return body(vars[0]);
  };
  auto q = create<mlir::smt::ForallOp>(mlir::TypeRange{bvType()}, build);
  markOrigin(q, kFromData);
  return q.getResult();
}

// A write through a buffer that an `if` or `match` chose: the verifier
// does not know which buffer it reaches, so it is a goal that fails.
void Encoder::refuseChosenWrite(Operation *op) {
  goal(ObligationKind::assert_, op,
       "the write reaches a known buffer (writing through a slice chosen "
       "by an 'if' or 'match' is not supported yet; write before choosing)",
       boolConst(false), false);
}

// A fresh array that holds a slice's elements, read from `root` at
// `off`: what a callee sees as its parameter.
// Whether a term is the bit-vector constant 0.
bool Encoder::isZeroBV(Value v) {
  auto c = v ? v.getDefiningOp<mlir::smt::BVConstantOp>() : nullptr;
  return c && c.getValue().getValue().isZero();
}

// Whether two terms are the same expression: the same value, or the
// same op with the same attributes over operands that are the same.
// Declarations are never the same, since each is a fresh constant.
bool Encoder::sameTerm(Value a, Value b, unsigned depth) {
  if (a == b)
    return true;
  if (!a || !b || depth == 0)
    return false;
  Operation *x = a.getDefiningOp(), *y = b.getDefiningOp();
  if (!x || !y || x->getName() != y->getName() ||
      x->getAttrDictionary() != y->getAttrDictionary() ||
      x->getNumOperands() != y->getNumOperands() || x->getNumRegions() != 0 ||
      y->getNumRegions() != 0 || mlir::isa<mlir::smt::DeclareFunOp>(x))
    return false;
  if (mlir::cast<mlir::OpResult>(a).getResultNumber() !=
      mlir::cast<mlir::OpResult>(b).getResultNumber())
    return false;
  for (auto [p, q] : llvm::zip(x->getOperands(), y->getOperands()))
    if (!sameTerm(p, q, depth - 1))
      return false;
  return true;
}

// Whether two terms are constants that differ.
bool Encoder::distinctConstants(Value a, Value b) {
  auto x = a.getDefiningOp<mlir::smt::BVConstantOp>();
  auto y = b.getDefiningOp<mlir::smt::BVConstantOp>();
  return x && y && x.getValue().getValue() != y.getValue().getValue();
}

// Whether `inner` is `outer` or nested in it, so a value `outer` defined
// earlier may be used at the end of `inner`.
bool Encoder::encloses(mlir::Block *outer, mlir::Block *inner) {
  for (mlir::Block *b = inner; b;) {
    if (b == outer)
      return true;
    Operation *parent = b->getParentOp();
    b = parent ? parent->getBlock() : nullptr;
  }
  return false;
}

Value Encoder::viewArray(Value root, Value off, Value len, bool reuse,
                         unsigned stride) {
  using P = mlir::smt::BVCmpPredicate;
  // A view from 0 reads what its root does at each index below its
  // length, and nothing else is read through it: it is the root. So
  // `xs.[0 .. n]`, as an array is passed where a slice is wanted, is
  // the same term in code and in a contract, and needs no fact, which a
  // quantifier could not hold.
  if (isZeroBV(off) && stride == 1) {
    if (quantifierDepth_ == 0 && b_.getInsertionBlock() == solverBlock_) {
      wholeViews_.push_back({root, len});
      for (const BoundView &m : boundViews_)
        if (m.stride == 1 && sameTerm(m.root, root))
          assertTerm(eq(applyBoundView(m, off, len), root));
    }
    return root;
  }
  if (quantifierDepth_ > 0)
    return boundView(root, off, len, stride);
  // A spec function applied to a view, `sum_r (w.[k .. k + n]) n` in a
  // contract, and a call passed the same view share one array, as do a
  // call's own precondition and postcondition, so a kernel's ensures
  // about the slice it was passed is about the caller's slice too: two
  // fresh arrays equal only element by element give a spec function two
  // unrelated values. Two calls in code never share one: that made some
  // code goals far costlier (Pia.Image.Gif.Encode's frame loop, +45%).
  mlir::Block *block = b_.getInsertionBlock();
  bool spec = reuse || viewSpec_;
  for (const View &m : viewArrays_)
    if ((spec || m.spec || (viewCall_ && m.call == viewCall_)) &&
        encloses(m.block, block) && sameTerm(m.root, root) &&
        sameTerm(m.off, off) && sameTerm(m.len, len) && m.stride == stride)
      return m.array;
  Value v = declare(root.getType(), "", false);
  Type elem = mlir::cast<mlir::smt::ArrayType>(root.getType()).getRangeType();
  assertTerm(forallIndex([&](Value i) {
    Value inside = andOf(cmp(P::sge, i, bv(0)), cmp(P::slt, i, len));
    Value same = eq(
        create<mlir::smt::ArraySelectOp>(elem, v, i),
        create<mlir::smt::ArraySelectOp>(
            elem, root,
            bvBin("add", off, stride == 1 ? i : bvBin("mul", i, bv(stride)))));
    return implies(inside, same);
  }));
  // Two slices of one buffer with equal ends are one value, however the
  // ends are written, so a spec function that is not unfolded gives them
  // one result (#1742). Their arrays agree below their length, which
  // extensionality needs of every index. They are said to be equal here,
  // rather than each to its root past its length: a contract may equate
  // slices of two buffers, which says nothing of what lies beyond them.
  for (const View &m : viewArrays_)
    if ((spec || m.spec || (viewCall_ && m.call == viewCall_)) &&
        encloses(m.block, block) && sameTerm(m.root, root) &&
        m.stride == stride && !distinctConstants(m.off, off) &&
        !distinctConstants(m.len, len))
      assertTerm(
          implies(andOf(eq(m.off, off), eq(m.len, len)), eq(m.array, v)));
  viewArrays_.push_back({block, root, off, len, v, viewCall_, spec, stride});
  for (const BoundView &m : boundViews_)
    if (m.stride == stride && sameTerm(m.root, root))
      assertTerm(eq(applyBoundView(m, off, len), v));
  return v;
}

Value Encoder::applyBoundView(const BoundView &v, Value off, Value len) {
  return create<mlir::smt::ApplyFuncOp>(v.root.getType(), v.fun,
                                        mlir::ValueRange{off, len});
}

// The slice [off, off + len) of `root` inside a quantifier, whose ends may
// read its variables, so no constant can stand for it (#2229). It is a
// function of its ends, the same one wherever a claim slices `root`, so
// `forall b. p xs.[b .. b + 2]` follows from itself with `p` opaque. A slice
// outside a quantifier is what the function gives at its ends, so an assumed
// claim can be used at one. Its elements are read through it
// (throughBoundView): said as a fact about every offset, they made a false
// goal run for a minute. None for a buffer that depends on the quantifier.
Value Encoder::boundView(Value root, Value off, Value len, unsigned stride) {
  if (const BoundView *of = boundViewOf(root)) {
    // A slice of a slice is one of the buffer that both are part of.
    auto apply = root.getDefiningOp<mlir::smt::ApplyFuncOp>();
    if (of->stride != 1)
      off = bvBin("mul", off, bv(of->stride));
    off = bvBin("add", apply.getArgs()[0], off);
    stride *= of->stride;
    root = of->root;
  }
  for (const BoundView &m : boundViews_)
    if (m.stride == stride && sameTerm(m.root, root))
      return applyBoundView(m, off, len);
  if (root.getParentBlock() != solverBlock_ || readsBound(root))
    return Value();
  BoundView view{root, Value(), stride};
  {
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToStart(solverBlock_);
    view.fun = create<mlir::smt::DeclareFunOp>(
        mlir::smt::SMTFuncType::get(ctx_, {bvType(), bvType()}, root.getType()),
        b_.getStringAttr(cat("pia_", nextName_++)));
    b_.setInsertionPointToEnd(solverBlock_);
    for (const View &m : viewArrays_)
      if (m.block == solverBlock_ && m.stride == stride &&
          sameTerm(m.root, root))
        assertTerm(eq(applyBoundView(view, m.off, m.len), m.array));
    if (stride == 1)
      for (auto &[whole, l] : wholeViews_)
        if (sameTerm(whole, root))
          assertTerm(eq(applyBoundView(view, bv(0), l), root));
  }
  boundViews_.push_back(view);
  return applyBoundView(view, off, len);
}

// What `arr` is a slice of, when it is one that boundView made.
const Encoder::BoundView *Encoder::boundViewOf(Value arr) {
  if (boundViews_.empty())
    return nullptr;
  if (auto apply = arr.getDefiningOp<mlir::smt::ApplyFuncOp>())
    for (const BoundView &m : boundViews_)
      if (m.fun == apply.getFunc())
        return &m;
  return nullptr;
}

// Element `at` of a slice that boundView made is an element of its buffer.
// Past the slice's length nothing is read where it matters: that a read is
// in bounds is a goal of the function that makes it. One that an `if` chooses
// is an element of the taken branch's buffer (chosenBuffer).
void Encoder::throughBoundView(Value &arr, Value &at) {
  if (boundViews_.empty())
    return;
  if (auto either = arr.getDefiningOp<mlir::smt::IteOp>()) {
    Value c = either.getCond(),
          arrs[] = {either.getThenValue(), either.getElseValue()},
          ats[] = {at, at};
    for (int k : {0, 1})
      throughBoundView(arrs[k], ats[k]);
    if (arrs[0] == either.getThenValue() && arrs[1] == either.getElseValue())
      return;
    arr = arrs[0] == arrs[1] ? arrs[0] : ite(c, arrs[0], arrs[1]);
    at = ats[0] == ats[1] ? at : ite(c, ats[0], ats[1]);
    return;
  }
  const BoundView *view = boundViewOf(arr);
  if (!view)
    return;
  auto apply = arr.getDefiningOp<mlir::smt::ApplyFuncOp>();
  if (view->stride != 1)
    at = bvBin("mul", at, bv(view->stride));
  at = bvBin("add", apply.getArgs()[0], at);
  arr = view->root;
}

// The root after a call wrote the slice [off, off + len) of it: fresh,
// and equal to `root` everywhere else.
Value Encoder::writtenThrough(Value root, Value off, Value len) {
  using P = mlir::smt::BVCmpPredicate;
  Value r = declare(root.getType(), "", false);
  Type elem = mlir::cast<mlir::smt::ArrayType>(root.getType()).getRangeType();
  Value end = bvBin("add", off, len);
  assertTerm(forallIndex([&](Value j) {
    Value outside = orOf(cmp(P::slt, j, off), cmp(P::sge, j, end));
    Value same = eq(create<mlir::smt::ArraySelectOp>(elem, r, j),
                    create<mlir::smt::ArraySelectOp>(elem, root, j));
    return implies(outside, same);
  }));
  return r;
}

// A lambda wrote the slice `buffer` in place, and its closure's field,
// the slice `now`, says what it holds after the call (#1735): the
// elements and the length of `now`, with the rest of the storage
// `buffer` views as it was.
void Encoder::writtenByLambda(Value buffer, Value now) {
  Value root = rootOf(buffer), from = now ? rootOf(now) : Value();
  if (!arrays_.count(root))
    return;
  Value off = views_.lookup(buffer), len = lengths_.lookup(buffer);
  Value arr = now && from == now ? arrays_.lookup(from) : Value();
  if (arr && arr.getType() != arrays_[root].getType())
    arr = Value();
  if (Value held = now ? lengths_.lookup(now) : Value(); held && len)
    assume(eq(held, len));
  bool faced = faces_.count(root) || facesOfBytes_.count(root);
  if (faced || (buffer != root && !(off && len))) {
    havocArray(root);
    return;
  }
  Value inner = arr ? innerLengths_.lookup(from) : Value();
  if (buffer == root) {
    havocArray(root);
    if (arr)
      setArray(root, arr);
    if (inner && innerLengths_.count(root))
      innerLengths_[root] = inner;
    return;
  }
  Value after = writtenThrough(arrays_[root], off, len);
  // A cast that fills its view (#2296): only a goal that reads the bytes
  // after it needs to know which of them stand.
  if (!now)
    definitions_.emplace_back(after, lastAssert_);
  if (arr) {
    using P = mlir::smt::BVCmpPredicate;
    Type elem = mlir::cast<mlir::smt::ArrayType>(arr.getType()).getRangeType();
    assume(forallIndex([&](Value j) {
      Value in = andOf(cmp(P::sge, j, bv(0)), cmp(P::slt, j, len));
      return implies(in, eq(create<mlir::smt::ArraySelectOp>(
                                elem, after, bvBin("add", off, j)),
                            create<mlir::smt::ArraySelectOp>(elem, arr, j)));
    }));
  }
  setArray(root, after);
  if (innerLengths_.count(root))
    innerLengths_[root] = declare(innerLengths_[root].getType(), "", false);
}

// A specification's computed array (ADR 0088, section 5): `elements`, the
// terms of what it holds, stored into an array of one value of their type. An
// element that is a slice is its contents, and its length is in `lens`
// (#2616). Adds to `arrays`, `lengths` and `inner`, or says false when an
// element is not known.
bool Encoder::computedArray(ArrayOfOp a, llvm::ArrayRef<Value> elements,
                            llvm::ArrayRef<Value> lens,
                            llvm::DenseMap<Value, Value> &arrays,
                            llvm::DenseMap<Value, Value> &lengths,
                            llvm::DenseMap<Value, Value> &inner) {
  auto sort = mlir::dyn_cast_or_null<mlir::smt::ArrayType>(sortOf(a.getType()));
  if (!sort)
    return false;
  const bool slices = holdsSlices(a.getType());
  Value arr, held = slices ? emptyLengths() : Value();
  for (size_t i = 0; i < elements.size(); ++i) {
    Value v = elements[i];
    if (!v || v.getType() != sort.getRangeType() || (slices && !lens[i]))
      return false;
    Value e = a.getElements()[i], at = bv(static_cast<int64_t>(i));
    if (auto it = mlir::dyn_cast<IntType>(e.getType()))
      v = heldTo(v, e, it);
    if (!arr)
      arr = create<mlir::smt::ArrayBroadcastOp>(
          sort, fillOf(a.getType().getElementType(), v));
    arr = create<mlir::smt::ArrayStoreOp>(sort, arr, at, v);
    if (slices)
      held = create<mlir::smt::ArrayStoreOp>(held.getType(), held, at,
                                             heldTo(lens[i], e, indexRange()));
  }
  if (!arr)
    arr = create<mlir::smt::ArrayBroadcastOp>(
        sort, fillOf(a.getType().getElementType(), Value()));
  arrays[a.getResult()] = arr;
  lengths[a.getResult()] = bv(static_cast<int64_t>(a.getType().getLength()));
  if (slices)
    inner[a.getResult()] = held;
  return true;
}

bool Encoder::semantics(Operation *op, llvm::ArrayRef<Value> in,
                        llvm::DenseMap<Value, Value> &arrays,
                        llvm::DenseMap<Value, Value> &lengths,
                        llvm::DenseMap<Value, Value> &views,
                        llvm::SmallVectorImpl<Value> &out,
                        llvm::DenseMap<Value, Value> *inner) {
  using P = mlir::smt::BVCmpPredicate;
  // Buffers are tracked in `arrays` and `lengths`, not as operand terms.
  for (auto [v, operand] : llvm::zip(in, op->getOperands()))
    if (!v && !mlir::isa<ArrayType, SliceType>(operand.getType()))
      return false;
  if (auto c = mlir::dyn_cast<ConstantOp>(op)) {
    out.push_back(bv(c.getValue()));
    return true;
  }
  // Recursive values (ADR 0047): a constructor applied to the payload's
  // fields, a buffer as its contents and length; the tag; a payload's
  // fields, read with the constructor's selectors.
  if (auto mk = mlir::dyn_cast<RecMakeOp>(op)) {
    unsigned tag = 0;
    const RecCtor *c = recCtor(mk.getType(), mk.getCtor(), tag);
    if (!c)
      return false;
    llvm::SmallVector<Value> args;
    for (auto [v, operand] : llvm::zip(in, op->getOperands())) {
      Type t = operand.getType();
      if (!mlir::isa<ArrayType, SliceType>(t)) {
        auto it = mlir::dyn_cast<IntType>(t);
        args.push_back(it ? heldTo(v, operand, it) : v);
        continue;
      }
      // A view of a buffer has no contents of its own to hold.
      if (rootOf(operand) != operand)
        return false;
      Value arr = arrays.lookup(operand), len = lengths.lookup(operand);
      if (!arr || !len)
        return false;
      args.push_back(arr);
      args.push_back(len);
      if (holdsSlices(t)) {
        Value lens = inner ? inner->lookup(operand) : Value();
        if (!lens)
          lens = innerLengths_.lookup(operand);
        if (!lens)
          return false;
        args.push_back(lens);
      }
    }
    if (args.size() != c->sorts.size())
      return false;
    for (unsigned k = 0; k < args.size(); ++k) {
      if (c->wide[k]) {
        if (args[k].getType() != c->wide[k])
          return false;
        args[k] =
            recApply(cat(bufSort(c->wide[k]), ".of"), {args[k]}, c->sorts[k]);
      }
      if (args[k].getType() != c->sorts[k])
        return false;
    }
    out.push_back(recApply(c->name, args, sortOf(mk.getType())));
    return true;
  }
  if (auto tg = mlir::dyn_cast<RecTagOp>(op)) {
    out.push_back(
        recApply(cat(recSort(tg.getInput().getType().getName()), ".tag"),
                 {in[0]}, bvType()));
    return true;
  }
  if (auto pl = mlir::dyn_cast<RecPayloadOp>(op)) {
    unsigned tag = 0;
    const RecCtor *c = recCtor(pl.getInput().getType(), pl.getCtor(), tag);
    if (!c || c->leaves.size() != pl.getNumResults())
      return false;
    unsigned k = 0;
    auto field = [&](unsigned i) {
      std::string sel = cat(c->name, ".", i);
      Value f = recApply(sel, {in[0]}, c->sorts[i]);
      return c->wide[i]
                 ? recApply(cat(bufSort(c->wide[i]), ".at"), {f}, c->wide[i])
                 : f;
    };
    for (auto [r, leaf] : llvm::zip(pl.getResults(), c->leaves)) {
      if (mlir::isa<ArrayType, SliceType>(leaf)) {
        arrays[r] = field(k);
        lengths[r] = field(k + 1);
        // A payload's buffer of slices keeps its element lengths, in
        // code and in a contract, which reads `d.slot.[j].slot` of a
        // result's `Ok d` through them.
        if (holdsSlices(leaf) && &arrays == &arrays_)
          innerLengths_[r] = field(k + 2);
        else if (holdsSlices(leaf) && inner)
          (*inner)[r] = field(k + 2);
        k += holdsSlices(leaf) ? 3 : 2;
        out.push_back(bv(0)); // a placeholder: buffers are not terms
        continue;
      }
      out.push_back(field(k++));
    }
    return true;
  }
  if (mlir::isa<RecEqOp>(op)) {
    out.push_back(eq(in[0], in[1]));
    return true;
  }
  if (auto m = mlir::dyn_cast<RecMeasureOp>(op)) {
    out.push_back(recMeasure(m.getKind(), in[0], m.getInput().getType()));
    return true;
  }
  if (op->hasAttr("pia.cost_sadd") && mlir::isa<AddOp>(op) && in.size() == 2)
    if (Value sum = costSum(in[0], in[1])) {
      out.push_back(sum);
      return true;
    }
  if (auto m = arithMode(op)) {
    Value exact = exactArith(op, in[0], in[1]);
    if (mlir::isa<ShlOp, ShrOp>(op))
      exact = shiftedInWidth(op, in, exact);
    divisionLemma(op, in[0], in[1], exact);
    // Each op is read in its own mode. IRGen gives a contract's
    // arithmetic `proof`, which is exact, so `ensures result = a * b` in
    // an @overflow(wrap) function means the mathematical product. Code
    // whose value only reaches a contract, such as a cost counter's
    // saturating add, still computes in its mode (#1235). A bitwise
    // and, or or xor of two values of a whole-width type, such as `u32`,
    // is one of that type, so its mode changes nothing, and reducing it
    // only slows the query (float_reals' bit tests took minutes).
    auto rt = mlir::cast<IntType>(op->getResult(0).getType());
    // An op IRGen marks `pia.exact` cannot wrap, by the facts or goals
    // it is made with, so where only contracts read it, it is read
    // exactly, as they read it; code keeps the reduction, which the
    // solver searches faster beside the code it guards (Par.pia's
    // collectives took 1.6 times the cost read exactly everywhere).
    if ((mlir::isa<BAndOp, BOrOp, BXorOp>(op) && wholeWidth(rt)) ||
        (op->hasAttr("pia.exact") && isSpecOp(op))) {
      out.push_back(exact);
      return true;
    }
    out.push_back(applyMode(exact, rt, *m, sumRange(op)));
    return true;
  }
  if (Value r = bitSemantics(op, in)) {
    if (mlir::isa<RotlOp, RotrOp>(op))
      r = shiftedInWidth(op, in, r);
    out.push_back(r);
    return true;
  }
  if (auto c = mlir::dyn_cast<CmpOp>(op)) {
    Value r;
    switch (c.getPredicate()) {
    case CmpPredicate::eq:
      r = eq(in[0], in[1]);
      break;
    case CmpPredicate::ne:
      r = notOf(eq(in[0], in[1]));
      break;
    case CmpPredicate::lt:
      r = cmp(P::slt, in[0], in[1]);
      break;
    case CmpPredicate::le:
      r = cmp(P::sle, in[0], in[1]);
      break;
    case CmpPredicate::gt:
      r = cmp(P::sgt, in[0], in[1]);
      break;
    case CmpPredicate::ge:
      r = cmp(P::sge, in[0], in[1]);
      break;
    }
    out.push_back(r);
    return true;
  }
  if (auto c = mlir::dyn_cast<ConvertOp>(op)) {
    out.push_back(applyMode(in[0], c.getType(), c.getOverflow()));
    return true;
  }
  if (auto c = mlir::dyn_cast<ExactConstantOp>(op)) {
    out.push_back(exactConst(c.getValue(), mlir::isa<RealType>(c.getType())));
    return true;
  }
  if (mlir::isa<ExactAddOp, ExactSubOp, ExactMulOp, ExactDivOp>(op)) {
    out.push_back(exactArith(op, in[0], in[1],
                             mlir::isa<RealType>(op->getResult(0).getType())));
    return true;
  }
  if (auto c = mlir::dyn_cast<ExactCmpOp>(op)) {
    out.push_back(exactCmp(c.getPredicate(), in[0], in[1],
                           mlir::isa<RealType>(c.getLhs().getType())));
    return true;
  }
  if (mlir::isa<NamesAtOp>(op)) {
    Type e = sortOf(op->getResult(0).getType());
    if (!e)
      return false;
    out.push_back(create<mlir::smt::ArraySelectOp>(e, in[0], in[1]));
    return true;
  }
  // Some name is unused, as only finitely many are used.
  if (mlir::isa<NamesFreshOp>(op)) {
    Value name = declare(intType(), "", false);
    Value used = create<mlir::smt::ArraySelectOp>(boolType(), in[0], name);
    assume(create<mlir::smt::NotOp>(used));
    out.push_back(name);
    return true;
  }
  if (mlir::isa<NamesPutOp>(op)) {
    out.push_back(
        create<mlir::smt::ArrayStoreOp>(in[0].getType(), in[0], in[1], in[2]));
    return true;
  }
  if (mlir::isa<NamesFillOp>(op)) {
    Type t = sortOf(op->getResult(0).getType());
    if (!t)
      return false;
    out.push_back(create<mlir::smt::ArrayBroadcastOp>(t, in[0]));
    return true;
  }
  if (auto c = mlir::dyn_cast<ExactConvertOp>(op)) {
    if (auto ft = mlir::dyn_cast<mlir::FloatType>(c.getInput().getType())) {
      out.push_back(floatToReal(in[0], ft.getWidth()));
      return true;
    }
    Value x = in[0];
    // In code, a load assumes its element's range (verifyOp). In a spec
    // function's body, an element made exact is read through its range:
    // the same value for any buffer a program can hold, and the solver
    // learns that an element of a [u32] is not negative. Only here, where
    // the bit-vector meets the integers, so other proofs pay nothing.
    if (auto it = mlir::dyn_cast<IntType>(c.getInput().getType()))
      if (&arrays != &arrays_ && c.getInput().getDefiningOp<LoadOp>())
        x = ite(inRange(x, it), x, bv(it.getLo()));
    if (mlir::isa<IntType>(c.getInput().getType()))
      x = bvToInt(x);
    if (mlir::isa<RealType>(c.getType()))
      x = toReal(x);
    out.push_back(x);
    return true;
  }
  if (mlir::isa<ToIndexOp, FromIndexOp>(op)) {
    out.push_back(in[0]);
    return true;
  }
  // Where a buffer starts, for a contract that says so and for what the
  // library's `address` gives (ADR 0147). Other addresses are unknown.
  if (auto a = mlir::dyn_cast<AddressOp>(op); a && a->hasAttr("pia.bytes")) {
    Value at = startOf(a.getSlice(), views);
    if (at)
      out.push_back(at);
    return at != Value();
  }
  // `moved xs.[i]` (#1227): the slot's state, which the walk makes when
  // it is first asked for.
  if (auto m = mlir::dyn_cast<MovedOp>(op)) {
    Value root = rootOf(m.getBuffer());
    Value at = elementIndex(m.getBuffer(), in[1], views);
    Value held = inner ? inner->lookup(root) : Value();
    // The function's own buffer: its state is made when first asked
    // for, inside a quantifier of a contract too (#1141).
    if (!held && (&arrays == &arrays_ ||
                  (root.getParentRegion() &&
                   fn_->isAncestor(root.getParentRegion()->getParentOp()))))
      held = heldOf(root);
    if (!held)
      held = innerLengths_.lookup(root);
    if (!held || !at)
      return false;
    out.push_back(eq(create<mlir::smt::ArraySelectOp>(held, at), bv(0)));
    return true;
  }
  if (auto l = mlir::dyn_cast<LenOp>(op)) {
    Value len = lengths.lookup(l.getBuffer());
    // `len (old xs)`: a slice keeps its length.
    if (!len)
      if (auto o = l.getBuffer().getDefiningOp<contract::OldOp>()) {
        len = lengths.lookup(o.getValue());
        if (!len)
          len = lengths_.lookup(o.getValue());
      }
    if (!len)
      return false;
    out.push_back(len);
    return true;
  }
  if (auto ld = mlir::dyn_cast<LoadOp>(op)) {
    // A slice with an array of its own, a callee's `result` (#1287), is
    // indexed from its own start.
    auto placeIn = [&](Value buffer) -> std::pair<Value, Value> {
      if (buffer.getDefiningOp<SliceOp>() &&
          anchoredBuffer(buffer, arrays) == buffer)
        return {buffer, in[1]};
      return {rootOf(buffer), elementIndex(buffer, in[1], views)};
    };
    auto heldLengths = [&](Value from) {
      Value lens = inner ? inner->lookup(from) : Value();
      return lens ? lens : innerLengths_.lookup(from);
    };
    Value root, at;
    std::tie(root, at) = placeIn(ld.getBuffer());
    Value arr = arrays.lookup(root);
    Type sort = sortOf(ld.getType());
    if (!arr || !at || !sort)
      return false;
    // An element of a buffer of slices is a slice: its contents and its
    // length come from the buffer's (ADR 0048).
    if (mlir::isa<SliceType>(ld.getType())) {
      Value lens = heldLengths(root);
      if (!lens)
        return false;
      // Fields of one buffer of records are as long as the first (#2213).
      Value lenAt = at;
      if (Value like = ld.getAsLongAs()) {
        auto [first, there] = placeIn(like);
        if (Value held = heldLengths(first); held && there) {
          lens = held;
          lenAt = there;
        }
      }
      throughBoundView(arr, at);
      throughBoundView(lens, lenAt);
      arrays[ld.getResult()] = selectElement(sort, arr, at);
      Value len = create<mlir::smt::ArraySelectOp>(bvType(), lens, lenAt);
      lengths[ld.getResult()] = len;
      if (&arrays == &arrays_) {
        // A slice the element only shares is never written through, and
        // is not the element: it keeps what it views when the buffer's
        // element is replaced (#1715).
        if (!ld->hasAttr("pia.shared")) {
          parent_[ld.getResult()] = {root, at};
          children_[root].push_back(ld.getResult());
        }
        // An element is a slice, whose length is an index, 0 to the
        // usize max: the element lengths array does not say so itself
        // (#962). Only on the walk, where `at` names no bound variable,
        // and only for an element something reads. The upper bound is
        // what `o + 8 <= len d.[s]` needs to show `o + 8` fits (#1155).
        if (!ld.getResult().use_empty())
          assertTerm(inRange(len, indexRange()));
      }
      out.push_back(bv(0)); // a placeholder: buffers are not terms
      return true;
    }
    throughBoundView(arr, at);
    // An element of a buffer of fixed arrays is an array, a value: its
    // contents are the buffer's at that index, and its length its type's.
    if (auto a = mlir::dyn_cast<ArrayType>(ld.getType())) {
      arrays[ld.getResult()] = create<mlir::smt::ArraySelectOp>(sort, arr, at);
      lengths[ld.getResult()] = bv(static_cast<int64_t>(a.getLength()));
      out.push_back(bv(0)); // a placeholder: buffers are not terms
      return true;
    }
    if (trackSteps_)
      noteElements(arr, ld.getType());
    Value x = create<mlir::smt::ArraySelectOp>(sort, arr, at);
    // An axiom's buffer is any SMT array, but its model proved it only
    // of buffers a program can hold, whose elements are in range: the
    // axiom reads each element through its range, as a spec function's
    // body does, so an array that holds one out of range satisfies it as
    // the in-range buffer it reads as.
    if (auto it = mlir::dyn_cast<IntType>(ld.getType());
        it && axiomArrays_.contains(arr))
      x = ite(inRange(x, it), x, bv(it.getLo()));
    if (auto it = mlir::dyn_cast<IntType>(ld.getType());
        it && clampLoads_ && quantifierDepth_ == clampDepth_ &&
        &arrays != &arrays_)
      loadRanges_.push_back(inRange(x, it));
    if (auto it = mlir::dyn_cast<IntType>(ld.getType());
        it && bodyLoadBlock_ && b_.getInsertionBlock() == bodyLoadBlock_ &&
        (!afterIteration_ || feedsCall(ld)))
      if (Value r = elementRange(ld, x, it))
        bodyLoadRanges_.push_back(r);
    // An element that the buffer has is a value of its recursive type.
    if (auto rt = mlir::dyn_cast<RecType>(ld.getType());
        rt && bodyLoadBlock_ && b_.getInsertionBlock() == bodyLoadBlock_ &&
        recQuantified(rt)) {
      using P = mlir::smt::BVCmpPredicate;
      Value fact = recFact(ld.getResult(), x);
      Value len = lengths.lookup(ld.getBuffer());
      if (auto o = ld.getBuffer().getDefiningOp<contract::OldOp>(); o && !len)
        len = lengths_.lookup(o.getValue());
      if (fact && len)
        bodyLoadRanges_.push_back(implies(
            andOf(cmp(P::sge, in[1], bv(0)), cmp(P::slt, in[1], len)), fact));
    }
    out.push_back(x);
    return true;
  }
  // An empty slice: no element can be read or written.
  if (auto e = mlir::dyn_cast<EmptyOp>(op)) {
    Type sort = sortOf(e.getType());
    if (!sort)
      return false;
    arrays[e.getResult()] = declare(sort, "", false);
    lengths[e.getResult()] = bv(0);
    out.push_back(bv(0)); // a placeholder: buffers are not terms
    return true;
  }
  // What it means for the proof is its `havoc_others`.
  if (mlir::isa<ShareOp>(op))
    return true;
  // `unsafe view addr n`: foreign memory, trusted to be there and to
  // overlap no other buffer; its contents are unknown.
  if (auto v = mlir::dyn_cast<ViewOp>(op)) {
    Type sort = sortOf(v.getType());
    if (!sort || !in[1])
      return false;
    // A cast view of bytes reads its type's face from the view's first
    // byte (ADR 0130): only a non-empty view, which the cast's run-time
    // check gives only on aligned bytes, has elements to read.
    if (Value key = faceKey(v.getResult())) {
      const Face &f = faces_[key];
      Value src = castSource(v.getResult());
      Value off = elementIndex(src, bv(0), views);
      if (!off)
        return false;
      if (cur_)
        if (auto a = cur_->alias.find(rootBuf(src)); a != cur_->alias.end())
          off = bvBin("add", a->second.second, off);
      if (!arrays.count(key))
        arrays[key] =
            &arrays == &arrays_ ? newFace(key, sort) : faceArray(key, sort);
      views[v.getResult()] = off;
      // The run-time check gives every element on aligned bytes and none
      // on others, so two casts of the same bytes have the same length.
      Value got = in[1];
      if (f.size > 1)
        got = ite(eq(bvBin("and", bvBin("add", alignOf(f.bytes), off),
                           bv(f.size - 1)),
                     bv(0)),
                  in[1], bv(0));
      lengths[v.getResult()] = got;
      // A cast holds nothing live: every element comes out moved out of
      // its slot (#1141). A face is of integers or floats, which are
      // copied, so its slot states are ghost state, and a new cast may
      // start them afresh. Those of an `unsafe view` are not known.
      if (&arrays == &arrays_)
        innerLengths_[key] = v->hasAttr("pia.unsafe")
                                 ? declare(emptyLengths().getType(), "", false)
                                 : emptyLengths();
      out.push_back(bv(0)); // a placeholder: buffers are not terms
      return true;
    }
    if (&arrays == &arrays_)
      probePlace(v, in[0], in[1]);
    arrays[v.getResult()] = declare(sort, "", false);
    lengths[v.getResult()] = in[1];
    // A foreign `@length(n)` result: `n` elements, or none when C failed.
    // So is `cast b` (pia.align): bytes not aligned for its elements.
    // A cast from elements at least as large is always aligned.
    if (v->hasAttr("pia.may_fail") ||
        (v->hasAttr("pia.align") && !v->hasAttr("pia.aligned"))) {
      Value got = declare(bvType(), "", false);
      assertTerm(orOf(eq(got, in[1]), eq(got, bv(0))));
      lengths[v.getResult()] = got;
    }
    // A cast to a buffer of leases fills it: every element's slice is
    // empty, so it owns nothing (ADR 0116, step 1).
    if (holdsSlices(v.getType()) && v->hasAttr("pia.fill"))
      innerLengths_[v.getResult()] = emptyLengths();
    // A cast holds nothing live: its slots start moved out (#1141).
    else if (&arrays == &arrays_ &&
             (v->hasAttr("pia.fill") || v->hasAttr("pia.align")))
      innerLengths_[v.getResult()] = emptyLengths();
    out.push_back(bv(0)); // a placeholder: buffers are not terms
    return true;
  }
  // `unsafe loan b`: as long as `b`, and what it holds is anyone's.
  if (auto v = mlir::dyn_cast<LoanOp>(op)) {
    Type sort = sortOf(v.getType());
    Value len = lengths.lookup(v.getBuffer());
    if (!sort || !len)
      return false;
    arrays[v.getResult()] = declare(sort, "", false);
    lengths[v.getResult()] = len;
    out.push_back(bv(0)); // a placeholder: buffers are not terms
    return true;
  }
  // A `with_arena`'s memory: a new array, every element zero.
  if (auto r = mlir::dyn_cast<RegionOp>(op)) {
    auto sort =
        mlir::dyn_cast_or_null<mlir::smt::ArrayType>(sortOf(r.getType()));
    if (!sort)
      return false;
    // A literal of a type with no zero, whose elements are all stored before
    // anything reads one, says nothing of any other (#2477): zeros would
    // contradict the type.
    Type element = r.getType().getElementType();
    while (auto a = mlir::dyn_cast<ArrayType>(element))
      element = a.getElementType();
    auto it = mlir::dyn_cast<IntType>(element);
    if (it && (it.getLo().isStrictlyPositive() || it.getHi().isNegative()))
      arrays[r.getResult()] = declare(sort, "", false);
    else
      arrays[r.getResult()] = create<mlir::smt::ArrayBroadcastOp>(
          sort, zeroOf(sort.getRangeType()));
    lengths[r.getResult()] = bv(static_cast<int64_t>(r.getType().getLength()));
    // Its elements are zero, so each slice in them is empty: without
    // lengths, a store into it would forget the slice it stores.
    if (holdsSlices(r.getType()))
      innerLengths_[r.getResult()] = emptyLengths();
    out.push_back(bv(0)); // a placeholder: buffers are not terms
    return true;
  }
  // Constant data: an array of its values, all known.
  if (auto k = mlir::dyn_cast<ConstArrayOp>(op)) {
    auto sort =
        mlir::dyn_cast_or_null<mlir::smt::ArrayType>(sortOf(k.getType()));
    if (!sort)
      return false;
    Value first;
    if (!k.getValues().empty())
      first = bv(mlir::cast<mlir::IntegerAttr>(k.getValues()[0]).getValue());
    Value arr = create<mlir::smt::ArrayBroadcastOp>(
        sort, fillOf(k.getType().getElementType(), first));
    for (auto [i, v] : llvm::enumerate(k.getValues()))
      arr = create<mlir::smt::ArrayStoreOp>(
          sort, arr, bv(static_cast<int64_t>(i)),
          bv(mlir::cast<mlir::IntegerAttr>(v).getValue()));
    arrays[k.getResult()] = arr;
    lengths[k.getResult()] = bv(static_cast<int64_t>(k.getType().getLength()));
    out.push_back(bv(0)); // a placeholder: buffers are not terms
    return true;
  }
  // Embedded binary blob (ADR 0070): exact constant length, opaque u8
  // contents. Every use of the same symbol shares one top-level SMT array
  // so repeated reads at equal indices are equal, with zero per-byte axioms.
  if (auto emb = mlir::dyn_cast<EmbedOp>(op)) {
    Type sort = sortOf(emb.getType());
    if (!sort)
      return false;
    llvm::StringRef sym = emb.getSymbol();
    auto it = embedArrays_.find(sym);
    Value arr;
    if (it != embedArrays_.end()) {
      arr = it->second;
    } else {
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointToStart(solverBlock_);
      arr = declare(sort, "", false);
      embedArrays_[sym] = arr;
    }
    arrays[emb.getResult()] = arr;
    lengths[emb.getResult()] = bv(emb.getLength());
    out.push_back(bv(0)); // a placeholder: buffers are not terms
    return true;
  }
  // State made of atomic cells: only the atomic ops read one, and each read
  // is a fresh value, so nothing but their number is known.
  if (auto cells = mlir::dyn_cast<CellsOp>(op)) {
    Type sort = sortOf(cells.getType());
    if (!sort)
      return false;
    arrays[cells.getResult()] = declare(sort, "", false);
    lengths[cells.getResult()] = bv(cells.getCount());
    out.push_back(bv(0)); // a placeholder: buffers are not terms
    return true;
  }
  // Module state (ADR 0120): an entry wrapper's state is whatever the
  // last call into the module left, an unknown array of one element,
  // which the wrapper then assumes meets the state's invariant.
  if (auto st = mlir::dyn_cast<StateOp>(op)) {
    auto sort =
        mlir::dyn_cast_or_null<mlir::smt::ArrayType>(sortOf(st.getType()));
    if (!sort)
      return false;
    arrays[st.getResult()] = declare(sort, "", false);
    lengths[st.getResult()] = bv(1);
    // A state that holds slices, such as a record of them, holds what
    // lengths the last call left too (#1254).
    if (holdsSlices(st.getType()))
      innerLengths_[st.getResult()] = declare(
          mlir::smt::ArrayType::get(ctx_, bvType(), bvType()), "", false);
    out.push_back(bv(0)); // a placeholder: buffers are not terms
    return true;
  }
  // A slice is its buffer's storage from an offset: its length and that
  // offset are tracked, and its elements are read and written in the
  // root buffer. The result term is a placeholder; buffers are not terms.
  if (auto sl = mlir::dyn_cast<SliceOp>(op)) {
    Value lo = in[1], hi = in[2];
    if (!lo || !hi)
      return false;
    Value base =
        sl.getBuffer().getDefiningOp<SliceOp>() && arrays.lookup(sl.getBuffer())
            ? lo
            : elementIndex(sl.getBuffer(), lo, views);
    if (!base)
      return false;
    views[sl.getResult()] = base;
    lengths[sl.getResult()] = bvBin("sub", hi, lo);
    out.push_back(lo);
    return true;
  }
  if (Value r = floatSemantics(op, in)) {
    out.push_back(r);
    return true;
  }
  if (auto c = mlir::dyn_cast<mlir::arith::ConstantOp>(op)) {
    if (auto b = mlir::dyn_cast<mlir::BoolAttr>(c.getValue())) {
      out.push_back(boolConst(b.getValue()));
      return true;
    }
    if (auto i = mlir::dyn_cast<mlir::IntegerAttr>(c.getValue())) {
      if (i.getType().isInteger(1)) {
        out.push_back(boolConst(i.getValue().getBoolValue()));
        return true;
      }
      if (mlir::isa<mlir::IndexType>(i.getType())) {
        out.push_back(bv(i.getValue()));
        return true;
      }
    }
    return false;
  }
  if (op->getNumResults() == 1 && op->getResult(0).getType().isInteger(1)) {
    if (mlir::isa<mlir::arith::AndIOp>(op)) {
      out.push_back(andOf(in[0], in[1]));
      return true;
    }
    if (mlir::isa<mlir::arith::OrIOp>(op)) {
      out.push_back(orOf(in[0], in[1]));
      return true;
    }
    if (mlir::isa<mlir::arith::XOrIOp>(op)) {
      out.push_back(notOf(eq(in[0], in[1])));
      return true;
    }
    if (auto c = mlir::dyn_cast<mlir::arith::CmpIOp>(op)) {
      if (!c.getLhs().getType().isInteger(1))
        return false;
      if (c.getPredicate() == mlir::arith::CmpIPredicate::eq) {
        out.push_back(eq(in[0], in[1]));
        return true;
      }
      if (c.getPredicate() == mlir::arith::CmpIPredicate::ne) {
        out.push_back(notOf(eq(in[0], in[1])));
        return true;
      }
    }
  }
  return false;
}

} // namespace pia::verify
