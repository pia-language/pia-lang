// Encoder's methods for floats, as bits and as reals.
#include "verify/Encoder.h"

namespace pia::verify {

// The value semantics shared by the forward walk and demand encoding.
// Returns false for ops it does not model.
// f32 and f64 (M11) before ADR 0038's encoding: a float is its bit
// pattern, so a literal is exact and negation, which flips the sign bit,
// is too. IEEE equality and order are exact on the bits (floatOrder).
// Arithmetic and the conversion from an integer are uninterpreted
// functions of the bits: the same operands give the same result, as IEEE
// 754 promises, and nothing else is known, so a goal that needs their
// values fails rather than being proved wrongly. `to_bits` and
// `from_bits` are the bits themselves.
Value Encoder::floatSemantics(Operation *op, llvm::ArrayRef<Value> in) {
  Value r = floatBits(op, in);
  if (r && mlir::isa<mlir::smt::BitVectorType>(r.getType()))
    floatFacts(op, in, r);
  return r;
}

Value Encoder::floatBits(Operation *op, llvm::ArrayRef<Value> in) {
  bool device = deviceOp(op);
  auto name = [device](Type t, llvm::StringRef what) {
    return ((t.isF32() ? "f32." : "f64.") + llvm::Twine(device ? "gpu." : "") +
            what)
        .str();
  };
  if (auto c = mlir::dyn_cast<mlir::arith::ConstantOp>(op)) {
    auto f = mlir::dyn_cast<mlir::FloatAttr>(c.getValue());
    if (!f)
      return Value();
    return bvConst(f.getValue().bitcastToAPInt());
  }
  if (mlir::isa<mlir::arith::NegFOp>(op)) {
    unsigned w = op->getResult(0).getType().getIntOrFloatBitWidth();
    Type t = mlir::smt::BitVectorType::get(ctx_, w);
    // The device may flush a subnormal as it negates it.
    if (device)
      return apply(name(op->getResult(0).getType(), "neg"), {in[0]},
                   sortOf(op->getResult(0).getType()));
    Value sign = bvConst(APInt::getSignMask(w));
    return create<mlir::smt::BVXOrOp>(t, in[0], sign);
  }
  if (mlir::isa<mlir::arith::AddFOp, mlir::arith::SubFOp, mlir::arith::MulFOp,
                mlir::arith::DivFOp>(op)) {
    Type t = op->getResult(0).getType();
    llvm::StringRef what = mlir::isa<mlir::arith::AddFOp>(op)   ? "add"
                           : mlir::isa<mlir::arith::SubFOp>(op) ? "sub"
                           : mlir::isa<mlir::arith::MulFOp>(op) ? "mul"
                                                                : "div";
    // Under `@fp(reassoc)` or `@fp(contract)` (ADR 0012) codegen may
    // reorder this operation with its neighbours or fuse it into an FMA,
    // so the same operands need not give the same bits as the strict
    // operation a contract names: the result is any value of its type
    // until ADR 0038's error encoding bounds it.
    if (licensed(op))
      return declare(sortOf(t), "", false);
    return apply(name(t, what), {in[0], in[1]}, sortOf(t));
  }
  if (auto c = mlir::dyn_cast<mlir::arith::CmpFOp>(op)) {
    using P = mlir::arith::CmpFPredicate;
    using B = mlir::smt::BVCmpPredicate;
    if (device)
      return deviceOrder(c.getPredicate(), in[0], in[1]);
    switch (c.getPredicate()) {
    case P::OEQ:
      return floatOrder(std::nullopt, in[0], in[1]);
    case P::UNE:
      return notOf(floatOrder(std::nullopt, in[0], in[1]));
    case P::OLT:
      return floatOrder(B::slt, in[0], in[1]);
    case P::OLE:
      return floatOrder(B::sle, in[0], in[1]);
    case P::OGT:
      return floatOrder(B::slt, in[1], in[0]);
    case P::OGE:
      return floatOrder(B::sle, in[1], in[0]);
    default:
      return Value();
    }
  }
  // Widening is exact and narrowing rounds, but neither is modelled yet.
  if (mlir::isa<mlir::arith::ExtFOp, mlir::arith::TruncFOp>(op)) {
    Type t = op->getResult(0).getType();
    return apply(name(t, t.isF32() ? "of_f64" : "of_f32"), {in[0]}, sortOf(t));
  }
  if (mlir::isa<IntToFloatOp>(op)) {
    Type t = op->getResult(0).getType();
    return apply(name(t, "of_int"), {in[0]}, sortOf(t));
  }
  // The truncation is one function of the float, whatever the target;
  // its goal proved it lies in the target's range, which is assumed here
  // by reading any other value as the range's low end.
  if (auto c = mlir::dyn_cast<FloatToIntOp>(op)) {
    Type ft = c.getInput().getType();
    Value r = apply(name(ft, "trunc"), {in[0]}, bvType());
    return ite(inRange(r, c.getType()), r, bv(c.getType().getLo()));
  }
  // An unsigned integer of the float's width, held at the encoding's.
  if (mlir::isa<ToBitsOp>(op)) {
    unsigned w = op->getOperand(0).getType().getIntOrFloatBitWidth();
    Value zeros = bvConst(APInt(width_ - w, 0));
    return create<mlir::smt::ConcatOp>(zeros, in[0]);
  }
  if (mlir::isa<FromBitsOp>(op)) {
    unsigned w = op->getResult(0).getType().getIntOrFloatBitWidth();
    return create<mlir::smt::ExtractOp>(mlir::smt::BitVectorType::get(ctx_, w),
                                        0u, in[0]);
  }
  return Value();
}

// IEEE 754 order on bits. A NaN, whose exponent is all ones and whose
// fraction is not zero, is unordered. Every other float has a key, its
// magnitude with the sign of the float, and the floats are ordered as
// their keys are as signed integers: -0.0 and 0.0 both have key 0, and
// the infinities are the keys past the largest finite magnitude. With
// `p` empty, IEEE equality.
Value Encoder::floatOrder(std::optional<mlir::smt::BVCmpPredicate> p, Value a,
                          Value c) {
  unsigned w = mlir::cast<mlir::smt::BitVectorType>(a.getType()).getWidth();
  Value ordered = andOf(notOf(floatNaN(a, w)), notOf(floatNaN(c, w)));
  Value ka = floatKey(a, w), kc = floatKey(c, w);
  Value keys = p ? cmp(*p, ka, kc) : eq(ka, kc);
  // On finite floats, IEEE order is the order of their real values.
  if (floatReals_) {
    using B = mlir::smt::BVCmpPredicate;
    Value ra = floatToReal(a, w), rc = floatToReal(c, w);
    Value reals = !p             ? eq(ra, rc)
                  : *p == B::slt ? realLt(ra, rc)
                                 : realLe(ra, rc);
    define(
        implies(andOf(floatFinite(a, w), floatFinite(c, w)), eq(keys, reals)));
  }
  return andOf(ordered, keys);
}

// A comparison that may run on the GPU, which may read a subnormal
// operand as zero: a function of the bits that agrees with the order of
// the real values wherever they are at least two smallest normals
// apart, and is not known closer than that.
Value Encoder::deviceOrder(mlir::arith::CmpFPredicate pred, Value a, Value c) {
  using P = mlir::arith::CmpFPredicate;
  unsigned w = mlir::cast<mlir::smt::BitVectorType>(a.getType()).getWidth();
  const char *what;
  switch (pred) {
  case P::OEQ:
    what = "eq";
    break;
  case P::UNE:
    return notOf(deviceOrder(P::OEQ, a, c));
  case P::OLT:
    what = "lt";
    break;
  case P::OLE:
    what = "le";
    break;
  case P::OGT:
    return deviceOrder(P::OLT, c, a);
  case P::OGE:
    return deviceOrder(P::OLE, c, a);
  default:
    return Value();
  }
  Value r = apply((w == 32 ? "f32.gpu." : "f64.gpu.") + std::string(what),
                  {a, c}, boolType());
  if (!floatReals_)
    return r;
  Value ra = floatToReal(a, w), rc = floatToReal(c, w);
  Value gap = realMul(realConst("2"), floatNormal(w));
  Value pre = andOf(floatFinite(a, w), floatFinite(c, w));
  if (pred == P::OEQ) {
    define(implies(andOf(pre, r), realLt(realAbs(realSub(ra, rc)), gap)));
    return r;
  }
  define(implies(andOf(pre, r), realLt(ra, realAdd(rc, gap))));
  define(implies(andOf(pre, realLe(realAdd(ra, gap), rc)), r));
  return r;
}

Value Encoder::floatMagnitude(Value x, unsigned w) {
  Type t = mlir::smt::BitVectorType::get(ctx_, w);
  Value mask = bvConst(APInt::getSignedMaxValue(w));
  return create<mlir::smt::BVAndOp>(t, x, mask);
}

Value Encoder::floatNaN(Value x, unsigned w) {
  APInt inf =
      w == 32 ? APInt(32, 0x7f800000u) : APInt(64, 0x7ff0000000000000ull);
  return cmp(mlir::smt::BVCmpPredicate::ugt, floatMagnitude(x, w),
             bvConst(inf));
}

Value Encoder::floatKey(Value x, unsigned w) {
  Type t = mlir::smt::BitVectorType::get(ctx_, w);
  Value mag = floatMagnitude(x, w);
  Value sign = bvConst(APInt::getSignMask(w));
  return ite(cmp(mlir::smt::BVCmpPredicate::uge, x, sign),
             create<mlir::smt::BVNegOp>(t, mag), mag);
}

// The goal of `i32 x` for a float x: not NaN, and lo - 1 < x < hi + 1 for
// the target's range [lo, hi], so that truncation lands in it. Each bound
// is a float: the nearest one inside the open interval when lo - 1 or
// hi + 1 is not a float itself, compared inclusively, and the bound
// itself, compared strictly, when it is.
Value Encoder::floatFits(Value x, Type ft, IntType rt) {
  const llvm::fltSemantics &sem =
      mlir::cast<mlir::FloatType>(ft).getFloatSemantics();
  APInt lo = bound(rt.getLo(), kRangeBits) - 1;
  APInt hi = bound(rt.getHi(), kRangeBits) + 1;
  llvm::APFloat flo(sem), fhi(sem);
  bool loExact = flo.convertFromAPInt(lo, /*IsSigned=*/true,
                                      llvm::APFloat::rmTowardPositive) ==
                 llvm::APFloat::opOK;
  bool hiExact = fhi.convertFromAPInt(hi, /*IsSigned=*/true,
                                      llvm::APFloat::rmTowardNegative) ==
                 llvm::APFloat::opOK;
  using B = mlir::smt::BVCmpPredicate;
  // IEEE order, which with floats as reals is also real order, so a
  // bound on `to_real x` proves the goal.
  Value kl = bvConst(flo.bitcastToAPInt());
  Value kh = bvConst(fhi.bitcastToAPInt());
  Value above = floatOrder(loExact ? B::slt : B::sle, kl, x);
  Value below = floatOrder(hiExact ? B::slt : B::sle, x, kh);
  return andOf(above, below);
}

// The rational a finite float's bits stand for, as `n` or `n/d`, or
// nothing for an infinity or NaN.
std::optional<std::string> Encoder::floatRational(const APInt &bits) {
  unsigned w = bits.getBitWidth();
  unsigned p = floatPrecision(w);
  unsigned expBits = w - p;
  APInt frac = bits.extractBits(p - 1, 0).zext(w + 1100);
  uint64_t e = bits.extractBits(expBits, p - 1).getZExtValue();
  bool negative = bits.isSignBitSet();
  if (e == (1u << expBits) - 1)
    return std::nullopt;
  // value = m * 2^k
  APInt m = frac;
  int64_t k = 1 - int64_t(floatBias(w)) - int64_t(p - 1);
  if (e != 0) {
    m.setBit(p - 1);
    k = int64_t(e) - int64_t(floatBias(w)) - int64_t(p - 1);
  }
  std::string sign = negative && !m.isZero() ? "-" : "";
  if (m.isZero())
    return std::string("0");
  if (k >= 0)
    return sign + llvm::toString(m.shl(unsigned(k)), 10, false);
  unsigned z = std::min<unsigned>(m.countr_zero(), unsigned(-k));
  m.lshrInPlace(z);
  k += z;
  if (k == 0)
    return sign + llvm::toString(m, 10, false);
  APInt d = APInt::getOneBitSet(m.getBitWidth(), unsigned(-k));
  return cat(sign, llvm::toString(m, 10, false), "/",
             llvm::toString(d, 10, false));
}

Value Encoder::realConst(llvm::StringRef text) {
  if (text.consume_front("-"))
    return realSub(realConst("0"), realConst(text));
  return exactConst(text, /*real=*/true);
}

Value Encoder::realAbs(Value x) {
  Value zero = realConst("0");
  return ite(realLe(zero, x), x, realSub(zero, x));
}

// The unit roundoff 2^-p, half the smallest subnormal 2^-(bias + p - 1),
// and the largest finite magnitude, of a float width (`eps`, `tiny`).
Value Encoder::floatEps(unsigned w) {
  return realConst(
      (cat("1/", llvm::toString(APInt::getOneBitSet(64, floatPrecision(w)), 10,
                                false))));
}

Value Encoder::floatTiny(unsigned w) {
  unsigned k = floatBias(w) + floatPrecision(w) - 1;
  return realConst(
      cat("1/", llvm::toString(APInt::getOneBitSet(k + 1, k), 10, false)));
}

// The smallest normal magnitude, 2^(1 - bias): below it the GPU may
// read a value as zero (deviceOp).
Value Encoder::floatNormal(unsigned w) {
  unsigned k = floatBias(w) - 1;
  return realConst(
      cat("1/", llvm::toString(APInt::getOneBitSet(k + 1, k), 10, false)));
}

// And to a product of `a` and `c`: a flushed operand moves it by up to
// the other's magnitude times a smallest normal.
Value Encoder::deviceProductSlack(Value a, Value c, unsigned w) {
  return realMul(floatNormal(w),
                 realAdd(realAdd(realAbs(a), realAbs(c)), realConst("2")));
}

Value Encoder::floatMax(unsigned w) {
  APInt bits =
      w == 32 ? APInt(32, 0x7f7fffffu) : APInt(64, 0x7fefffffffffffffull);
  return realConst(*floatRational(bits));
}

// The least magnitude that rounds to an infinity, the largest finite
// magnitude plus half its ulp: 2^128 - 2^103 for f32, 2^1024 - 2^970 for
// f64. An exact result below it is finite.
Value Encoder::floatOverflow(unsigned w) {
  unsigned p = floatPrecision(w);
  unsigned shift = floatBias(w) - p;            // 103, 970
  APInt m = APInt::getLowBitsSet(p + 2, p + 1); // 2^(p+1) - 1
  return realConst(llvm::toString(m.zext(p + 2 + shift).shl(shift), 10, false));
}

Value Encoder::floatFinite(Value x, unsigned w) {
  Type t = mlir::smt::BitVectorType::get(ctx_, w);
  Value mask = bvConst(w == 32 ? APInt(32, 0x7f800000u)
                               : APInt(64, 0x7ff0000000000000ull));
  return notOf(eq(create<mlir::smt::BVAndOp>(t, x, mask), mask));
}

// `to_real x` of float bits `x` of width `w`.
Value Encoder::floatToReal(Value x, unsigned w) {
  if (quantifierDepth_ == 0)
    if (Value r = floatReal_.lookup(x))
      return r;
  Value r;
  if (auto c = x.getDefiningOp<mlir::smt::BVConstantOp>()) {
    if (std::optional<std::string> q = floatRational(c.getValue().getValue()))
      r = realConst(*q);
  } else if (auto i = x.getDefiningOp<mlir::smt::IteOp>()) {
    // A float chosen by a branch, `if v > 1.0 then 1.0 else v`, has the
    // value of the float chosen, so a constant arm keeps its value.
    r = ite(i.getCond(), floatToReal(i.getThenValue(), w),
            floatToReal(i.getElseValue(), w));
  } else if (auto n = x.getDefiningOp<mlir::smt::BVXOrOp>()) {
    // Negation flips the sign bit (floatSemantics), and is exact.
    auto k = n->getOperand(1).getDefiningOp<mlir::smt::BVConstantOp>();
    if (k && k.getValue().getValue().isSignMask())
      r = realSub(realConst("0"), floatToReal(n->getOperand(0), w));
  }
  if (!r) {
    r = apply(w == 32 ? "f32.to_real" : "f64.to_real", {x}, realType());
    using B = mlir::smt::BVCmpPredicate;
    Value zero = realConst("0");
    Value key = floatKey(x, w);
    Value kzero = bvConst(APInt(w, 0));
    Value max = floatMax(w);
    Value facts = andOf(realLe(realSub(zero, max), r), realLe(r, max));
    facts = andOf(facts, eq(cmp(B::slt, key, kzero), realLt(r, zero)));
    facts = andOf(facts, eq(eq(key, kzero), eq(r, zero)));
    define(implies(floatFinite(x, w), facts));
  }
  if (quantifierDepth_ == 0)
    floatReal_[x] = r;
  return r;
}

// The value of a float made from bits (`from_bits u`) whose fraction is
// zero: a power of two, by its exponent field, so that code which builds
// 2^k from its exponent can prove what it built (#650). One fact per
// normal exponent, each a constant; other floats from bits keep the
// uninterpreted value with floatToReal's range facts.
void Encoder::powerOfTwoFacts(Value x, unsigned w) {
  if (quantifierDepth_ != 0)
    return;
  unsigned p = floatPrecision(w);
  unsigned eb = w - p;
  auto bvT = [&](unsigned n) { return mlir::smt::BitVectorType::get(ctx_, n); };
  auto bvC = [&](unsigned n, uint64_t v) { return bvConst(APInt(n, v)); };
  Value rv = floatToReal(x, w);
  Value frac = create<mlir::smt::ExtractOp>(bvT(p - 1), 0u, x);
  Value expo = create<mlir::smt::ExtractOp>(bvT(eb), p - 1, x);
  Value sign = create<mlir::smt::ExtractOp>(bvT(1), w - 1, x);
  Value fracZero = eq(frac, bvC(p - 1, 0));
  Value negative = eq(sign, bvC(1, 1));
  Value zero = realConst("0");
  // 2^(E - bias) for a normal exponent field E: start from 2^-bias and
  // multiply by 2^(2^i) for each set bit i. Each step is a fresh real,
  // a constant times the last one, so the facts stay linear, and there
  // are eb of them rather than one per exponent.
  Value maxExp = bvC(eb, (uint64_t(1) << eb) - 1);
  Value normal = andOf(notOf(eq(expo, bvC(eb, 0))), notOf(eq(expo, maxExp)));
  auto pow2 = [](unsigned k) {
    return llvm::toString(APInt::getOneBitSet(k + 1, k), 10, false);
  };
  Value v = realConst(cat("1/", pow2(floatBias(w))));
  for (unsigned i = 0; i < eb; ++i) {
    Value bit = create<mlir::smt::ExtractOp>(bvT(1), i, expo);
    std::string q = pow2(1u << i);
    // Named pia_pow2_*, so canIntBlast can keep the goal off
    // int-blasting.
    Value next = create<mlir::smt::DeclareFunOp>(
        realType(), b_.getStringAttr(cat("pia_pow2_", nextName_++)));
    define(eq(next, ite(eq(bit, bvC(1, 1)), realMul(realConst(q), v), v)));
    v = next;
  }
  define(implies(andOf(fracZero, normal),
                 eq(rv, ite(negative, realSub(zero, v), v))));
}

// A correctly rounded result `r` of the exact real `e`, given `pre`,
// which says the operands are finite: within the error bound when `r`
// is finite, and finite when `|e|` is below the overflow threshold.
// On the device (deviceOp), `slack` is the absolute error in place of
// `tiny t`, and the operands it flushed may have moved the exact result
// by two smallest normals before it was rounded.
void Encoder::roundingFacts(Value pre, Value e, Value r, unsigned w,
                            bool subnormal, Value slack) {
  Value err = realMul(floatEps(w), realAbs(e));
  if (slack)
    err = realAdd(err, slack);
  else if (subnormal)
    err = realAdd(err, floatTiny(w));
  Value rr = floatToReal(r, w);
  define(implies(andOf(pre, floatFinite(r, w)),
                 realLe(realAbs(realSub(rr, e)), err)));
  Value mag = realAbs(e);
  if (slack)
    mag = realAdd(mag, realMul(realConst("2"), floatNormal(w)));
  define(implies(andOf(pre, realLt(mag, floatOverflow(w))), floatFinite(r, w)));
}

// The facts of a float operation `op` with operands `in` and result
// `r`, when floats have real values.
// An operation under `@fp(reassoc)` or `@fp(contract)` (ADR 0012).
mlir::arith::FastMathFlags Encoder::fastMath(Operation *op) {
  auto fm = op->getAttrOfType<mlir::arith::FastMathFlagsAttr>("fastmath");
  return fm ? fm.getValue() : mlir::arith::FastMathFlags::none;
}

bool Encoder::hasReassoc(Operation *op) {
  return mlir::arith::bitEnumContainsAll(fastMath(op),
                                         mlir::arith::FastMathFlags::reassoc);
}

bool Encoder::hasContract(Operation *op) {
  return mlir::arith::bitEnumContainsAll(fastMath(op),
                                         mlir::arith::FastMathFlags::contract);
}

// Whether `op` is erased at runtime (contracts, spec-only real/int ops,
// lemma/spec calls, or pure ops feeding only ghost ops).
bool Encoder::isGhostOp(Operation *op, unsigned depth) {
  if (!op)
    return false;
  if (isContractSink(op) || insideQuantifier(op))
    return true;
  if (op->getParentOfType<contract::InvariantOp>() ||
      op->getParentOfType<contract::RequiresOp>() ||
      op->getParentOfType<contract::EnsuresOp>() ||
      op->getParentOfType<contract::AssertOp>() ||
      op->getParentOfType<contract::AssumeOp>() ||
      op->getParentOfType<contract::DecreasesOp>())
    return true;
  if (mlir::isa<ExactConvertOp, ExactAddOp, ExactSubOp, ExactMulOp, ExactDivOp,
                ExactCmpOp>(op))
    return true;
  if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op)) {
    if (auto callee = calleeOf(call))
      if (callee->hasAttr("pia.lemma") || callee->hasAttr("pia.spec") ||
          callee->hasAttr("pia.spec_from"))
        return true;
    return false;
  }
  if (depth == 0 || op->getNumResults() == 0)
    return false;
  // Pure value-only ops (e.g. ToBitsOp, pia.band/cmp in `finite`) whose every
  // user is ghost are themselves ghost.
  if (!mlir::isa<ToBitsOp, BAndOp, BOrOp, BXorOp, CmpOp, mlir::arith::AndIOp,
                 mlir::arith::OrIOp, mlir::arith::CmpIOp, mlir::arith::XOrIOp>(
          op))
    return false;
  bool anyUse = false;
  for (Value res : op->getResults()) {
    for (Operation *user : res.getUsers()) {
      anyUse = true;
      if (!isGhostOp(user, depth - 1))
        return false;
    }
  }
  return anyUse;
}

// Whether `v` has at most one non-ghost user (`only`).
bool Encoder::hasOnlyRuntimeUser(Value v, Operation *only) {
  for (Operation *user : v.getUsers()) {
    if (user == only || isGhostOp(user))
      continue;
    return false;
  }
  return true;
}

// Whether `mulOp` is isolated from other MulFOp/DivFOp ops so `@fp(reassoc)`
// cannot reassociate it across a product chain.
bool Encoder::isIsolatedProduct(Operation *op) {
  for (Value operand : op->getOperands())
    if (Operation *def = operand.getDefiningOp())
      if (mlir::isa<mlir::arith::MulFOp, mlir::arith::DivFOp>(def))
        return false;
  for (Operation *user : op->getResult(0).getUsers()) {
    if (isGhostOp(user))
      continue;
    if (mlir::isa<mlir::arith::MulFOp, mlir::arith::DivFOp>(user))
      return false;
  }
  return true;
}

void Encoder::floatFacts(Operation *op, llvm::ArrayRef<Value> in, Value r) {
  if (!floatReals_)
    return;
  if (mlir::isa<FromBitsOp>(op)) {
    powerOfTwoFacts(r, op->getResult(0).getType().getIntOrFloatBitWidth());
    return;
  }
  if (mlir::isa<mlir::arith::AddFOp, mlir::arith::SubFOp, mlir::arith::MulFOp,
                mlir::arith::DivFOp>(op)) {
    unsigned w = op->getResult(0).getType().getIntOrFloatBitWidth();
    bool device = deviceOp(op);
    // 1. Order-free `@fp(reassoc)` loop reduction (ADR 0038, step 4):
    // Higham's order-free decomposition perturbs each term by up to
    // gamma_k = 1.01 * k * eps (valid for 101 * k * eps <= 1) and checks
    // finiteness via `n * |term|` so no reassociation can overflow.
    if (auto it = reassocReductions_.find(op);
        it != reassocReductions_.end() && quantifierDepth_ == 0) {
      const ReassocReduction &red = it->second;
      Value accVal = in[red.accIdx];
      unsigned otherIdx = 1 - red.accIdx;
      Value otherVal = in[otherIdx];
      Value otherMlir = op->getOperand(otherIdx);
      Value eTerm;
      Value pre;
      Value k = red.count;
      Value tinyCoeff = realConst("1");
      // The absolute error of one step: `tiny t` for each rounding, or
      // on the device what flushing adds to the sum and to the product.
      Value stepAbs = device ? deviceSumSlack(w) : floatTiny(w);
      if (auto mulOp = otherMlir.getDefiningOp<mlir::arith::MulFOp>();
          mulOp && hasContract(op) && hasContract(mulOp)) {
        Value lhsT = env_.lookup(mulOp.getLhs());
        Value rhsT = env_.lookup(mulOp.getRhs());
        if (lhsT && rhsT) {
          eTerm = realMul(floatToReal(lhsT, w), floatToReal(rhsT, w));
          pre = andOf(floatFinite(accVal, w),
                      andOf(floatFinite(lhsT, w), floatFinite(rhsT, w)));
          k = realAdd(red.count, realConst("1"));
          if (device)
            stepAbs =
                realAdd(stepAbs, deviceProductSlack(floatToReal(lhsT, w),
                                                    floatToReal(rhsT, w), w));
          else
            tinyCoeff = realConst("2");
        }
      }
      if (!eTerm) {
        eTerm = floatToReal(otherVal, w);
        pre = andOf(floatFinite(accVal, w), floatFinite(otherVal, w));
      }
      Value eps = floatEps(w);
      Value tiny = stepAbs;
      Value g = realMul(realMul(realConst("101/100"), k), eps);
      Value valid = realLe(g, realConst("1/100"));
      Value onePlusG = realAdd(realConst("1"), g);
      Value absTerm = realAbs(eTerm);
      Value stepErr = realAdd(realMul(g, absTerm),
                              realMul(tinyCoeff, realMul(onePlusG, tiny)));
      Value exact = red.isSub ? realSub(floatToReal(accVal, w), eTerm)
                              : realAdd(floatToReal(accVal, w), eTerm);
      Value rr = floatToReal(r, w);
      define(implies(andOf(pre, andOf(valid, floatFinite(r, w))),
                     realLe(realAbs(realSub(rr, exact)), stepErr)));
      Value totalBound = realAdd(
          realMul(onePlusG, realMul(red.count, absTerm)),
          realMul(tinyCoeff, realMul(red.count, realMul(onePlusG, tiny))));
      define(implies(
          andOf(pre, andOf(valid, realLt(totalBound, floatOverflow(w)))),
          floatFinite(r, w)));
      return;
    }
    // 2. Straight-line `@fp(reassoc)` ops:
    if (hasReassoc(op)) {
      if (mlir::isa<mlir::arith::AddFOp, mlir::arith::SubFOp>(op) &&
          quantifierDepth_ == 0) {
        // Collect leaves of the maximal straight-line `@fp(reassoc)`
        // additive tree rooted at `op`, counting `k` additions/subtractions.
        struct Leaf {
          Value smt;
          bool neg;
        };
        llvm::SmallVector<Leaf> leaves;
        unsigned kOps = 0;
        bool ok = true;
        std::function<void(Value, bool)> collect = [&](Value v, bool neg) {
          if (!ok || leaves.size() > 64) {
            ok = false;
            return;
          }
          Operation *def = v.getDefiningOp();
          if (def && def->getBlock() == op->getBlock() && hasReassoc(def) &&
              !reassocReductions_.count(def) &&
              mlir::isa<mlir::arith::AddFOp, mlir::arith::SubFOp>(def)) {
            ++kOps;
            collect(def->getOperand(0), neg);
            bool rhsNeg = mlir::isa<mlir::arith::SubFOp>(def) ? !neg : neg;
            collect(def->getOperand(1), rhsNeg);
            return;
          }
          Value smt = env_.lookup(v);
          if (!smt) {
            ok = false;
            return;
          }
          leaves.push_back({smt, neg});
        };
        kOps = 1;
        collect(op->getOperand(0), false);
        collect(op->getOperand(1), mlir::isa<mlir::arith::SubFOp>(op));
        if (ok && !leaves.empty() && kOps <= 64) {
          Value pre = boolConst(true);
          Value exact = realConst("0");
          Value absSum = realConst("0");
          for (const Leaf &lf : leaves) {
            pre = andOf(pre, floatFinite(lf.smt, w));
            Value rv = floatToReal(lf.smt, w);
            exact = lf.neg ? realSub(exact, rv) : realAdd(exact, rv);
            absSum = realAdd(absSum, realAbs(rv));
          }
          Value kReal = realConst(std::to_string(kOps));
          Value g = realMul(realConst("101/100"), realMul(kReal, floatEps(w)));
          Value tiny = device ? deviceSumSlack(w) : floatTiny(w);
          Value err =
              realAdd(realMul(g, absSum),
                      realMul(realConst("101/100"), realMul(kReal, tiny)));
          Value rr = floatToReal(r, w);
          define(implies(andOf(pre, floatFinite(r, w)),
                         realLe(realAbs(realSub(rr, exact)), err)));
          Value bound =
              realAdd(realMul(realConst("101/100"), absSum),
                      realMul(realConst(std::to_string(kOps + 1)), tiny));
          define(implies(andOf(pre, realLt(bound, floatOverflow(w))),
                         floatFinite(r, w)));
        }
        return;
      }
      if (mlir::isa<mlir::arith::MulFOp, mlir::arith::DivFOp>(op)) {
        if (!isIsolatedProduct(op))
          return;
        // Fall through to single-op rounding below.
      } else {
        return;
      }
    }
    // 3. `@fp(contract)` (FMA contraction without `reassoc`):
    // When an operand of `+/-` is a contracted `MulFOp` that also has other
    // runtime uses, its FMA-fused value may differ from the separately
    // rounded product, so model the fused-or-unfused product with a fresh
    // effective real `q_eff` within `eps * |a*b| + tiny` of `a*b`.
    if (hasContract(op) && !hasReassoc(op) &&
        mlir::isa<mlir::arith::AddFOp, mlir::arith::SubFOp>(op) &&
        quantifierDepth_ == 0) {
      bool isSub = mlir::isa<mlir::arith::SubFOp>(op);
      Value pre = andOf(floatFinite(in[0], w), floatFinite(in[1], w));
      Value vals[2] = {floatToReal(in[0], w), floatToReal(in[1], w)};
      for (unsigned idx = 0; idx < 2; ++idx) {
        auto mulOp = op->getOperand(idx).getDefiningOp<mlir::arith::MulFOp>();
        if (!mulOp || !hasContract(mulOp) ||
            hasOnlyRuntimeUser(mulOp.getResult(), op))
          continue;
        Value lhsT = env_.lookup(mulOp.getLhs());
        Value rhsT = env_.lookup(mulOp.getRhs());
        if (!lhsT || !rhsT)
          return;
        Value prod = realMul(floatToReal(lhsT, w), floatToReal(rhsT, w));
        Value qEff = declare(realType(), "", false);
        Value pPre = andOf(floatFinite(lhsT, w), floatFinite(rhsT, w));
        Value pErr =
            realAdd(realMul(floatEps(w), realAbs(prod)),
                    device ? deviceProductSlack(floatToReal(lhsT, w),
                                                floatToReal(rhsT, w), w)
                           : floatTiny(w));
        define(implies(pPre, realLe(realAbs(realSub(qEff, prod)), pErr)));
        vals[idx] = qEff;
        pre = andOf(pre, pPre);
      }
      Value e = isSub ? realSub(vals[0], vals[1]) : realAdd(vals[0], vals[1]);
      roundingFacts(pre, e, r, w, true, device ? deviceSumSlack(w) : Value());
      return;
    }
    Value a = floatToReal(in[0], w), c = floatToReal(in[1], w);
    Value pre = andOf(floatFinite(in[0], w), floatFinite(in[1], w));
    Value e;
    Value slack;
    if (mlir::isa<mlir::arith::AddFOp>(op)) {
      e = realAdd(a, c);
      slack = deviceSumSlack(w);
    } else if (mlir::isa<mlir::arith::SubFOp>(op)) {
      e = realSub(a, c);
      slack = deviceSumSlack(w);
    } else if (mlir::isa<mlir::arith::MulFOp>(op)) {
      e = realMul(a, c);
      slack = deviceProductSlack(a, c, w);
    } else {
      // The device's float model has no division (ADR 0068, section 7),
      // so nothing is known of one that may run there.
      if (device)
        return;
      pre = andOf(pre, notOf(eq(c, realConst("0"))));
      e = realDiv(a, c);
    }
    roundingFacts(pre, e, r, w, true, device ? slack : Value());
    return;
  }
  // Negation on the device is exact but for a flushed subnormal.
  if (mlir::isa<mlir::arith::NegFOp>(op) && deviceOp(op)) {
    unsigned w = op->getResult(0).getType().getIntOrFloatBitWidth();
    Value e = realSub(realConst("0"), floatToReal(in[0], w));
    Value rr = floatToReal(r, w);
    define(implies(floatFinite(in[0], w),
                   andOf(floatFinite(r, w),
                         realLe(realAbs(realSub(rr, e)), floatNormal(w)))));
    return;
  }
  // An integer is always finite as a float (2^127 is below f32's
  // largest), exact up to 2^p, and otherwise rounded like any result,
  // with no subnormal term since it is 0 or at least 1.
  if (mlir::isa<IntToFloatOp>(op)) {
    unsigned w = op->getResult(0).getType().getIntOrFloatBitWidth();
    Value e = toReal(bvToInt(in[0]));
    Value rr = floatToReal(r, w);
    define(floatFinite(r, w));
    roundingFacts(boolConst(true), e, r, w, /*subnormal=*/false);
    APInt exact = APInt::getOneBitSet(64, floatPrecision(w));
    define(
        implies(realLe(realAbs(e), realConst(llvm::toString(exact, 10, false))),
                eq(rr, e)));
    return;
  }
  if (mlir::isa<mlir::arith::ExtFOp>(op)) {
    Value x = in[0];
    define(implies(
        floatFinite(x, 32),
        andOf(floatFinite(r, 64), eq(floatToReal(r, 64), floatToReal(x, 32)))));
    return;
  }
  if (mlir::isa<mlir::arith::TruncFOp>(op)) {
    Value x = in[0];
    roundingFacts(floatFinite(x, 64), floatToReal(x, 64), r, 32);
    return;
  }
  // Truncation toward zero: the integer is within 1 of the float, on
  // the same side of 0, and no further from 0. Its goal kept it in the
  // target's range, where `r` is the truncation itself (floatBits);
  // outside it the fact says nothing, so it stays sound after a failed
  // goal.
  if (auto c = mlir::dyn_cast<FloatToIntOp>(op)) {
    unsigned w = c.getInput().getType().getIntOrFloatBitWidth();
    Value t = r;
    if (auto i = r.getDefiningOp<mlir::smt::IteOp>())
      t = i.getThenValue();
    Value x = floatToReal(in[0], w), n = toReal(bvToInt(t));
    Value zero = realConst("0"), one = realConst("1");
    Value up = andOf(realLe(n, x), realLt(x, realAdd(n, one)));
    Value down = andOf(realLe(x, n), realLt(n, realAdd(x, one)));
    define(implies(andOf(floatFinite(in[0], w), inRange(t, c.getType())),
                   ite(realLe(zero, x), up, down)));
    // A float strictly between lo - 1 and hi + 1 truncates into the
    // range, as IEEE 754 says: the conversion goal proves that, and
    // without this the truncation, an uninterpreted function, would be
    // in range only when the goal had already said so in its terms.
    define(implies(andOf(floatFinite(in[0], w),
                         floatFits(in[0], c.getInput().getType(), c.getType())),
                   inRange(t, c.getType())));
    return;
  }
}

} // namespace pia::verify
