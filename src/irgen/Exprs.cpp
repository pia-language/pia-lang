// Gen's methods for expressions, constants, names and arithmetic.
#include "irgen/Gen.h"
#include "syntax/NamedStates.h"

namespace pia::irgen {

R Gen::genContractExpr(const Node &n, Type expected, bool ownMode) {
  bool saved = contract_;
  bool savedStated = modeStated_;
  contract_ = true;
  modeStated_ = ownMode;
  R r = genExpr(n, expected);
  contract_ = saved;
  modeStated_ = savedStated;
  return r;
}

// Every expression in code is checked for a spec-only type, so neither
// `int` nor `real` reaches code generation (ADR 0036).
R Gen::genExpr(const Node &n, Type expected) {
  lent_.erase(&n);
  writable_.erase(&n);
  // The `Err` arm of a match on `take` or `consume`: the box was not
  // emptied, so it is usable here.
  if (auto u = unmoveAt_.find(&n); u != unmoveAt_.end())
    moved_.erase(u->second);
  // A spec-only place in code, such as `p.heap <- Alloc.take p.heap s`
  // or a spec-only argument: its value is specification, as in a
  // contract, and codegen erases it (ADR 0041).
  // `ensures unsafe lent at n = false` (ADR 0148) is true, and says something
  // to a call.
  if (contract_ && saysGivenAway(n))
    return TV{boolConst(loc(n), true), boolType()};
  if (!contract_ && !ghost_ && isSpecScalar(expected)) {
    contract_ = true;
    R r = genExprOf(n, expected);
    contract_ = false;
    return r;
  }
  unsigned checked = freshChecked_, handouts = handoutsChecked_;
  R r = genExprOf(n, expected);
  if (r && !contract_ && !ghost_ && isSpecScalar(r->type))
    return fail(n, cat("this expression has ", specOnlyMessage(r->type),
                       "; code can only store it in a spec-only place, such as "
                       "a field, local or parameter of that type (ADR 0041)"));
  if (r)
    noteLenders(n, *r);
  // What a branch of `n` returns was checked where it was made.
  if (r && freshResult_ && !contract_ && !ghost_ && checked == freshChecked_ &&
      frames_.size() == 1 && frames_.back().tails.contains(&n) &&
      !checkFreshResult(n, *r))
    return std::nullopt;
  if (r && handsOut_ && !contract_ && !ghost_ && handouts == handoutsChecked_ &&
      frames_.size() == 1 && frames_.back().tails.contains(&n) &&
      !checkHandedOut(n, *r))
    return std::nullopt;
  return r;
}

R Gen::genExprOf(const Node &n, Type expected) {
  if (spread_ && !spread_->footprint && spread_->compounds.count(&n) &&
      inCompound_ != &n)
    return genCollectiveCompound(n, expected);
  if (!frames_.empty() && frames_.back().tails.count(&n))
    if (const Node *t = hoistable(n))
      return genTry(n, *t, expected);
  switch (n.kind) {
  case NodeKind::IntLit: {
    if (Type ft = floatSuffix(n.text))
      return genFloatConst(n, n.text, false, ft);
    auto lit = sema::parseIntLiteral(n.text);
    // An int literal has no bounds (ADR 0036).
    if (!lit && isExact(expected)) {
      std::string digits;
      for (char c : n.text)
        if (!syntax::isDigitSeparator(c))
          digits.push_back(c);
      if (!digits.empty() &&
          llvm::all_of(digits, [](char c) { return c >= '0' && c <= '9'; }))
        return exactConst(
            loc(n), expected,
            llvm::toString(llvm::APInt(8 + 4 * digits.size(), digits, 10), 10,
                           false));
    }
    if (!lit)
      return fail(n, cat("invalid integer literal '", n.text, "'"));
    return genIntConst(n, lit->value, lit->suffix, expected);
  }
  case NodeKind::FloatLit:
    return genRealConst(n, n.text, false, expected);
  case NodeKind::BoolLit:
    return TV{boolConst(loc(n), n.text == "true"), boolType()};
  case NodeKind::Unit:
    return unit();
  case NodeKind::Name:
    return genName(n, expected);
  case NodeKind::Binary:
    return genBinary(n, n.text, *n.kids[0], *n.kids[1], expected);
  case NodeKind::Neg:
    return genNeg(n, expected);
  case NodeKind::Apply: {
    R r = genApply(n, expected);
    // A call in a quantifier's body carries its source text, so a
    // counterexample can name its value at the quantifier's witness,
    // as `holds a z = true` (#1264).
    if (r && quantifierDepth_ > 0)
      if (auto call = r->value.getDefiningOp<mlir::func::CallOp>())
        call->setAttr("pia.text", b_.getStringAttr(termText(n)));
    return r;
  }
  case NodeKind::Instantiate: {
    const Node &f = *n.kids[0];
    auto set = f.kind == NodeKind::Name ? overloadSet(f.text)
                                        : std::vector<sema::FuncSig *>{};
    if (set.size() > 1)
      return genOverloadedCall(n, f.text, set, &n, {}, expected);
    if (set.empty() || !set[0]->isGeneric())
      return fail(n, "only a generic function takes type arguments here");
    return genGenericCall(n, *set[0], &n, {}, expected);
  }
  case NodeKind::Index:
    return genIndex(n);
  case NodeKind::ListLit: {
    // `[]` where a slice is expected: a slice of no elements, as a
    // record of slices starts before it is lent any (#1254).
    auto st = mlir::dyn_cast_or_null<SliceType>(expected);
    if (st && n.kids.empty())
      return TV{create<EmptyOp>(loc(n), st).getResult(), st};
    if (st && rowValue_) {
      R array = genLocalArray(
          n, ArrayType::get(&ctx_, n.kids.size(), st.getElementType()));
      return array ? coerce(*array, st, n) : array;
    }
    auto arr = mlir::dyn_cast_or_null<ArrayType>(expected);
    if (!arr)
      return fail(n, "an array literal needs its type from the context, "
                     "as in 'let t : [u8; 3] = [1; 2; 3]'");
    // Computed elements need storage of their own.
    if (!contract_ && !ghost_ && !constantElements(n))
      return genLocalArray(n, arr);
    auto values = constValues(n, arr);
    if (!values)
      return std::nullopt;
    auto op = create<ConstArrayOp>(loc(n), arr, *values, mlir::StringAttr());
    return TV{op.getResult(), arr};
  }
  case NodeKind::StringLit:
    return genString(n, expected);
  case NodeKind::ArrayFor:
    return genArrayFor(n, expected);
  case NodeKind::RecordLit:
    return genRecordLit(n, expected);
  case NodeKind::Field:
    return genField(n, expected);
  case NodeKind::Assign:
    return genAssign(n);
  case NodeKind::If:
    return genIf(n, expected);
  case NodeKind::For:
    return genFor(n);
  case NodeKind::Spread:
    return genSpread(n);
  case NodeKind::While:
    return genWhile(n);
  case NodeKind::Sequence: {
    if (n.kids[0]->kind == NodeKind::Defer)
      return genDefer(n, expected);
    R first = genExpr(*n.kids[0], Type());
    if (!first)
      return first;
    if (!mustUse(*first, *n.kids[0]))
      return std::nullopt;
    return genExpr(*n.kids[1], expected);
  }
  case NodeKind::Try:
    return fail(n, tryMisplaced());
  case NodeKind::Handle:
    return genHandle(n, expected);
  case NodeKind::Defer:
    return fail(n, "'defer' registers cleanup for the rest of its "
                   "sequence, so something must follow it, as in "
                   "'defer close f; use f'");
  case NodeKind::Cleanup:
    return genCleanup(n, expected);
  case NodeKind::LetIn:
    return genLetIn(n, expected);
  case NodeKind::Reading:
    return genReading(n, expected);
  case NodeKind::Reveal:
    return genReveal(n, expected);
  case NodeKind::Assert:
  case NodeKind::Assume: {
    // An assumption is never checked, so it is a trusted item, and
    // only a file marked @trusted may make one (ADR 0023).
    // An imported generic's body was checked when its own module,
    // marked @trusted, was compiled (Pia.Mem.Heap's `hold`).
    bool imported = !adlModule_.empty() && adlModule_ != moduleName_;
    // One that piac made of what it proved elsewhere, such as an invariant
    // that the initial values of several states meet together (ADR 0144).
    if (n.kind == NodeKind::Assume && n.flags == sema::kDerivedFlag) {
      R p = genPredicate(*n.kids[0]);
      if (!p)
        return p;
      derivedAssume(loc(n), p->value);
      return unit();
    }
    if (n.kind == NodeKind::Assume && !trusted_ && !imported)
      return fail(n, "'assume' is only allowed in a file marked "
                     "'@trusted' (ADR 0023), since nothing checks it: "
                     "prove the fact with 'assert' or a lemma, make it "
                     "a 'requires' if callers can promise it, or mark "
                     "the file '@trusted' on a line of its own");
    if (n.kind == NodeKind::Assume && !assumeLent(*n.kids[0]))
      return std::nullopt;
    bool savedOk = spentOk_;
    spentOk_ = true;
    R p = genPredicate(*n.kids[0]);
    spentOk_ = savedOk;
    if (!p)
      return p;
    if (n.kind == NodeKind::Assert) {
      auto a = create<contract::AssertOp>(loc(n), p->value);
      // One that piac made says what it is for (sema/State.cpp).
      if (!n.text.empty())
        a->setAttr("pia.claim", b_.getStringAttr(n.text));
      if (n.flags == sema::kStateBefore)
        a->setAttr("pia.asks", b_.getUnitAttr());
    } else
      create<contract::AssumeOp>(loc(n), p->value);
    return unit();
  }
  case NodeKind::Quantifier:
    if (!contract_)
      return fail(n, "quantifiers are only allowed in contracts and "
                     "assertions");
    return genQuantifier(n, 0);
  case NodeKind::Range:
    return fail(n, "a range is only allowed in a for loop or a "
                   "quantifier for now");
  case NodeKind::Match:
    return genMatch(n, expected);
  case NodeKind::Lambda: {
    // A lambda as a value is its closure (ADR 0044, section 6).
    std::optional<Captures> caps = capturesOf(n);
    if (!caps)
      return std::nullopt;
    std::optional<Closure> c = closureOf(n, nullptr, {}, "", *caps);
    if (!c)
      return std::nullopt;
    R v = genExpr(*c->value, c->type);
    if (v && !c->lenders.empty())
      lent_[&n] = c->lenders;
    if (v) {
      closureRefs_[&n] = c->refs;
      closureWritten_[&n] = c->written;
    }
    return v;
  }
  default:
    return fail(n, cat(std::string("'"), syntax::nodeKindName(n.kind),
                       "' is not supported yet (IRGen covers the scalar "
                       "subset)"));
  }
}

R Gen::genIntConst(const Node &n, const llvm::APInt &v,
                   const std::string &suffix, Type expected) {
  if (suffix.empty() && isFloat(expected))
    return fail(n, cat("an integer literal is not a float: write ",
                       llvm::toString(v, 10, true), ".0 for an ",
                       typeName(expected)));
  Type t;
  if (suffix.empty() && isExact(expected))
    return exactConst(loc(n), expected, llvm::toString(v, 10, true));
  if (!suffix.empty()) {
    t = types_.builtin(suffix);
  } else if (mlir::isa_and_nonnull<IntType>(expected)) {
    t = expected;
  } else {
    // No context: i32 as in the design's `sum [1; 2; 3]`, else the
    // first of i64 and u64 that holds the value.
    for (const char *name : {"i32", "i64", "u64"}) {
      t = types_.builtin(name);
      if (mlir::cast<IntType>(t).contains(v))
        break;
    }
  }
  auto it = mlir::cast<IntType>(t);
  if (!it.contains(v))
    return fail(
        n, cat(llvm::toString(v, 10, true), " does not fit in ", typeName(t)));
  Value c = create<ConstantOp>(loc(n), t,
                               b_.getIntegerAttr(b_.getIntegerType(kWidth), v));
  return TV{c, t};
}

// `0.5`, `1.0e3`: a real, exact, unless a suffix or the context makes
// it a float: `0.5f32`, or `0.5` where an f64 is expected.
R Gen::genRealConst(const Node &n, llvm::StringRef text, bool negate,
                    Type expected) {
  if (Type ft = floatSuffix(text))
    return genFloatConst(n, text, negate, ft);
  if (text.find_first_of("fiu") != llvm::StringRef::npos)
    return fail(n, cat("'", text.str(),
                       "': a literal with a decimal point "
                       "is a float with the suffix f32 or f64, or a spec-only "
                       "real with none"));
  if (isFloat(expected))
    return genFloatConst(n, text, negate, expected);
  std::optional<std::string> v = realLiteral(text, negate);
  if (!v)
    return fail(n, cat("invalid real literal '", text.str(), "'"));
  (void)expected; // a mismatch is reported where the value is used
  return exactConst(loc(n), RealType::get(&ctx_), *v);
}

R Gen::genName(const Node &n, Type expected) {
  if (n.flags.empty())
    if (BindingPtr b = lookup(n.text)) {
      if (!usable(b, n))
        return std::nullopt;
      if (!parts_.empty() && !contract_ && !ghost_ && !inFieldChain_ &&
          !matchSource_)
        if (!wholeUsable(b, {}, n))
          return std::nullopt;
      if (b->spec && !contract_ && !ghost_)
        return fail(n, specReadMessage(*b));
      // A referenced capture is the lambda's alone while it is live, as
      // is a value an `inout` binder refers to.
      if (!contract_ && !ghost_)
        if (auto [x, use] = writerOf(b, n); x) {
          if (x->refMode == "inout")
            return fail(n, cat("'", b->name, "' is lent to '", x->name,
                               "' as 'inout' until the last use of '", x->name,
                               "', where its writes go back "
                               "into '",
                               b->name,
                               "', so it cannot be "
                               "read here; read '",
                               x->name, "' instead, or read '", b->name,
                               "' after that"));
          return fail(n, cat("'", b->name, "' is captured by '", x->name,
                             "' as 'inout', so it cannot be read here; ",
                             stillUsed(x, n, use),
                             ", and its writes are "
                             "seen after its last use"));
        }
      consumeValue(b, n);
      TV v{b->value, b->type};
      // A contract reads a constant of its own. A body that returns `n` would
      // give `result` the same value, and `ensures result = n` would tell a
      // caller that the result is itself.
      if (contract_ && b->isValueParam)
        v.value = b_.clone(*b->value.getDefiningOp())->getResult(0);
      // A ref, or a spot from `entry m k ?`, where its value is wanted,
      // such as in an `if` branch beside one, reads through (ADR 0103).
      if (expected && expected != b->type &&
          (isRefType(b->type) || boundSpot(n, b->type)))
        return readRef(n, v);
      // A ref binder's value that holds no buffer is read as a copy,
      // which borrows nothing.
      if (!b->refMode.empty() && !mayBorrow(b->type))
        lent_[&n] = {};
      return v;
    }
  if (n.flags == sema::kCellsRefFlag)
    return genCells(n);
  if (types_.isCtorName(n.text)) {
    const sema::Ctor *c = ctorFor(n, n.text, expected, std::nullopt);
    if (!c)
      return std::nullopt;
    if (c->payload)
      return fail(n, cat("'", n.text, "' takes a payload of type ",
                         typeName(c->payload), ", as in '", n.text, " x'"));
    return genCtor(n, *c, std::nullopt);
  }
  if (auto c = consts_.find(n.text); c != consts_.end()) {
    auto op = create<ConstArrayOp>(loc(n), c->second.type, c->second.values,
                                   b_.getStringAttr(n.text));
    return TV{op.getResult(), c->second.type};
  }
  if (auto t = texts_.find(n.text); t != texts_.end())
    return textValue(n, t->second.text, t->second.plain,
                     b_.getStringAttr(n.text));
  if (auto e = embeds_.find(n.text); e != embeds_.end()) {
    auto op = create<EmbedOp>(loc(n), e->second.type,
                              b_.getStringAttr(e->second.symbol),
                              b_.getI64IntegerAttr(e->second.length));
    return TV{op.getResult(), e->second.type};
  }
  auto set = overloadSet(n.text);
  if (set.size() > 1)
    return genOverloadedCall(n, n.text, set, nullptr, {}, expected);
  if (!set.empty()) {
    sema::FuncSig &sig = *set[0];
    if (sig.isGeneric())
      return genGenericCall(n, sig, nullptr, {}, expected);
    // A function that takes only statics' buffers is still called by its
    // bare name, which passes them (ADR 0120, section 2).
    ensureStaticParams(sig);
    if (!sig.params.empty() && sig.params[0].isStatic)
      return genCall(n, sig, {});
    // `Some succ` for an `option (u8 -> u8)`: a reference checked
    // against the bare arrow (ADR 0071).
    if (auto ft = mlir::dyn_cast_or_null<mlir::FunctionType>(expected);
        ft && !sig.params.empty())
      if (const Node *bare = types_.bareArrow(ft))
        return referenceValue(n, arrowOf(*bare), ft, cat("'", n.text, "'"));
    // A distinct arrow type is made only by applying it (ADR 0064).
    if (!sig.params.empty() && arrowField(expected)) {
      std::string t = typeName(expected);
      return fail(n, cat("'", n.text, "' is a function, not a value of ", t,
                         "; write '", t, " ", n.text, "' (ADR 0071)"));
    }
    if (!sig.params.empty())
      return fail(n, cat("functions as values are not supported yet; apply '",
                         n.text, "' to all its arguments"));
    return genCall(n, sig, {});
  }
  if (hofs_.count(n.text))
    return fail(n, cat("'", n.text,
                       "' takes a function; passing it as a "
                       "value comes later (ADR 0044)"));
  return fail(n, cat("unknown name '", n.text, "'"));
}

// Lowers both operands. A literal takes its type from the other side, so
// `0 < x` and `x < 0` both compare at x's type. On the right of a record
// whose derive defines `op`, it takes that function's second parameter's
// type, so `l * 3` scales a distinct type by a u32 (ADR 0064, section 4).
std::optional<std::pair<TV, TV>> Gen::genOperands(const Node &lhs,
                                                  const Node &rhs,
                                                  Type expected,
                                                  const std::string &op) {
  // Of two literals, one with a float suffix gives the other its type:
  // `0.1 + 0.2f64`.
  auto suffixed = [&](const Node &k) {
    const Node &v =
        k.kind == NodeKind::Neg && k.kids.size() == 1 ? *k.kids[0] : k;
    return (v.kind == NodeKind::FloatLit || v.kind == NodeKind::IntLit) &&
           floatSuffix(v.text);
  };
  // A literal beside a value of a licensed type, `x * 0.5` with `x :
  // fast f32`, is of its field's type (ADR 0012).
  auto litType = [&](Type t) {
    if (auto lic = floatLicence(t))
      return lic->field;
    return t;
  };
  markOperand(lhs);
  markOperand(rhs);
  if ((isLiteral(lhs) && !isLiteral(rhs)) ||
      (isLiteral(lhs) && suffixed(rhs) && !suffixed(lhs))) {
    R r = genExpr(rhs, expected);
    if (!r)
      return std::nullopt;
    r = throughRef(rhs, *r);
    if (!r)
      return std::nullopt;
    R l = genExpr(lhs, exactBeside(lhs, litType(r->type), isArith(op)));
    if (!l)
      return std::nullopt;
    return std::make_pair(*l, *r);
  }
  R l = genExpr(lhs, expected);
  if (!l)
    return std::nullopt;
  l = throughRef(lhs, *l);
  if (!l)
    return std::nullopt;
  R r = genExpr(rhs, rhsType(*l, rhs, op));
  if (!r)
    return std::nullopt;
  r = throughRef(rhs, *r);
  if (!r)
    return std::nullopt;
  return std::make_pair(*l, *r);
}

// The type the right operand of `op` takes once the left one is `l`:
// `l`'s, or, for a literal beside a value of a licensed type, its field's
// (ADR 0012), or, for a record whose derive defines `op`, that function's
// second parameter's (ADR 0064, section 4).
Type Gen::rhsType(const TV &l, const Node &rhs, const std::string &op) {
  Type want = l.type;
  if (isLiteral(rhs))
    if (auto lic = floatLicence(l.type))
      want = lic->field;
  if (auto rt = mlir::dyn_cast<RecordType>(l.type))
    if (const sema::FuncSig *sig = recordOpSig(op, rt))
      if (writtenParams(*sig) == 2)
        want = sig->params[1].type;
  return exactBeside(rhs, want, isArith(op));
}

// Whether `t` is a range type narrower than the machine integer that
// stores it, such as int{0..99}, rather than a machine type.
bool Gen::isRangeTyped(Type t) {
  auto it = mlir::dyn_cast_or_null<IntType>(t);
  if (!it)
    return false;
  unsigned w = it.getStorageWidth();
  llvm::APInt lo = widen(it.getLo()), hi = widen(it.getHi());
  if (it.isSigned())
    return lo != llvm::APInt::getSignedMinValue(w).sext(kWidth) ||
           hi != llvm::APInt::getSignedMaxValue(w).sext(kWidth);
  return !lo.isZero() || hi != llvm::APInt::getMaxValue(w).zext(kWidth);
}

// The type of `n`, `a op c` on values of integer types `a` and `c` at
// least one of which is a range type: the exact range of its result, so
// `x - 1` with `x : int{1..64}` is an int{0..63}. It is cut to 64 bits,
// unsigned unless an operand or the type `expected` can be negative, and
// the goal that the operation does not overflow then says the rest. None
// where neither is a range type, or where the value goes to a place of
// type `expected`, rather than into another operator, and that type holds
// both operands: the arithmetic then happens at the type written.
Type Gen::exactArithType(const Node &n, llvm::StringRef mnemonic, IntType a,
                         IntType c, Type expected, unsigned shiftWidth) {
  if (!exactRanges() || (!isRangeTyped(a) && !isRangeTyped(c)))
    return {};
  auto want = mlir::dyn_cast_or_null<IntType>(expected);
  if (want && !operands_.count(&n) && join(join(a, c), want) == want)
    return {};
  auto exact = exactArithRange(mnemonic, a.getLo(), a.getHi(), c.getLo(),
                               c.getHi(), shiftWidth);
  if (!exact)
    return {};
  bool isSigned = a.isSigned() || c.isSigned() || (want && want.isSigned());
  return within64(exact->first, exact->second, isSigned);
}

// [lo, hi] cut to the values of i64, or of u64; none if it has none.
Type Gen::within64(const llvm::APInt &lo, const llvm::APInt &hi,
                   bool isSigned) {
  unsigned w = lo.getBitWidth();
  llvm::APInt least =
      isSigned ? llvm::APInt::getSignedMinValue(64).sext(w) : llvm::APInt(w, 0);
  llvm::APInt most = isSigned ? llvm::APInt::getSignedMaxValue(64).sext(w)
                              : llvm::APInt::getMaxValue(64).zext(w);
  llvm::APInt l = lo.slt(least) ? least : lo;
  llvm::APInt h = hi.sgt(most) ? most : hi;
  if (l.sgt(h))
    return {};
  return IntType::get(&ctx_, widen(l), widen(h));
}

// The type a literal beside a value of type `t` takes. In a contract,
// whose arithmetic is exact, an integer literal that does not fit `t` is
// an `int`, so `2^128 * result` and `result * result <= 65025` with a u8
// `result` mean what they say (#934); the other side then joins `int`.
// A literal that fits keeps `t`, so ordinary contracts keep their
// encoding.
//
// In code, a literal beside a value of a range type has its own value's
// range where it does not fit `t`, so `x < 200` with `x : int{0..99}`
// compares, and as an operand of arithmetic whose type is exact
// (`arith`), so `x - 1` has the range it says (#151).
Type Gen::exactBeside(const Node &lit, Type t, bool arith) {
  if (!contract_ && !ghost_ && isRangeTyped(t))
    if (std::optional<llvm::APInt> v = unsuffixedInt(lit))
      if (!mlir::cast<IntType>(t).contains(*v) || (arith && exactRanges()))
        if (within64(*v, *v, v->isNegative()) &&
            (v->isNegative() || v->getActiveBits() <= 64))
          return IntType::get(&ctx_, *v, *v);
  if (!contract_ || !mlir::isa_and_nonnull<IntType>(t))
    return t;
  bool neg = lit.kind == NodeKind::Neg && lit.kids.size() == 1;
  const Node &k = neg ? *lit.kids[0] : lit;
  if (k.kind != NodeKind::IntLit || floatSuffix(k.text))
    return t;
  auto v = sema::parseIntLiteral(k.text);
  if (v) {
    if (!v->suffix.empty())
      return t;
    llvm::APInt x = neg ? -v->value : v->value;
    if (mlir::cast<IntType>(t).contains(x))
      return t;
    return UnboundedIntType::get(&ctx_);
  }
  // Too large for a 128-bit literal: decimal digits are read exactly as
  // an `int` (see genExprOf); anything else stays an error.
  for (char c : k.text)
    if (!syntax::isDigitSeparator(c) && (c < '0' || c > '9'))
      return t;
  return UnboundedIntType::get(&ctx_);
}

// The name of the function an operator on a record calls: `eq_<t>` for
// `=`, which @derive(eq) makes, and `lt_<t>`, `add_<t>`, `mul_<t>` and
// the rest, which @derive(ord), @derive(add) and @derive(scale) make
// (ADR 0064, section 4). Empty for an operator no derive defines.
std::string Gen::recordOpName(const std::string &op, llvm::StringRef type) {
  static const std::map<std::string, std::string> names = {
      {"=", "eq"},  {"<>", "eq"},  {"<", "lt"},   {"<=", "le"},
      {">", "gt"},  {">=", "ge"},  {"+", "add"},  {"-", "sub"},
      {"*", "mul"}, {"/", "div"},  {"%", "rem"},  {"&", "band"},
      {"|", "bor"}, {"^", "bxor"}, {"<<", "shl"}, {">>", "shr"}};
  auto it = names.find(op);
  if (it == names.end())
    return "";
  return cat(it->second, "_", type.str());
}

const sema::FuncSig *Gen::recordOpSig(const std::string &op, RecordType rt) {
  std::string name = recordOpName(op, rt.getName());
  if (name.empty())
    return nullptr;
  auto it = sigs_.find(name);
  if (it != sigs_.end())
    return &it->second;
  // A function of the type's module, by the type's short name: `^` on
  // `Pia.Leak.secret<u32>` is the `Pia.Leak.bxor_secret` that takes this
  // instance.
  std::string from = moduleOf(rt);
  name = recordOpName(op, shortName(rt.getName()));
  for (const sema::FuncSig *f :
       overloadSet(from.empty() ? name : cat(from, ".", name)))
    if (!f->isGeneric() && writtenParams(*f) == 2 && f->params[0].type == rt)
      return f;
  return nullptr;
}

// Brings two integers to their joined type.
std::optional<std::pair<TV, TV>> Gen::unify(TV a, TV c, const Node &n,
                                            const std::string &op,
                                            const Node &lhs, const Node &rhs) {
  if (isExact(a.type) || isExact(c.type)) {
    // An integer joins `int` exactly; a real meets only a real.
    Type t = mlir::isa<RealType>(c.type) || !isExact(a.type) ? c.type : a.type;
    auto fits = [&](Type x) {
      return x == t ||
             (mlir::isa<IntType>(x) && mlir::isa<UnboundedIntType>(t));
    };
    bool ok = fits(a.type) && fits(c.type);
    if (!ok) {
      std::string hint =
          mlir::isa<RealType>(t) ? "; convert an integer with 'real x'" : "";
      fail(n, cat("'", op, "' needs operands of one type, found ",
                  typeName(a.type), " and ", typeName(c.type), hint));
      return std::nullopt;
    }
    R a2 = coerce(a, t, lhs);
    R c2 = coerce(c, t, rhs);
    if (!a2 || !c2)
      return std::nullopt;
    return std::make_pair(*a2, *c2);
  }
  auto at = mlir::dyn_cast<IntType>(a.type);
  auto ct = mlir::dyn_cast<IntType>(c.type);
  if (!at || !ct) {
    fail(n, cat("'", op, "' needs integer operands, found ", typeName(a.type),
                " and ", typeName(c.type)));
    return std::nullopt;
  }
  IntType j = join(at, ct);
  R a2 = coerce(a, j, lhs);
  R c2 = coerce(c, j, rhs);
  if (!a2 || !c2)
    return std::nullopt;
  return std::make_pair(*a2, *c2);
}

// A binary operation. After metaprogram expansion it arrives as a call of
// a core builtin, such as `add a b` for `a + b` (docs/meta.md); `n` is the
// node it is reported at.
R Gen::genBinary(const Node &n, const std::string &op, const Node &lhsNode,
                 const Node &rhsNode, Type expected) {
  if (op == "++") {
    const std::string joins = "'++' joins two string literals";
    std::optional<std::string> a = needLiteral(lhsNode, joins);
    std::optional<std::string> b =
        a ? needLiteral(rhsNode, joins) : std::nullopt;
    return b ? textValue(n, *a + *b) : std::nullopt;
  }
  if (op == "=" || op == "<>")
    if (std::optional<std::string> a = literalText(lhsNode))
      if (std::optional<std::string> b = literalText(rhsNode))
        return TV{boolConst(loc(n), (*a == *b) == (op == "=")), boolType()};
  if (isLogic(op))
    return genLogic(n, op, lhsNode, rhsNode);
  if (isComparison(op)) {
    auto ops = genOperands(lhsNode, rhsNode, Type(), op);
    if (!ops)
      return std::nullopt;
    auto [a, c] = *ops;
    Location l = loc(n);
    if (a.type == c.type && (op == "=" || op == "<>") && meansSame(n, a.type))
      if (Value eq = genSame(n, a, c)) {
        if (op == "<>")
          eq = create<mlir::arith::XOrIOp>(l, eq, boolConst(l, true));
        return TV{eq, boolType()};
      }
    if (isBool(a.type) && isBool(c.type) && (op == "=" || op == "<>")) {
      Value v = create<mlir::arith::CmpIOp>(
          l,
          op == "=" ? mlir::arith::CmpIPredicate::eq
                    : mlir::arith::CmpIPredicate::ne,
          a.value, c.value);
      return TV{v, boolType()};
    }
    if (isFloat(a.type) || isFloat(c.type)) {
      if (auto lic = floatLicence(a.type, c.type))
        return genLicensedArith(n, op, *lic, a, c);
      return genFloatCmp(n, op, a, c);
    }
    if (auto lic = floatLicence(a.type, c.type))
      return genLicensedArith(n, op, *lic, a, c);
    if (archetypes_.count(a.type) || archetypes_.count(c.type)) {
      // A contract may compare values of a type parameter's type: what
      // it means is decided for each instance.
      if (contract_ && a.type == c.type && (op == "=" || op == "<>")) {
        // At the definition, equality of the values themselves, which a
        // generic proof encodes as equality in its sort (ADR 0043).
        Value eq = standInEq(l, a.value, c.value, a.type);
        if (op == "<>")
          eq = create<mlir::arith::XOrIOp>(l, eq, boolConst(l, true));
        return TV{eq, boolType()};
      }
      Type t = archetypes_.count(a.type) ? a.type : c.type;
      return fail(n, cat("'", op, "' is not defined for every '", typeName(t),
                         "'; a generic body can use only "
                         "what its constraints promise"));
    }
    if (contract_ && a.type == c.type && (op == "=" || op == "<>") &&
        (mlir::isa<ArrayType>(a.type) || mlir::isa<SliceType>(a.type)))
      return genBufferEq(n, op, a, c);
    if (mlir::isa<SortType, NamesType>(a.type) ||
        mlir::isa<SortType, NamesType>(c.type)) {
      // A theory's sort has equality and nothing else (ADR 0036).
      if (a.type != c.type)
        return fail(n, cat("'", op, "' needs operands of one type, found ",
                           typeName(a.type), " and ", typeName(c.type)));
      if (op != "=" && op != "<>")
        return fail(n, cat("'", op, "' is not defined on the sort ",
                           typeName(a.type), ", which has only = and <>"));
      return TV{create<ExactCmpOp>(
                    l, b_.getI1Type(),
                    CmpPredicateAttr::get(&ctx_, op == "=" ? CmpPredicate::eq
                                                           : CmpPredicate::ne),
                    a.value, c.value),
                boolType()};
    }
    if (mlir::isa<RecordType>(a.type) || mlir::isa<RecordType>(c.type))
      return genRecordEq(n, op, a, lhsNode, c, rhsNode);
    // Recursive values (ADR 0047) compare in contracts, as values.
    if (mlir::isa<RecType>(a.type) || mlir::isa<RecType>(c.type)) {
      if ((op != "=" && op != "<>") || a.type != c.type)
        return fail(n, cat("'", op,
                           "' compares two values of one recursive "
                           "type with '=' or '<>', found ",
                           typeName(a.type), " and ", typeName(c.type)));
      if (!contract_)
        return fail(n, cat("comparing values of the recursive type ",
                           typeName(a.type),
                           " is only supported in "
                           "contracts yet; code compares them with "
                           "@derive(eq), which comes with ADR 0047, step 4"));
      Location l = loc(n);
      Value eq = create<RecEqOp>(l, a.value, c.value);
      if (op == "<>")
        eq = create<mlir::arith::XOrIOp>(l, eq, boolConst(l, true));
      return TV{eq, boolType()};
    }
    auto u = unify(a, c, n, op, lhsNode, rhsNode);
    if (!u)
      return std::nullopt;
    CmpPredicate p = op == "="    ? CmpPredicate::eq
                     : op == "<>" ? CmpPredicate::ne
                     : op == "<"  ? CmpPredicate::lt
                     : op == "<=" ? CmpPredicate::le
                     : op == ">"  ? CmpPredicate::gt
                                  : CmpPredicate::ge;
    if (isExact(u->first.type))
      return TV{create<ExactCmpOp>(l, b_.getI1Type(),
                                   CmpPredicateAttr::get(&ctx_, p),
                                   u->first.value, u->second.value),
                boolType()};
    return TV{cmp(l, p, u->first.value, u->second.value), boolType()};
  }
  if (isArith(op))
    return genArithChain(n, op, lhsNode, rhsNode, expected);
  return fail(n, cat("the operator '", op, "' is not supported yet"));
}

// The type an arithmetic operator's left operand is generated at.
Type Gen::arithOperandType(Type expected) {
  return mlir::isa_and_nonnull<IntType>(expected) || isExact(expected) ||
                 isFloat(expected)
             ? expected
             : Type();
}

// `x + 1 + 1 + ...`, nested on the left as the parser and a metaprogram's
// fold make it. Recursing through genExpr for each left operand took
// kilobytes of stack a link and overflowed it at about a thousand (#642),
// so the left spine is walked here: the innermost link's operands are
// generated as genOperands would, then each link outward takes the value
// so far and its right operand, at the types the recursion gave them.
R Gen::genArithChain(const Node &n, const std::string &op, const Node &lhsNode,
                     const Node &rhsNode, Type expected) {
  struct Link {
    const Node *node;
    std::string op;
    const Node *lhs, *rhs;
    Type expected;
  };
  std::vector<Link> spine{{&n, op, &lhsNode, &rhsNode, expected}};
  for (;;) {
    const Link &outer = spine.back();
    Type inner = arithOperandType(outer.expected);
    // genExpr would generate the left operand as specification here.
    if (!contract_ && !ghost_ && isSpecScalar(inner))
      break;
    auto p = binaryParts(*outer.lhs);
    if (!p || !isArith(p->op))
      break;
    lent_.erase(outer.lhs);
    writable_.erase(outer.lhs);
    markOperand(*outer.lhs);
    spine.push_back({outer.lhs, p->op, p->lhs, p->rhs, inner});
  }
  const Link &first = spine.back();
  auto ops = genOperands(*first.lhs, *first.rhs,
                         arithOperandType(first.expected), first.op);
  if (!ops)
    return std::nullopt;
  R v = genArith(*first.node, first.op, ops->first, ops->second, *first.lhs,
                 *first.rhs, first.expected);
  for (size_t i = spine.size() - 1; i-- > 0;) {
    if (!v)
      return v;
    // What genExpr does on the way out of the link below.
    const Node &below = *spine[i + 1].node;
    if (!contract_ && !ghost_ && isSpecScalar(v->type))
      return fail(below, cat("this expression has ", specOnlyMessage(v->type),
                             "; code can only store it in a spec-only "
                             "place, such as a field, local or parameter "
                             "of that type (ADR 0041)"));
    noteLenders(below, *v);
    const Link &link = spine[i];
    markOperand(*link.rhs);
    R r = genExpr(*link.rhs, rhsType(*v, *link.rhs, link.op));
    if (!r)
      return r;
    r = throughRef(*link.rhs, *r);
    if (!r)
      return r;
    v = genArith(*link.node, link.op, *v, *r, *link.lhs, *link.rhs,
                 link.expected);
  }
  return v;
}

// An arithmetic operator on its operands, generated.
R Gen::genArith(const Node &n, const std::string &op, TV first, TV second,
                const Node &lhsNode, const Node &rhsNode, Type expected) {
  auto ops = std::make_optional(std::make_pair(first, second));
  if (auto lic = floatLicence(ops->first.type, ops->second.type))
    return genLicensedArith(n, op, *lic, ops->first, ops->second);
  if (mlir::isa<RecordType>(ops->first.type) ||
      mlir::isa<RecordType>(ops->second.type))
    return genRecordArith(n, op, ops->first, lhsNode, ops->second, rhsNode);
  if (isFloat(ops->first.type) || isFloat(ops->second.type))
    return genFloatArith(n, op, ops->first, ops->second);
  if (isExact(ops->first.type) || isExact(ops->second.type))
    return genExactArith(n, op, ops->first, ops->second, lhsNode, rhsNode);
  // A spec function's `int` result, or another exact context, takes
  // the exact value: `b * 16` with a range-typed `b` cannot overflow.
  if (isExact(expected) &&
      (op == "+" || op == "-" || op == "*" || op == "/" || op == "%") &&
      mlir::isa<IntType>(ops->first.type) &&
      mlir::isa<IntType>(ops->second.type)) {
    R l2 = coerce(ops->first, expected, lhsNode);
    if (!l2)
      return std::nullopt;
    return genExactArith(n, op, *l2, ops->second, lhsNode, rhsNode);
  }
  // Arithmetic happens at the join of the operand types and, when the
  // context expects a wider integer, at that type: `dst.[i] <- src.[i] * 3`
  // with u8 `src` and u16 `dst` multiplies at u16.
  TV lhs = ops->first, rhs = ops->second;
  // A shift happens at the type of the value shifted, widened to what
  // the context expects; the amount keeps its own type.
  if (isShift(op))
    return genShift(n, op, lhs, rhs, lhsNode, expected);
  if (op != "+|" && op != "-|")
    if (auto lt = mlir::dyn_cast<IntType>(lhs.type))
      if (auto rt = mlir::dyn_cast<IntType>(rhs.type))
        if (Type t = exactArithType(n, arithMnemonic(op), lt, rt, expected))
          return TV{createArith(loc(n), op, t, lhs.value, rhs.value), t};
  // A literal that does not fit the range it is beside has nothing to
  // wrap, saturate or trap at unless the context gives a type.
  if (!contract_ && !ghost_ && arithMode() != OverflowMode::proof && !expected)
    for (auto [lit, other] :
         {std::pair{&lhsNode, rhs.type}, std::pair{&rhsNode, lhs.type}})
      if (std::optional<llvm::APInt> v = literalValue(*lit);
          v && isRangeTyped(other) && !mlir::cast<IntType>(other).contains(*v))
        return fail(*lit, cat(llvm::toString(*v, 10, true), " does not fit in ",
                              typeName(other),
                              ", where this arithmetic happens; give the "
                              "result a type, as in 'let y : u32 = ...'"));
  if (auto want = mlir::dyn_cast_or_null<IntType>(expected)) {
    auto lt = mlir::dyn_cast<IntType>(lhs.type);
    auto rt = mlir::dyn_cast<IntType>(rhs.type);
    if (lt && rt) {
      IntType j = join(join(lt, rt), want);
      R l2 = coerce(lhs, j, lhsNode);
      R r2 = coerce(rhs, j, rhsNode);
      if (!l2 || !r2)
        return std::nullopt;
      lhs = *l2;
      rhs = *r2;
    }
  }
  auto u = unify(lhs, rhs, n, op, lhsNode, rhsNode);
  if (!u)
    return std::nullopt;
  Value a = u->first.value, c = u->second.value;
  Type t = u->first.type;
  return TV{createArith(loc(n), op, t, a, c), t};
}

llvm::StringRef Gen::arithMnemonic(const std::string &op) {
  return op == "+"    ? "add"
         : op == "-"  ? "sub"
         : op == "*"  ? "mul"
         : op == "/"  ? "div"
         : op == "&"  ? "band"
         : op == "|"  ? "bor"
         : op == "^"  ? "bxor"
         : op == "<<" ? "shl"
         : op == ">>" ? "shr"
                      : "rem";
}

// `a op c` as a value of type `t`, in the overflow mode written here.
Value Gen::createArith(Location l, const std::string &op, Type t, Value a,
                       Value c) {
  OverflowMode m =
      op == "+|" || op == "-|" ? OverflowMode::saturate : arithMode();
  auto mode = OverflowModeAttr::get(&ctx_, m);
  Value v;
  if (op == "+" || op == "+|")
    v = create<AddOp>(l, t, a, c, mode);
  else if (op == "-" || op == "-|")
    v = create<SubOp>(l, t, a, c, mode);
  else if (op == "*")
    v = create<MulOp>(l, t, a, c, mode);
  else if (op == "/")
    v = create<DivOp>(l, t, a, c, mode);
  else if (op == "&")
    v = create<BAndOp>(l, t, a, c, mode);
  else if (op == "|")
    v = create<BOrOp>(l, t, a, c, mode);
  else if (op == "^")
    v = create<BXorOp>(l, t, a, c, mode);
  else if (op == "<<")
    v = create<ShlOp>(l, t, a, c, mode);
  else if (op == ">>")
    v = create<ShrOp>(l, t, a, c, mode);
  else
    v = create<RemOp>(l, t, a, c, mode);
  return v;
}

// `abort ()`: proved unreachable. In a context that wants a value it has
// that type, though it never produces one.
R Gen::genAbort(const Node &n, Type expected) {
  Location l = loc(n);
  if (!expected || isUnit(expected)) {
    create<AbortOp>(l, mlir::TypeRange{});
    return unit();
  }
  // A record, such as a map's entry from a box's stub, is a value of
  // its type all the same; codegen fills it with zeros before the trap.
  if (!mlir::isa<IntType>(expected) && !isBool(expected) &&
      !mlir::isa<RecordType>(expected))
    return fail(n, cat("'abort' where a ", typeName(expected),
                       " is expected is not supported yet"));
  auto op = create<AbortOp>(l, mlir::TypeRange{expected});
  return TV{op->getResult(0), expected};
}

// `~x`: every bit of x's representation flipped. On an unsigned type that
// is `max - x` at x's machine width; on a signed one, `-1 - x`.
R Gen::genBNot(const Node &n, const Node &operand, Type expected) {
  R v = genExpr(operand, expected);
  if (!v)
    return v;
  auto t = mlir::dyn_cast<IntType>(v->type);
  if (!t)
    return fail(n, cat("'~' needs an integer, found ", typeName(v->type)));
  Location l = loc(n);
  auto mode = OverflowModeAttr::get(&ctx_, overflow_);
  if (t.isSigned()) {
    llvm::APInt m1 = llvm::APInt::getAllOnes(kWidth);
    auto kt = IntType::get(&ctx_, m1, m1);
    Value k = create<ConstantOp>(
        l, kt, b_.getIntegerAttr(b_.getIntegerType(kWidth), m1));
    Value r = create<SubOp>(l, t, k, v->value, mode);
    return TV{r, t};
  }
  llvm::APInt ones = llvm::APInt::getMaxValue(t.getStorageWidth()).zext(kWidth);
  auto full = IntType::get(&ctx_, llvm::APInt(kWidth, 0), ones);
  Value k = create<ConstantOp>(
      l, full, b_.getIntegerAttr(b_.getIntegerType(kWidth), ones));
  Value r = create<BXorOp>(l, full, v->value, k, mode);
  return TV{r, full};
}

// `clz x`, `ctz x`, `popcount x`, `bswap x`, `rotl x n` and `rotr x n`
// work on the storage bits of an unsigned operand (docs/stdlib.md, group
// 2). Their result types are exact: [0, w] for the counts, and the whole
// w-bit unsigned type for the others.
R Gen::genBitBuiltin(const Node &n, const std::string &name) {
  bool rotate = name == "rotl" || name == "rotr";
  size_t argc = n.kids.size() - 1;
  if (argc != (rotate ? 2u : 1u))
    return fail(n, cat("'", name, "' takes ",
                       (rotate ? "two arguments" : "one argument")));
  R v = genExpr(*n.kids[1], Type());
  if (!v)
    return v;
  auto t = mlir::dyn_cast<IntType>(v->type);
  if (!t || t.getLo().isNegative())
    return fail(*n.kids[1], cat("'", name,
                                "' needs an unsigned integer, "
                                "found ",
                                typeName(v->type)));
  unsigned w = t.getStorageWidth();
  Location l = loc(n);
  llvm::APInt zero(kWidth, 0);
  if (name == "clz" || name == "ctz" || name == "popcount") {
    auto rt = IntType::get(&ctx_, zero, llvm::APInt(kWidth, w));
    Value r;
    if (name == "clz")
      r = create<ClzOp>(l, rt, v->value);
    else if (name == "ctz")
      r = create<CtzOp>(l, rt, v->value);
    else
      r = create<PopcountOp>(l, rt, v->value);
    return TV{r, rt};
  }
  auto full =
      IntType::get(&ctx_, zero, llvm::APInt::getMaxValue(w).zext(kWidth));
  if (name == "bswap")
    return TV{create<BSwapOp>(l, full, v->value), full};
  R amount = genExpr(*n.kids[2], Type());
  if (!amount)
    return amount;
  if (!mlir::isa<IntType>(amount->type))
    return fail(*n.kids[2], cat("'", name, "' needs an integer amount, found ",
                                typeName(amount->type)));
  Value r = name == "rotl"
                ? Value(create<RotlOp>(l, full, v->value, amount->value))
                : Value(create<RotrOp>(l, full, v->value, amount->value));
  return TV{r, full};
}

// `moved s.[i]` in a contract (#1227): whether the element in slot `i`
// was moved out of it. Only an element that is linear or has a drop and
// holds no slices has such a state; one that owns slices says so by
// their lengths (ADR 0048, section 6).
R Gen::genMovedExpr(const Node &n) {
  const Node &place = *n.kids[1];
  if (!contract_ && !ghost_)
    return fail(n, "'moved' as a test is for contracts");
  if (place.kind != NodeKind::Index || place.kids[1]->kind == NodeKind::Range)
    return fail(place, "'moved' tests one element of a buffer, as in "
                       "'moved s.[i]'");
  R buf = genExpr(*place.kids[0], Type());
  if (!buf)
    return buf;
  Type elem;
  if (auto st = mlir::dyn_cast<SliceType>(buf->type))
    elem = st.getElementType();
  else if (auto at = mlir::dyn_cast<ArrayType>(buf->type))
    elem = at.getElementType();
  if (!elem)
    return fail(place, "'moved' tests an element of a buffer");
  // A type parameter's element, in a generic body proved once, may be
  // linear at an instance, so it may be tested too. Its stand-in is a
  // record with no fields, and so is one an importer makes of it again.
  auto rt = mlir::dyn_cast<RecordType>(elem);
  // At an instance of such a generic the element may be any type: a
  // copied one's slot state is ghost state its generic's contracts keep,
  // and one that owns slices keeps it on its first leaf (#1141).
  bool param = standIns_.contains(elem) || inInstance_ ||
               (rt && rt.getFieldNames().empty() &&
                !llvm::StringRef(rt.getName()).contains('.'));
  // A loop over a call that reaches a static asks it of the static's own
  // slot (prepareStatics), which has one wherever a state's does (#2053).
  bool slot = hasFlag(n, kHeldState) ? stateHasSlot(elem) : hasSlotState(elem);
  if (!param && !slot)
    return fail(place, cat("only an element that is @linear or has a 'drop', "
                           "and holds no slices, is moved out of its slot; ",
                           typeName(elem), " is not"));
  std::optional<Value> idx = genIndexValue(*place.kids[1]);
  if (!idx)
    return std::nullopt;
  Value v = create<MovedOp>(loc(n), b_.getI1Type(), buf->value, *idx);
  return TV{v, types_.boolType()};
}

R Gen::genModeExpr(const Node &n, Type expected) {
  auto m = symbolizeOverflowMode(n.kids[1]->text);
  if (!m)
    return fail(*n.kids[1], "unknown overflow mode");
  OverflowMode saved = overflow_;
  bool savedStated = modeStated_;
  const Node *savedNode = statedNode_;
  std::optional<OverflowMode> savedMode = statedMode_;
  overflow_ = *m;
  modeStated_ = true;
  statedNode_ = n.kids[2].get();
  statedMode_ = *m;
  R r = genExpr(*n.kids[2], expected);
  overflow_ = saved;
  modeStated_ = savedStated;
  statedNode_ = savedNode;
  statedMode_ = savedMode;
  return r;
}

std::optional<Gen::BinaryParts> Gen::binaryParts(const Node &m) {
  if (unmoveAt_.count(&m) || (spread_ && spread_->compounds.count(&m)) ||
      (!frames_.empty() && frames_.back().tails.count(&m)))
    return std::nullopt;
  if (m.kind == NodeKind::Binary && m.kids.size() == 2)
    return BinaryParts{m.text, m.kids[0].get(), m.kids[1].get()};
  if (m.kind != NodeKind::Apply || !m.flags.empty() || m.kids.size() != 3 ||
      m.kids[0]->kind != NodeKind::Name)
    return std::nullopt;
  const Node &f = *m.kids[0];
  const char *o = builtinOperator(f.text);
  if (!o)
    return std::nullopt;
  if (f.flags != "prelude" &&
      (!f.flags.empty() || lookup(f.text) || !overloadSet(f.text).empty() ||
       findHof(f.text) != hofs_.end() || collectiveSig(f.text) ||
       types_.isCtorName(f.text) || isAtomicBuiltin(f.text)))
    return std::nullopt;
  return BinaryParts{o, m.kids[1].get(), m.kids[2].get()};
}

// `m`'s operands when it is `l op r` (binaryParts).
std::optional<std::pair<const Node *, const Node *>>
Gen::logicOperands(const Node &m, const std::string &op) {
  auto p = binaryParts(m);
  if (!p || p->op != op)
    return std::nullopt;
  return std::make_pair(p->lhs, p->rhs);
}

// A chain of one of `&&` and `||`, such as a metaprogram's conjunction of
// thousands of facts (a litmus test's, src/syntax/Prelude.cpp) or the
// parser's `a && b && c`, nested on the right. Recursing through genExpr
// took kilobytes of stack a link and overflowed it (#642), so the links
// are walked with explicit stacks instead.
R Gen::genLogicChain(const Node &n, const std::string &op, const Node &lhsNode,
                     const Node &rhsNode) {
  auto operand = [&](const Node &e) -> R {
    R v = genExpr(e, boolType());
    if (!v)
      return v;
    if (!isBool(v->type))
      return fail(
          e, cat("'", op, "' needs bool operands, found ", typeName(v->type)));
    return v;
  };
  // What genExpr does on entry, for a link it no longer visits.
  auto enter = [&](const Node &link) {
    lent_.erase(&link);
    writable_.erase(&link);
  };
  if (!contract_ && (op == "&&" || op == "||"))
    return genShortCircuit(n, op, lhsNode, rhsNode, operand, enter);
  if (!contract_ && op == "==>")
    return genImplies(n, lhsNode, rhsNode, operand, enter);
  // In a contract they are plain `arith` logic, as `<==>` is in code,
  // made in the order and to the tree the recursion made, so the solver
  // sees the same terms.
  struct Item {
    bool combine;
    const Node *node;
  };
  std::vector<Item> todo{{true, &n}, {false, &rhsNode}, {false, &lhsNode}};
  std::vector<Value> vals;
  while (!todo.empty()) {
    Item it = todo.back();
    todo.pop_back();
    if (!it.combine) {
      if (auto inner = logicOperands(*it.node, op)) {
        enter(*it.node);
        todo.push_back({true, it.node});
        todo.push_back({false, inner->second});
        todo.push_back({false, inner->first});
        continue;
      }
      R v = operand(*it.node);
      if (!v)
        return v;
      vals.push_back(v->value);
      continue;
    }
    Value c = vals.back();
    vals.pop_back();
    Value a = vals.back();
    vals.pop_back();
    Location l = loc(*it.node);
    if (op == "&&")
      vals.push_back(create<mlir::arith::AndIOp>(l, a, c));
    else if (op == "||")
      vals.push_back(create<mlir::arith::OrIOp>(l, a, c));
    else if (op == "==>")
      vals.push_back(implies(l, a, c));
    else
      vals.push_back(
          create<mlir::arith::CmpIOp>(l, mlir::arith::CmpIPredicate::eq, a, c));
  }
  return TV{vals.back(), boolType()};
}

// `&&`, `||` and `==>` short-circuit in code, so they lower to `scf.if`.
// In contracts, which have no effects, they are plain `arith` logic, as
// `<==>` always is.
R Gen::genLogic(const Node &n, const std::string &op, const Node &lhsNode,
                const Node &rhsNode) {
  return genLogicChain(n, op, lhsNode, rhsNode);
}

// Creates `scf.if` and moves the prepared blocks into its regions.
mlir::scf::IfOp Gen::makeIf(Location l, mlir::TypeRange types, Value cond,
                            std::unique_ptr<Block> thenBlock,
                            std::unique_ptr<Block> elseBlock) {
  auto op = create<mlir::scf::IfOp>(l, types, cond,
                                    /*withElseRegion=*/true);
  op.getThenRegion().getBlocks().clear();
  op.getThenRegion().push_back(thenBlock.release());
  op.getElseRegion().getBlocks().clear();
  op.getElseRegion().push_back(elseBlock.release());
  // A branch in a contract, such as a postcondition's `match`, never
  // runs: codegen erases it with its contract even when it calls a
  // function it cannot see is pure, such as a concept's `same`.
  if (contract_)
    op->setAttr("pia.in_contract", b_.getUnitAttr());
  return op;
}

R Gen::genNeg(const Node &n, Type expected) {
  const Node &operand = *n.kids[0];
  if (operand.kind == NodeKind::FloatLit)
    return genRealConst(n, operand.text, true, expected);
  if (operand.kind == NodeKind::IntLit)
    if (Type ft = floatSuffix(operand.text))
      return genFloatConst(n, operand.text, true, ft);
  if (operand.kind == NodeKind::IntLit && !isExact(expected)) {
    auto lit = sema::parseIntLiteral(operand.text);
    if (!lit)
      return fail(operand, "invalid integer literal");
    return genIntConst(n, -lit->value, lit->suffix, expected);
  }
  markOperand(operand);
  R v = genExpr(operand, expected);
  if (!v)
    return v;
  // IEEE negation flips the sign, so -0.0 and 0.0 differ and it is exact.
  if (isFloat(v->type))
    return TV{create<mlir::arith::NegFOp>(loc(n), v->value), v->type};
  if (auto lic = floatLicence(v->type)) {
    auto x = licensedOperand(n, "-", *lic, *v);
    Value neg = create<mlir::arith::NegFOp>(loc(n), x->value);
    return TV{create<RecordOp>(loc(n), lic->record, mlir::ValueRange{neg})
                  .getResult(),
              lic->record};
  }
  if (isExact(v->type)) {
    TV zero = exactConst(loc(n), v->type, "0");
    return TV{create<ExactSubOp>(loc(n), v->type, zero.value, v->value),
              v->type};
  }
  auto t = mlir::dyn_cast<IntType>(v->type);
  if (!t)
    return fail(
        n, cat("'-' needs an integer or a float, found ", typeName(v->type)));
  // The negation of a range type's value has the exact range too (#151).
  if (exactRanges() && isRangeTyped(t))
    if (Type nt = within64(-widen(t.getHi()), -widen(t.getLo()), true)) {
      Type none =
          IntType::get(&ctx_, llvm::APInt(kWidth, 0), llvm::APInt(kWidth, 0));
      Value z = create<ConstantOp>(
          loc(n), none, b_.getIntegerAttr(b_.getIntegerType(kWidth), 0));
      return TV{createArith(loc(n), "-", nt, z, v->value), nt};
    }
  if (!t.contains(llvm::APInt(kWidth, 0)))
    return fail(n, cat("cannot negate a value of ", typeName(t),
                       ", whose range does not include 0"));
  Value zero = create<ConstantOp>(
      loc(n), t, b_.getIntegerAttr(b_.getIntegerType(kWidth), 0));
  Value r = create<SubOp>(loc(n), t, zero, v->value,
                          OverflowModeAttr::get(&ctx_, arithMode()));
  return TV{r, t};
}

// The integer type that `a`, the argument of `min a` or `max a`, names,
// or null if it names no integer type: a value, a function or nothing.
// A name as written, or one a quote made. A quote's names carry
// "toplevel" or "prelude" and never resolve to a local at the expansion
// site (docs/meta.md, "Hygiene"), so only a written name can be one.
bool Gen::boundName(const Node &n) {
  if (n.kind != NodeKind::Name)
    return false;
  if (n.flags.empty())
    return !lookup(n.text);
  return n.flags == "toplevel" || n.flags == "prelude";
}

Type Gen::boundOperandType(const Node &a) {
  if (!boundName(a))
    return {};
  // A type parameter is its generic's own, whatever functions the module that
  // uses the generic names (#2602).
  if (Type t = types_.typeParam(a.text))
    return t;
  if (!overloadSet(a.text).empty())
    return {};
  auto name = syntax::makeNode(NodeKind::TypeName, a.loc, a.text);
  size_t errors = diags_.count();
  Type t = types_.resolve(*name);
  diags_.truncate(errors);
  return t;
}

// `min t` and `max t`: the bounds of the integer type `t` (ADR 0059).
// They overload Pia.Core.Order's `min a b` and `max a b` by their one
// argument being a type, so they are folded here, before overload
// resolution sees a type where it expects a value. The result is the
// bound as a literal, which takes its context's type like any literal,
// so `ensures a * b > max u16 ==> ...` reads exactly as the number did.
// Each bound comes from the type as Sema resolved it, so `max usize`
// follows the pointer width that the target's model gives usize.
std::optional<R> Gen::genTypeBound(const Node &n, Type expected) {
  if (n.kids.size() != 2)
    return std::nullopt;
  const Node &f = *n.kids[0];
  if (!boundName(f) || (f.text != "min" && f.text != "max"))
    return std::nullopt;
  const Node &a = *n.kids[1];
  Type t = boundOperandType(a);
  if (!t)
    return std::nullopt;
  auto it = mlir::dyn_cast<IntType>(t);
  if (!it)
    return fail(a, cat("'", f.text, " ", a.text,
                       "' needs an integer type, "
                       "and '",
                       a.text, "' is not one"));
  llvm::APInt bound = f.text == "min" ? it.getLo() : it.getHi();
  bool negative = bound.isNegative();
  llvm::APInt magnitude = negative ? -bound : bound;
  auto lit = syntax::makeNode(NodeKind::IntLit, n.loc,
                              llvm::toString(magnitude, 10, false));
  // Beside a range type, the bound has its own value's range, as a
  // literal has: `x + max u8` with `x : int{0..99}` (#151).
  if (operands_.count(&n) && !contract_ && !ghost_ && isRangeTyped(expected))
    expected = IntType::get(&ctx_, bound, bound);
  if (!negative)
    return genInstead(n, std::move(lit), expected);
  auto neg = syntax::makeNode(NodeKind::Neg, n.loc);
  neg->add(std::move(lit));
  return genInstead(n, std::move(neg), expected);
}

// `eps t` and `tiny t` of a float type (ADR 0038): the unit roundoff,
// 2^-24 for f32 and 2^-53 for f64, and the absolute error of rounding in
// the subnormal range, half the smallest subnormal, 2^-150 and 2^-1075.
// Like `min t` they name a fact about the type, so they are folded to
// exact `real` constants here. A program's own `eps` or `tiny` wins.
std::optional<R> Gen::genFloatBound(const Node &n) {
  if (n.kids.size() != 2)
    return std::nullopt;
  const Node &f = *n.kids[0];
  if (!boundName(f) || (f.text != "eps" && f.text != "tiny") ||
      !overloadSet(f.text).empty())
    return std::nullopt;
  Type t = boundOperandType(*n.kids[1]);
  if (!t)
    return std::nullopt;
  if (!isFloat(t))
    return fail(*n.kids[1], cat("'", f.text, " ", n.kids[1]->text,
                                "' needs a float type, f32 or f64"));
  bool f32 = t.isF32();
  unsigned shift = f.text == "eps" ? (f32 ? 24 : 53) : (f32 ? 150 : 1075);
  llvm::APInt den = llvm::APInt::getOneBitSet(shift + 1, shift);
  std::string text = cat("1/", llvm::toString(den, 10, false));
  Type real = RealType::get(&ctx_);
  return TV{create<ExactConstantOp>(loc(n), real, b_.getStringAttr(text)),
            real};
}

// `finite x`: x is neither infinite nor NaN, so its exponent bits are
// not all ones. Written over `to_bits`, so it is exact in proofs and
// compiles to two instructions in code.
R Gen::genFinite(const Node &n, const Node &arg) {
  R v = genExpr(arg, Type());
  if (!v)
    return v;
  if (auto raw = unwrapDistinct(loc(n), *v, /*wantFloat=*/true))
    v = raw;
  if (!isFloat(v->type))
    return fail(arg,
                cat("'finite' takes an f32 or f64, found ", typeName(v->type)));
  Location l = loc(n);
  Type t = bitsOf(v->type);
  llvm::APInt mask = v->type.isF32()
                         ? llvm::APInt(kWidth, 0x7f800000u)
                         : llvm::APInt(kWidth, 0x7ff0000000000000ull);
  Value exp = create<ConstantOp>(
      l, t, b_.getIntegerAttr(b_.getIntegerType(kWidth), mask));
  Value bits = create<ToBitsOp>(l, t, v->value);
  // The mask keeps bits in range, so nothing can overflow.
  auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
  Value masked = exactWrap(create<BAndOp>(l, t, bits, exp, wrap));
  return TV{cmp(l, CmpPredicate::ne, masked, exp), boolType()};
}

// `to_real x`: the real value of a float (ADR 0038). Spec-only, like
// every `real`; for an infinity or NaN it is some real, unknown, so a
// contract says `finite x` first.
R Gen::genToReal(const Node &n, const Node &arg) {
  R v = genExpr(arg, Type());
  if (!v)
    return v;
  if (auto raw = unwrapDistinct(loc(n), *v, /*wantFloat=*/true))
    v = raw;
  if (!isFloat(v->type))
    return fail(arg,
                cat("'to_real' takes an f32 or f64, found ", typeName(v->type),
                    "; an integer converts with 'real x'"));
  Type real = RealType::get(&ctx_);
  return TV{create<ExactConvertOp>(loc(n), real, v->value), real};
}

// What syntax::takeNamedStates makes of the uses of a state with a name of its
// own (ADR 0144, section 3), of the value that holds every name's.
R Gen::genNames(const Node &n, Type expected) {
  const std::string &what = n.kids[0]->text;
  auto operand = [&](size_t i, Type t) -> R {
    R v = genExpr(*n.kids[i], t);
    return v && t ? coerce(*v, t, *n.kids[i]) : v;
  };
  if (what == syntax::kNamesFill) {
    auto names = mlir::dyn_cast_or_null<NamesType>(expected);
    if (!names)
      return fail(n, "a state with a name cannot start here");
    R v = operand(1, names.getValueType());
    if (!v)
      return v;
    return TV{create<NamesFillOp>(loc(n), names, v->value), names};
  }
  R held = operand(1, Type());
  if (!held)
    return held;
  auto names = mlir::dyn_cast<NamesType>(held->type);
  if (!names)
    return fail(*n.kids[1], "this is not a state with a name");
  if (what == syntax::kNamesFresh) {
    if (!freshOk_)
      return fail(n, "'fresh' picks a name for a spec local, as in 'let spec "
                     "i : int = fresh line in ...'; a contract says "
                     "'unused k' of one");
    return TV{create<NamesFreshOp>(loc(n), held->value),
              UnboundedIntType::get(&ctx_)};
  }
  R id = operand(2, UnboundedIntType::get(&ctx_));
  if (!id)
    return id;
  Type value = names.getValueType();
  if (what == syntax::kNamesAt)
    return TV{create<NamesAtOp>(loc(n), value, held->value, id->value), value};
  R v = operand(3, value);
  if (!v)
    return v;
  return TV{create<NamesPutOp>(loc(n), names, held->value, id->value, v->value),
            names};
}

// The spec functions a `with f, g` names (ADR 0063), as symbols, or
// nothing after an error.
std::optional<std::vector<std::string>> Gen::revealed(const Node &n) {
  std::vector<std::string> out;
  // A clause has only names; an expression ends with its body.
  size_t names = n.flags == "clause" ? n.kids.size() : n.kids.size() - 1;
  for (size_t i = 0; i < names; ++i) {
    const Node &f = *n.kids[i];
    if (f.kind != NodeKind::Name) {
      fail(f, "'with' takes the names of spec functions, as in 'with f, g'");
      return std::nullopt;
    }
    // An overloaded name, such as a map's `valid` and a set's, reveals
    // every overload that is opaque.
    auto set = overloadSet(f.text);
    bool specs = !set.empty();
    for (const sema::FuncSig *s : set)
      specs &= s->item && hasFlag(*s->item, "spec");
    if (!specs) {
      fail(f, cat("'with' reveals spec functions, and '", f.text,
                  "' is not one (ADR 0063)"));
      return std::nullopt;
    }
    size_t before = out.size();
    for (const sema::FuncSig *s : set)
      if (isOpaqueItem(*s->item))
        out.push_back(s->name);
    if (out.size() == before) {
      fail(f, cat("'", f.text,
                  "' is not @opaque, so its definition is "
                  "always a fact; drop it from 'with'"));
      return std::nullopt;
    }
  }
  return out;
}

// `with f, g in e`: f and g revealed in e only (ADR 0063).
R Gen::genReveal(const Node &n, Type expected) {
  auto fs = revealed(n);
  if (!fs)
    return std::nullopt;
  Location l = loc(n);
  for (const std::string &f : *fs)
    create<contract::RevealOp>(l, f);
  R body = genExpr(*n.kids.back(), expected);
  for (const std::string &f : *fs)
    create<contract::RevealOp>(l, f)->setAttr("pia.end", b_.getUnitAttr());
  return body;
}

// Whether a spec function's definition says @opaque (ADR 0063).
bool Gen::isOpaqueItem(const Node &item) {
  if (item.kids.size() < 2 || item.kids[1]->kind != NodeKind::RetAnnot ||
      item.kids[1]->kids.size() < 2)
    return false;
  for (const syntax::NodePtr &a : item.kids[1]->kids[1]->kids)
    if (a->text == "opaque")
      return true;
  return false;
}

} // namespace pia::irgen
