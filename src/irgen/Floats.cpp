// Gen's methods for floats and conversions.
#include "irgen/Gen.h"

namespace pia::irgen {

// The float type a literal's suffix names, as in `0.5f32` or `1f64`.
Type Gen::floatSuffix(llvm::StringRef text) {
  if (text.starts_with("0x") || text.starts_with("0X"))
    return {};
  if (text.ends_with("f32"))
    return mlir::Float32Type::get(&ctx_);
  if (text.ends_with("f64"))
    return mlir::Float64Type::get(&ctx_);
  return {};
}

// A float literal, rounded to the nearest value of `t` (ties to even), as
// IEEE 754 reads a decimal. One too large for `t`, or one that is not
// zero but rounds to zero, is an error rather than an infinity or a zero.
R Gen::genFloatConst(const Node &n, llvm::StringRef text, bool negate, Type t) {
  auto ft = mlir::cast<mlir::FloatType>(t);
  std::string digits;
  for (char c : text)
    if (!syntax::isDigitSeparator(c))
      digits.push_back(c);
  llvm::StringRef spelling(digits);
  if (floatSuffix(spelling))
    spelling = spelling.drop_back(3);
  llvm::APFloat v(ft.getFloatSemantics());
  auto status =
      v.convertFromString(spelling, llvm::APFloat::rmNearestTiesToEven);
  if (!status) {
    llvm::consumeError(status.takeError());
    return fail(n, cat("invalid float literal '", text.str(), "'"));
  }
  if (*status & llvm::APFloat::opOverflow)
    return fail(n, cat("'", text.str(), "' is too large for ", typeName(t),
                       ", whose largest finite value is ",
                       sema::floatText(
                           llvm::APFloat::getLargest(ft.getFloatSemantics()))));
  if ((*status & llvm::APFloat::opUnderflow) && v.isZero())
    return fail(n, cat("'", text.str(), "' is too small for ", typeName(t),
                       ", where it rounds to zero; write 0.0 for zero"));
  if (negate)
    v.changeSign();
  Value c = create<mlir::arith::ConstantOp>(
      loc(n), mlir::cast<mlir::TypedAttr>(b_.getFloatAttr(ft, v)));
  return TV{c, t};
}

// The field of a distinct type (ADR 0064): `raw#length` of `length`,
// `raw#fast` of an instance `fast<f32>`. None for any other type.
std::optional<std::pair<mlir::StringAttr, Type>> Gen::distinctField(Type t) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt || types_.isVariant(rt) || rt.getFieldNames().size() != 1)
    return std::nullopt;
  llvm::StringRef f = rt.getFieldNames()[0].getValue();
  llvm::StringRef name = rt.getName();
  if (!f.consume_front("raw#") ||
      !(name == f ||
        (name.starts_with(f) && name.drop_front(f.size()).starts_with("<"))))
    return std::nullopt;
  return std::make_pair(rt.getFieldNames()[0], rt.getFieldTypes()[0]);
}

// `u32 l` or `f32 x` of a distinct type over u32 or f32 reads its field,
// with no function of its own (ADR 0064, section 2). `want` says which
// kind of field the conversion unwraps.
std::optional<TV> Gen::unwrapDistinct(Location l, const TV &v, bool wantFloat) {
  auto f = distinctField(v.type);
  if (!f || (wantFloat ? !isFloat(f->second) : !mlir::isa<IntType>(f->second)))
    return std::nullopt;
  return TV{create<FieldOp>(l, f->second, v.value, f->first), f->second};
}

// `length 5` or `fast x`, a distinct type applied to a value of its
// underlying type (ADR 0064): the value in its record, built in place of
// a call of `length#of`, which says no more. So `fast 0.0` is the
// constant a licensed reduction starts from, as the verifier's
// order-free rule for loops needs (ADR 0038, step 4). None when `name`
// is not such a conversion, or has other overloads to choose from.
std::optional<R> Gen::genDistinctMake(const Node &n, const std::string &name,
                                      Type expected) {
  llvm::StringRef base(name);
  if (!base.consume_back("#of") || overloadSet(name).size() != 1)
    return std::nullopt;
  const Node &arg = *n.kids[1];
  if (const sema::Generic *g = types_.generic(base.str())) {
    const Node *body = g->value ? g->value->kids[0].get() : nullptr;
    if (g->params.size() != 1 || (!g->valueTypes.empty() && g->valueTypes[0]) ||
        !body || body->kind != NodeKind::RecordType || body->kids.size() != 1 ||
        body->kids[0]->text != "raw#" + base.str())
      return std::nullopt;
    Type want;
    if (const sema::Instance *in = types_.instanceOf(expected);
        in && in->generic == base && in->args.size() == 1)
      want = in->args[0];
    R v = genExpr(arg, want);
    if (!v)
      return v;
    if (want) {
      v = coerce(*v, want, arg);
      if (!v)
        return v;
    }
    Type rec = types_.instantiate(base.str(), {v->type}, n.loc);
    if (!rec)
      return R(std::nullopt);
    auto rt = mlir::cast<RecordType>(rec);
    return R(
        TV{create<RecordOp>(loc(n), rt, mlir::ValueRange{v->value}).getResult(),
           rec});
  }
  auto f = distinctField(types_.named(base.str()));
  if (!f)
    return std::nullopt;
  R v = genExpr(arg, f->second);
  if (!v)
    return v;
  v = coerce(*v, f->second, arg);
  if (!v)
    return v;
  auto rt = mlir::cast<RecordType>(types_.named(base.str()));
  return R(
      TV{create<RecordOp>(loc(n), rt, mlir::ValueRange{v->value}).getResult(),
         rt});
}

std::optional<Gen::FloatLicence> Gen::floatLicence(Type t) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt || rt.getFieldTypes().size() != 1)
    return std::nullopt;
  unsigned bits = types_.floatLicence(rt.getName().str());
  if (!bits)
    return std::nullopt;
  auto flags = mlir::arith::FastMathFlags::none;
  if (bits & sema::TypeResolver::kReassoc)
    flags = flags | mlir::arith::FastMathFlags::reassoc;
  if (bits & sema::TypeResolver::kContract)
    flags = flags | mlir::arith::FastMathFlags::contract;
  return FloatLicence{rt, rt.getFieldTypes()[0], flags};
}

std::optional<Gen::FloatLicence> Gen::floatLicence(Type a, Type c) {
  if (auto x = floatLicence(a))
    return x;
  return floatLicence(c);
}

// A licensed value's float, or a float of its field's type as it is.
std::optional<TV> Gen::licensedOperand(const Node &n, const std::string &op,
                                       const FloatLicence &lic, const TV &v) {
  if (v.type == lic.field)
    return v;
  if (v.type != Type(lic.record)) {
    fail(n, cat("'", op, "' needs operands of one type, found ",
                typeName(v.type), " with ", typeName(lic.record)));
    return std::nullopt;
  }
  Location l = loc(n);
  auto name = lic.record.getFieldNames()[0];
  return TV{create<FieldOp>(l, lic.field, v.value, name), lic.field};
}

// `a + b` on values of a licensed type, `fast f32`: one float operation
// on their fields carrying the type's flags, so the verifier sees the
// operation itself, as in an `@fp` function, and LLVM's reordering of
// it is within the bounds proved (ADR 0038, step 4). A literal operand
// is of the field's type. Comparisons are IEEE's, unlicensed.
R Gen::genLicensedArith(const Node &n, const std::string &op,
                        const FloatLicence &lic, TV a, TV c) {
  auto x = licensedOperand(n, op, lic, a);
  auto y = licensedOperand(n, op, lic, c);
  if (!x || !y)
    return std::nullopt;
  if (isComparison(op))
    return genFloatCmp(n, op, *x, *y);
  auto saved = fpFlags_;
  fpFlags_ = fpFlags_ | lic.flags;
  R v = genFloatArith(n, op, *x, *y);
  fpFlags_ = saved;
  if (!v)
    return v;
  return TV{create<RecordOp>(loc(n), lic.record, mlir::ValueRange{v->value})
                .getResult(),
            lic.record};
}

// `+ - * /` on two floats of one type, each one IEEE operation, unless
// the function's `@fp` licence lets codegen reorder or fuse it. A
// contract is the specification, so it is always strict.
R Gen::genFloatArith(const Node &n, const std::string &op, TV a, TV c) {
  if (a.type != c.type)
    return fail(n, cat("'", op, "' needs operands of one type, found ",
                       typeName(a.type), " and ", typeName(c.type),
                       floatMixHint(a.type, c.type)));
  Location l = loc(n);
  auto fm = mlir::arith::FastMathFlagsAttr::get(
      &ctx_, contract_ || ghost_ ? mlir::arith::FastMathFlags::none : fpFlags_);
  Value v;
  if (op == "+")
    v = create<mlir::arith::AddFOp>(l, a.value, c.value, fm);
  else if (op == "-")
    v = create<mlir::arith::SubFOp>(l, a.value, c.value, fm);
  else if (op == "*")
    v = create<mlir::arith::MulFOp>(l, a.value, c.value, fm);
  else if (op == "/")
    v = create<mlir::arith::DivFOp>(l, a.value, c.value, fm);
  else
    return fail(n, cat("'", op, "' is not defined on ", typeName(a.type),
                       "; floats have + - * /, negation and comparisons"));
  return TV{v, a.type};
}

// A comparison of two floats as IEEE 754 defines it: NaN is unordered,
// so every comparison with it is false except `<>`, and -0.0 = 0.0.
R Gen::genFloatCmp(const Node &n, const std::string &op, TV a, TV c) {
  if (a.type != c.type)
    return fail(n, cat("'", op, "' needs operands of one type, found ",
                       typeName(a.type), " and ", typeName(c.type),
                       floatMixHint(a.type, c.type)));
  using P = mlir::arith::CmpFPredicate;
  P p = op == "="    ? P::OEQ
        : op == "<>" ? P::UNE
        : op == "<"  ? P::OLT
        : op == "<=" ? P::OLE
        : op == ">"  ? P::OGT
                     : P::OGE;
  auto cmp = create<mlir::arith::CmpFOp>(loc(n), p, a.value, c.value);
  // For the verifier's floatCompares.
  if (contract_)
    cmp->setAttr("pia.in_contract", b_.getUnitAttr());
  return TV{cmp, boolType()};
}

// What to write when a float meets an integer or a real.
std::string Gen::floatMixHint(Type a, Type c) {
  Type other = isFloat(a) ? c : a;
  if (mlir::isa<IntType>(other))
    return "; a float literal has a decimal point, such as 2.0, and an "
           "integer converts to a float only explicitly, as in 'f32 n'";
  if (mlir::isa<RealType>(other))
    return "; a real is spec-only, and a float literal in code has the "
           "suffix f32 or f64, such as 0.5f32";
  return "";
}

// `+ - *` on `int` and `real`, and `/` on `real`: exact, so there is
// nothing to overflow (ADR 0036).
R Gen::genExactArith(const Node &n, const std::string &op, TV lhs, TV rhs,
                     const Node &lhsNode, const Node &rhsNode) {
  if (op != "+" && op != "-" && op != "*" && op != "/")
    return fail(n, cat("'", op, "' is not defined on ",
                       typeName(isExact(lhs.type) ? lhs.type : rhs.type),
                       "; int and real have + - * and comparisons, and "
                       "real also has /"));
  auto u = unify(lhs, rhs, n, op, lhsNode, rhsNode);
  if (!u)
    return std::nullopt;
  Type t = u->first.type;
  Value a = u->first.value, c = u->second.value;
  Location l = loc(n);
  Value v;
  if (op == "+")
    v = create<ExactAddOp>(l, t, a, c);
  else if (op == "-")
    v = create<ExactSubOp>(l, t, a, c);
  else if (op == "*")
    v = create<ExactMulOp>(l, t, a, c);
  else if (mlir::isa<RealType>(t))
    v = create<ExactDivOp>(l, t, a, c);
  else
    return fail(n, "'/' is not defined on int; convert to real with "
                   "'real x' to divide");
  return TV{v, t};
}

// `f32 x` and `f64 x`: an integer as the nearest float (ties to even),
// or a float of the other width, widened exactly or narrowed to nearest.
// A float literal is read as the target type directly, so `f32 0.1` is
// the f32 nearest 0.1, not the f64 nearest it rounded again.
R Gen::genToFloat(const Node &n, const std::string &to, const Node &arg) {
  Type target = types_.builtin(to);
  if (arg.kind == NodeKind::FloatLit ||
      (isLiteral(arg) && arg.kind == NodeKind::Neg &&
       arg.kids[0]->kind == NodeKind::FloatLit))
    return genExpr(arg, target);
  R v = genExpr(arg, Type());
  if (!v)
    return v;
  Location l = loc(n);
  if (auto raw = unwrapDistinct(l, *v, /*wantFloat=*/true))
    v = raw;
  if (v->type == target)
    return v;
  if (mlir::isa<IntType>(v->type))
    return TV{create<IntToFloatOp>(l, target, v->value), target};
  if (isFloat(v->type)) {
    unsigned from = v->type.getIntOrFloatBitWidth();
    if (from < target.getIntOrFloatBitWidth())
      // Without the flags, the only builder that takes (type, value) is
      // the deprecated attribute-list one, which -Werror refuses.
      return TV{create<mlir::arith::ExtFOp>(l, target, v->value,
                                            mlir::arith::FastMathFlagsAttr()),
                target};
    return TV{create<mlir::arith::TruncFOp>(l, target, v->value), target};
  }
  return fail(arg, cat("'", to, "' converts an integer or a float, not ",
                       typeName(v->type)));
}

// `i32 x` of a float: truncated toward zero, as C's cast does. A goal
// that `x` is not NaN and that its truncation fits, so the conversion
// never has C's undefined behaviour. Applied to an integer, a type name
// is not a conversion: an integer widens implicitly, and narrows where a
// narrower type is expected, with its goal.
R Gen::genFromFloat(const Node &n, const std::string &to, const Node &arg) {
  R v = genExpr(arg, Type());
  if (!v)
    return v;
  // `u32 l` of a distinct type over an integer: its field, which widens,
  // or narrows with its goal, to the type applied (ADR 0064, section 2).
  if (auto raw = unwrapDistinct(loc(n), *v, /*wantFloat=*/false))
    return coerce(*raw, types_.builtin(to), arg);
  if (!isFloat(v->type))
    return fail(n, cat("'", to,
                       " x' converts a float to an integer, but "
                       "this is ",
                       typeName(v->type),
                       "; an integer "
                       "converts where a ",
                       to,
                       " is expected, as in 'let y "
                       ": ",
                       to, " = x'"));
  Type target = types_.builtin(to);
  return TV{create<FloatToIntOp>(loc(n), target, v->value), target};
}

// `to_bits x`: a float's IEEE 754 encoding, as an unsigned integer of its
// width. `from_bits u`: the float a u32 or u64 encodes; which one comes
// from a float expected type, or else from the argument's type.
R Gen::genFloatBits(const Node &n, const std::string &fn, const Node &arg,
                    Type expected) {
  Location l = loc(n);
  if (fn == "to_bits") {
    R v = genExpr(arg, Type());
    if (!v)
      return v;
    if (!isFloat(v->type))
      return fail(
          arg, cat("'to_bits' takes an f32 or f64, found ", typeName(v->type)));
    Type t = bitsOf(v->type);
    return TV{create<ToBitsOp>(l, t, v->value), t};
  }
  Type ft = isFloat(expected) ? expected : Type();
  R v = genExpr(arg, ft ? bitsOf(ft) : Type());
  if (!v)
    return v;
  if (!ft) {
    if (v->type == types_.builtin("u32"))
      ft = mlir::Float32Type::get(&ctx_);
    else if (v->type == types_.builtin("u64"))
      ft = mlir::Float64Type::get(&ctx_);
    else
      return fail(arg, cat("'from_bits' takes a u32, for an f32, or a u64, "
                           "for an f64, found ",
                           typeName(v->type),
                           "; give the result a float type, as in 'let x : "
                           "f32 = from_bits u'"));
  }
  R u = coerce(*v, bitsOf(ft), arg);
  if (!u)
    return u;
  return TV{create<FromBitsOp>(l, ft, u->value), ft};
}

// `int x` and `real x`: an integer as an exact int or real.
R Gen::genExactConversion(const Node &n, const std::string &to,
                          const Node &arg) {
  Type target = to == "int" ? Type(UnboundedIntType::get(&ctx_))
                            : Type(RealType::get(&ctx_));
  if (isLiteral(arg))
    return genExpr(arg, target);
  R v = genExpr(arg, Type());
  if (!v)
    return v;
  if (v->type == target)
    return v;
  bool ok =
      mlir::isa<IntType>(v->type) ||
      (mlir::isa<UnboundedIntType>(v->type) && mlir::isa<RealType>(target));
  if (!ok)
    return fail(arg, cat("'", to, "' converts an integer",
                         std::string(to == "real" ? " or an int" : ""),
                         ", not ", typeName(v->type)));
  return TV{create<ExactConvertOp>(loc(n), target, v->value), target};
}

R Gen::genShift(const Node &n, const std::string &op, TV lhs, TV rhs,
                const Node &lhsNode, Type expected) {
  auto lt = mlir::dyn_cast<IntType>(lhs.type);
  auto rt = mlir::dyn_cast<IntType>(rhs.type);
  if (!lt || !rt)
    return fail(n, cat("'", op, "' needs integer operands, found ",
                       typeName(lhs.type), " and ", typeName(rhs.type)));
  // A range type's shift has the exact range of its result, as its other
  // arithmetic does (#151). The amount must be below the width of the
  // value shifted, so that value is widened to what the context expects,
  // and then to hold every amount its type allows, up to 64 bits: `1 << k`
  // with `k : int{0..31}` shifts 32 bits.
  if (isRangeTyped(lt)) {
    auto want = mlir::dyn_cast_or_null<IntType>(expected);
    IntType wide = want ? join(lt, want) : lt;
    if (llvm::APInt most = widen(rt.getHi());
        most.sge(wide.getStorageWidth())) {
      uint64_t bits =
          most.sge(64) ? 64 : llvm::PowerOf2Ceil(most.getZExtValue() + 1);
      wide = join(wide, mlir::cast<IntType>(types_.builtin(
                            cat(wide.isSigned() ? "i" : "u", bits))));
    }
    auto mnemonic = arithMnemonic(op);
    if (Type t = exactArithType(n, mnemonic, lt, rt, expected,
                                wide.getStorageWidth())) {
      R l2 = coerce(lhs, wide, lhsNode);
      if (!l2)
        return std::nullopt;
      return TV{createArith(loc(n), op, t, l2->value, rhs.value), t};
    }
  }
  if (auto want = mlir::dyn_cast_or_null<IntType>(expected)) {
    IntType j = join(lt, want);
    R l2 = coerce(lhs, j, lhsNode);
    if (!l2)
      return std::nullopt;
    lhs = *l2;
    lt = j;
  }
  return TV{createArith(loc(n), op, lt, lhs.value, rhs.value), lt};
}

} // namespace pia::irgen
