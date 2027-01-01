#include "dialect/PiaDialect.h"

#include "llvm/ADT/StringExtras.h"
#include "llvm/Config/llvm-config.h"
#include "llvm/ADT/TypeSwitch.h"
#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/DialectImplementation.h"
#include "mlir/IR/OpImplementation.h"

using namespace mlir;
using namespace pia;

static Type elementTypeOf(Type buffer) {
  if (auto a = dyn_cast<ArrayType>(buffer)) return a.getElementType();
  return cast<SliceType>(buffer).getElementType();
}

// custom<ElementType>: pia.load and pia.store print only the buffer type; the
// element type follows from it, so it is never printed.
static ParseResult parseElementType(OpAsmParser &parser, Type buffer,
                                    Type &element) {
  if (!isa<ArrayType, SliceType>(buffer))
    return parser.emitError(parser.getCurrentLocation(),
                            "expected a !pia.array or !pia.slice type, got ")
           << buffer;
  element = elementTypeOf(buffer);
  return success();
}

static void printElementType(OpAsmPrinter &, Operation *, Type, Type) {}

#include "dialect/PiaDialect.cpp.inc"
#include "dialect/PiaEnums.cpp.inc"

#define GET_TYPEDEF_CLASSES
#include "dialect/PiaTypes.cpp.inc"

#define GET_OP_CLASSES
#include "dialect/Pia.cpp.inc"

namespace {

// Range bounds are compared as 128-bit signed integers.
constexpr unsigned kBoundWidth = 128;

APInt widen(const APInt &v) { return v.sextOrTrunc(kBoundWidth); }

// The smallest and largest values Pia's integer types can hold: i64's
// minimum and u64's maximum.
APInt minBound() { return APInt::getSignedMinValue(64).sext(kBoundWidth); }
APInt maxBound() { return APInt::getMaxValue(64).zext(kBoundWidth); }

// Prints the two 64-bit ranges, whose bounds are long, as `!usize` and
// `!isize`. They are also u64 and i64: Pia's targets are all 64-bit. MLIR
// would add `_` to an alias ending in a digit, so the narrower types keep
// their short `<0, 255>` spelling instead of `!u8_`. Records print as
// their names.
struct PiaOpAsmInterface : public OpAsmDialectInterface {
  using OpAsmDialectInterface::OpAsmDialectInterface;

  AliasResult getAlias(Type type, raw_ostream &os) const override {
    // A record prints as its name: `!pixel`.
    if (auto rec = dyn_cast<RecordType>(type)) {
      os << rec.getName();
      return AliasResult::OverridableAlias;
    }
    auto it = dyn_cast<IntType>(type);
    if (!it) return AliasResult::NoAlias;
    APInt lo = widen(it.getLo()), hi = widen(it.getHi());
    if (lo.isZero() && hi == maxBound()) {
      os << "usize";
      return AliasResult::FinalAlias;
    }
    if (lo == minBound() &&
        hi == APInt::getSignedMaxValue(64).sext(kBoundWidth)) {
      os << "isize";
      return AliasResult::FinalAlias;
    }
    return AliasResult::NoAlias;
  }
};

}  // namespace

//===----------------------------------------------------------------------===//
// Dialect
//===----------------------------------------------------------------------===//

void PiaDialect::initialize() {
  registerTypes();
  addInterfaces<PiaOpAsmInterface>();
  addOperations<
#define GET_OP_LIST
#include "dialect/Pia.cpp.inc"
      >();
}

Operation *PiaDialect::materializeConstant(OpBuilder &builder, Attribute value,
                                           Type type, Location loc) {
  auto intAttr = dyn_cast<IntegerAttr>(value);
  if (!intAttr) return nullptr;
#if LLVM_VERSION_MAJOR >= 21
  if (isa<IntType>(type)) return ConstantOp::create(builder, loc, type, intAttr);
  if (arith::ConstantOp::isBuildableWith(value, type))
    return arith::ConstantOp::create(builder, loc, type, cast<TypedAttr>(value));
#else
  if (isa<IntType>(type)) return builder.create<ConstantOp>(loc, type, intAttr);
  if (arith::ConstantOp::isBuildableWith(value, type))
    return builder.create<arith::ConstantOp>(loc, type, cast<TypedAttr>(value));
#endif
  return nullptr;
}

void PiaDialect::registerTypes() {
  addTypes<
#define GET_TYPEDEF_LIST
#include "dialect/PiaTypes.cpp.inc"
      >();
}

// `{pia.modifiers = "borrowed in mutable"}`: ownership, access, mutability,
// each optional, in that order (docs/grammar.md, ADR 0005).
LogicalResult PiaDialect::verifyRegionArgAttribute(Operation *op, unsigned,
                                                   unsigned argIndex,
                                                   NamedAttribute attr) {
  // `{pia.signed}`: codegen records that an argument's range type was
  // signed once it is lowered to a signless integer (docs/codegen.md).
  if (attr.getName() == "pia.signed") {
    if (isa<UnitAttr>(attr.getValue())) return success();
    return op->emitError() << "'pia.signed' on argument " << argIndex
                           << " must be a unit attribute";
  }
  // `{pia.erased}`: a spec-only argument, which the C entry point leaves
  // out (ADR 0041).
  if (attr.getName() == "pia.erased") {
    if (isa<UnitAttr>(attr.getValue())) return success();
    return op->emitError() << "'pia.erased' on argument " << argIndex
                           << " must be a unit attribute";
  }
  // `{pia.spec_state}`: a spec parameter, which codegen erases (ADR 0058).
  if (attr.getName() == getSpecStateAttrName()) {
    if (isa<UnitAttr>(attr.getValue()))
      return success();
    return op->emitError() << "'" << getSpecStateAttrName() << "' on argument "
                           << argIndex << " must be a unit attribute";
  }
  if (attr.getName() == getLengthOfAttrName()) {
    auto i = dyn_cast<IntegerAttr>(attr.getValue());
    if (i && i.getValue().ult(argIndex)) return success();
    return op->emitError() << "'" << getLengthOfAttrName() << "' on argument "
                           << argIndex << " must name an earlier argument";
  }
  // `{pia.lower_name = "a"}`: the parameter a lowering's `$a` names, which
  // codegen keeps with its argument through the signature rewrites
  // (ADR 0065).
  if (attr.getName() == "pia.lower_name") {
    if (isa<StringAttr>(attr.getValue()))
      return success();
    return op->emitError() << "'pia.lower_name' on argument " << argIndex
                           << " must be a string";
  }
  // `{pia.lower_view = {field, shape, type, text, at, element?}}`: a
  // value of a lowered type, which a lowering splices as a view of its
  // buffer (ADR 0074, section 3).
  if (attr.getName() == "pia.lower_view") {
    auto d = dyn_cast<DictionaryAttr>(attr.getValue());
    if (d && d.getAs<IntegerAttr>("field") &&
        d.getAs<DenseI64ArrayAttr>("shape") && d.getAs<StringAttr>("type") &&
        d.getAs<StringAttr>("text") && d.getAs<StringAttr>("at"))
      return success();
    return op->emitError() << "'pia.lower_view' on argument " << argIndex
                           << " must be a dictionary with field, shape, "
                              "type, text and at";
  }
  // `{pia.lower_threaded}`: an `out` or `inout` value a lowering returns
  // as it came in (ADR 0074, section 3).
  // `{pia.lower_dest}`: the `moved mutable` value a lowering writes its
  // result into and returns (ADR 0074, section 4).
  if (attr.getName() == "pia.lower_dest") {
    if (isa<UnitAttr>(attr.getValue()))
      return success();
    return op->emitError() << "'pia.lower_dest' on argument " << argIndex
                           << " must be a unit attribute";
  }
  // `{pia.lower_access = {path, element, scalar?}}`: how the meaning of
  // a lowering's ops names the parameter's elements in Pia (ADR 0065,
  // section 3).
  if (attr.getName() == "pia.lower_access") {
    auto d = dyn_cast<DictionaryAttr>(attr.getValue());
    if (d && d.getAs<StringAttr>("path") && d.getAs<StringAttr>("element"))
      return success();
    return op->emitError() << "'pia.lower_access' on argument " << argIndex
                           << " must be a dictionary with path and element";
  }
  // `{pia.threaded}`: an `out` or `inout` value the function hands back
  // after its result, which codegen may pass by reference
  // (codegen/ByReference.h).
  if (attr.getName() == "pia.threaded") {
    if (isa<UnitAttr>(attr.getValue()))
      return success();
    return op->emitError() << "'pia.threaded' on argument " << argIndex
                           << " must be a unit attribute";
  }
  // The buffer of a static, which a function takes after its parameters
  // (ADR 0120). The code split from a task leaves it out of the frame (#78).
  if (attr.getName() == "pia.static") {
    if (isa<UnitAttr>(attr.getValue()))
      return success();
    return op->emitError() << "'pia.static' on argument " << argIndex
                           << " must be a unit attribute";
  }
  // Which state that each thread has its own of the buffer is.
  if (attr.getName() == "pia.per_thread") {
    if (isa<StringAttr>(attr.getValue()))
      return success();
    return op->emitError() << "'pia.per_thread' on argument " << argIndex
                           << " must be a string attribute";
  }
  // The buffer of what a generator yields, which only its proof has (#77).
  if (attr.getName() == "pia.sequence") {
    if (isa<UnitAttr>(attr.getValue()))
      return success();
    return op->emitError() << "'pia.sequence' on argument " << argIndex
                           << " must be a unit";
  }
  // `{pia.stores_nothing}`: the function writes to no slice in the argument,
  // a generator's frame (#77).
  if (attr.getName() == "pia.stores_nothing") {
    if (isa<UnitAttr>(attr.getValue()))
      return success();
    return op->emitError() << "'pia.stores_nothing' on argument " << argIndex
                           << " must be a unit";
  }
  // `{pia.may_write}`: a call may write the buffer though the parameter hands
  // none back; of a record, the leaves that it may write (#2180).
  if (attr.getName() == "pia.may_write") {
    if (isa<UnitAttr, DenseI64ArrayAttr>(attr.getValue()))
      return success();
    return op->emitError() << "'pia.may_write' on argument " << argIndex
                           << " must be a unit or a list of leaves";
  }
  // `{pia.public}`: two runs that are told the same have it in common (ADR
  // 0104).
  if (attr.getName() == "pia.public") {
    if (isa<UnitAttr>(attr.getValue()))
      return success();
    return op->emitError() << "'pia.public' on argument " << argIndex
                           << " must be a unit attribute";
  }
  if (attr.getName() == "pia.lower_threaded") {
    if (isa<UnitAttr>(attr.getValue()))
      return success();
    return op->emitError() << "'pia.lower_threaded' on argument " << argIndex
                           << " must be a unit attribute";
  }
  // `{pia.one_address = 1}`: an `option` of a function reference, which
  // the C entry point passes as one address (ADR 0071).
  if (attr.getName() == getOneAddressAttrName()) {
    if (isa<IntegerAttr, DenseI64ArrayAttr>(attr.getValue()))
      return success();
    return op->emitError() << "'" << getOneAddressAttrName() << "' on argument "
                           << argIndex
                           << " must be a tag or pairs of a leaf and a tag";
  }
  if (attr.getName() != getModifiersAttrName())
    return op->emitError() << "unknown pia argument attribute '"
                           << attr.getName() << "'";
  auto str = dyn_cast<StringAttr>(attr.getValue());
  if (!str)
    return op->emitError() << "'" << getModifiersAttrName()
                           << "' on argument " << argIndex
                           << " must be a string";
  SmallVector<StringRef> words;
  llvm::SplitString(str.getValue(), words);
  static const SmallVector<SmallVector<StringRef>, 3> groups = {
      {"borrowed", "moved"}, {"in", "out", "inout"}, {"fixed", "mutable"}};
  size_t group = 0;
  for (StringRef w : words) {
    while (group < groups.size() && !llvm::is_contained(groups[group], w))
      ++group;
    if (group == groups.size())
      return op->emitError()
             << "invalid modifiers \"" << str.getValue() << "\" on argument "
             << argIndex
             << ": expected ownership, access, mutability, in that order";
    ++group;
  }
  return success();
}

//===----------------------------------------------------------------------===//
// IntType
//===----------------------------------------------------------------------===//

Type IntType::parse(AsmParser &parser) {
  SMLoc loc = parser.getCurrentLocation();
  APInt lo, hi;
  if (parser.parseLess())
    return {};
  OptionalParseResult r = parser.parseOptionalInteger(lo);
  if (!r.has_value() || failed(*r))
    return parser.emitError(parser.getCurrentLocation(),
                            "expected the lower bound"),
           Type();
  if (parser.parseComma())
    return {};
  r = parser.parseOptionalInteger(hi);
  if (!r.has_value() || failed(*r))
    return parser.emitError(parser.getCurrentLocation(),
                            "expected the upper bound"),
           Type();
  if (parser.parseGreater())
    return {};
  return parser.getChecked<IntType>(loc, parser.getContext(), widen(lo),
                                    widen(hi));
}

void IntType::print(AsmPrinter &printer) const {
  printer << "<";
  getLo().print(printer.getStream(), /*isSigned=*/true);
  printer << ", ";
  getHi().print(printer.getStream(), /*isSigned=*/true);
  printer << ">";
}

LogicalResult IntType::verify(function_ref<InFlightDiagnostic()> emitError,
                              APInt lo, APInt hi) {
  APInt l = widen(lo), h = widen(hi);
  if (l.sgt(h)) return emitError() << "range lower bound exceeds upper bound";
  if (l.slt(minBound()) || h.sgt(maxBound()))
    return emitError() << "range must lie within [-2^63, 2^64 - 1]";
  return success();
}

bool IntType::isSigned() const { return widen(getLo()).isNegative(); }

bool IntType::contains(const APInt &value) const {
  APInt v = widen(value);
  return widen(getLo()).sle(v) && v.sle(widen(getHi()));
}

bool IntType::fillsStorage() const {
  // As many values as the storage has: `hi - lo` is all ones in its width.
  return (widen(getHi()) - widen(getLo())).isMask(getStorageWidth());
}

unsigned IntType::getStorageWidth() const {
  APInt lo = widen(getLo()), hi = widen(getHi());
  for (unsigned bits : {8u, 16u, 32u, 64u}) {
    APInt min = isSigned() ? APInt::getSignedMinValue(bits).sext(kBoundWidth)
                           : APInt(kBoundWidth, 0);
    APInt max = isSigned() ? APInt::getSignedMaxValue(bits).sext(kBoundWidth)
                           : APInt::getMaxValue(bits).zext(kBoundWidth);
    if (min.sle(lo) && hi.sle(max)) return bits;
  }
  return 64;
}

//===----------------------------------------------------------------------===//
// RecordType
//===----------------------------------------------------------------------===//

// `<"pixel", r : !pia.int<0, 255>, g : !pia.int<0, 255>>`
Type RecordType::parse(AsmParser &parser) {
  SMLoc loc = parser.getCurrentLocation();
  std::string name;
  if (parser.parseLess() || parser.parseString(&name)) return {};
  SmallVector<StringAttr> names;
  SmallVector<Type> types;
  while (succeeded(parser.parseOptionalComma())) {
    std::string field;
    Type type;
    if (parser.parseKeywordOrString(&field) || parser.parseColon() ||
        parser.parseType(type))
      return {};
    names.push_back(StringAttr::get(parser.getContext(), field));
    types.push_back(type);
  }
  // `, spec [1, 3]`: the spec fields' positions (ADR 0058).
  SmallVector<unsigned> spec;
  if (succeeded(parser.parseOptionalKeyword("spec"))) {
    if (parser.parseLSquare())
      return {};
    do {
      unsigned i;
      if (parser.parseInteger(i))
        return {};
      spec.push_back(i);
    } while (succeeded(parser.parseOptionalComma()));
    if (parser.parseRSquare())
      return {};
  }
  // `lent [0]`: the positions of the fields that hold a loan (ADR 0105).
  SmallVector<unsigned> lent;
  if (succeeded(parser.parseOptionalKeyword("lent"))) {
    if (parser.parseLSquare())
      return {};
    do {
      unsigned i;
      if (parser.parseInteger(i))
        return {};
      lent.push_back(i);
    } while (succeeded(parser.parseOptionalComma()));
    if (parser.parseRSquare())
      return {};
  }
  if (parser.parseGreater()) return {};
  return parser.getChecked<RecordType>(loc, parser.getContext(), name, names,
                                       types, spec, lent);
}

void RecordType::print(AsmPrinter &printer) const {
  printer << "<\"" << getName() << "\"";
  for (auto [n, t] : llvm::zip(getFieldNames(), getFieldTypes())) {
    printer << ", ";
    printer.printKeywordOrString(n.getValue());
    printer << " : " << t;
  }
  if (!getSpecFields().empty()) {
    printer << " spec [";
    llvm::interleaveComma(getSpecFields(), printer);
    printer << "]";
  }
  if (!getLentFields().empty()) {
    printer << " lent [";
    llvm::interleaveComma(getLentFields(), printer);
    printer << "]";
  }
  printer << ">";
}

LogicalResult RecordType::verify(function_ref<InFlightDiagnostic()> emitError,
                                 StringRef name, ArrayRef<StringAttr> names,
                                 ArrayRef<Type> types, ArrayRef<unsigned> spec,
                                 ArrayRef<unsigned> lent) {
  if (names.size() != types.size())
    return emitError() << "a record needs one type per field";
  for (size_t i = 0; i < spec.size(); ++i)
    if (spec[i] >= names.size() || (i > 0 && spec[i] <= spec[i - 1]))
      return emitError() << "record '" << name
                         << "' lists its spec fields out of order or past "
                            "its fields";
  for (size_t i = 0; i < lent.size(); ++i)
    if (lent[i] >= names.size() || (i > 0 && lent[i] <= lent[i - 1]))
      return emitError() << "record '" << name
                         << "' lists its lent fields out of order or past "
                            "its fields";
  for (size_t i = 0; i < names.size(); ++i)
    for (size_t j = 0; j < i; ++j)
      if (names[i] == names[j])
        return emitError() << "record '" << name << "' has two fields named '"
                           << names[i].getValue() << "'";
  return success();
}

std::optional<unsigned> RecordType::fieldIndex(StringRef name) const {
  for (auto [i, n] : llvm::enumerate(getFieldNames()))
    if (n.getValue() == name) return i;
  return std::nullopt;
}

//===----------------------------------------------------------------------===//
// Ops
//===----------------------------------------------------------------------===//

LogicalResult RecordOp::verify() {
  RecordType t = getResult().getType();
  if (getFields().size() != t.getFieldTypes().size())
    return emitOpError("expected ") << t.getFieldTypes().size()
                                    << " fields for " << t;
  for (auto [v, ft] : llvm::zip(getFields(), t.getFieldTypes()))
    if (v.getType() != ft)
      return emitOpError("field of type ") << v.getType() << " where " << t
                                           << " expects " << ft;
  return success();
}

unsigned FieldOp::getIndex() {
  return *getInput().getType().fieldIndex(getField());
}

LogicalResult FieldOp::verify() {
  RecordType t = getInput().getType();
  std::optional<unsigned> i = t.fieldIndex(getField());
  if (!i) return emitOpError() << t << " has no field '" << getField() << "'";
  if (getResult().getType() != t.getFieldTypes()[*i])
    return emitOpError("result type must be the field's type");
  return success();
}

// pia.field (pia.record a, b), "b"  ->  b
OpFoldResult FieldOp::fold(FoldAdaptor) {
  if (auto rec = getInput().getDefiningOp<RecordOp>())
    return rec.getFields()[getIndex()];
  return {};
}

// `pia.constant 42 : !pia.int<0, 255>`
ParseResult ConstantOp::parse(OpAsmParser &parser, OperationState &result) {
  APInt value;
  OptionalParseResult r = parser.parseOptionalInteger(value);
  if (!r.has_value() || failed(*r))
    return parser.emitError(parser.getCurrentLocation(), "expected an integer");
  Type type;
  if (parser.parseOptionalAttrDict(result.attributes) || parser.parseColon() ||
      parser.parseType(type))
    return failure();
  Builder &b = parser.getBuilder();
  result.addAttribute("value", b.getIntegerAttr(b.getIntegerType(kBoundWidth),
                                                widen(value)));
  result.addTypes(type);
  return success();
}

void ConstantOp::print(OpAsmPrinter &printer) {
  printer << " ";
  getValue().print(printer.getStream(), /*isSigned=*/true);
  printer.printOptionalAttrDict((*this)->getAttrs(), {"value"});
  printer << " : " << getType();
}

LogicalResult ConstantOp::verify() {
  if (!getType().contains(getValue()))
    return emitOpError("value is outside the range of ") << getType();
  return success();
}

OpFoldResult ConstantOp::fold(FoldAdaptor) { return getValueAttr(); }

std::optional<std::pair<APInt, APInt>>
pia::exactArithRange(llvm::StringRef op, const APInt &aLo, const APInt &aHi,
                     const APInt &cLo, const APInt &cHi, unsigned shiftWidth) {
  constexpr unsigned w = 192;
  APInt a = aLo.sextOrTrunc(w), b = aHi.sextOrTrunc(w);
  APInt c = cLo.sextOrTrunc(w), d = cHi.sextOrTrunc(w);
  APInt zero(w, 0), one(w, 1);
  using Range = std::pair<APInt, APInt>;
  auto hull = [](std::initializer_list<APInt> xs) {
    Range r{*xs.begin(), *xs.begin()};
    for (const APInt &x : xs) {
      if (x.slt(r.first))
        r.first = x;
      if (x.sgt(r.second))
        r.second = x;
    }
    return r;
  };
  if (op == "add")
    return Range{a + c, b + d};
  if (op == "sub")
    return Range{a - d, b - c};
  if (op == "mul")
    return hull({a * c, a * d, b * c, b * d});
  if (op == "div") {
    // The quotient is monotonic in each operand while the divisor keeps its
    // sign, so its extremes are at the corners of the divisors below zero
    // and of those above it.
    std::optional<Range> r;
    auto corners = [&](const APInt &lo, const APInt &hi) {
      Range q = hull({a.sdiv(lo), a.sdiv(hi), b.sdiv(lo), b.sdiv(hi)});
      r = r ? hull({r->first, r->second, q.first, q.second}) : q;
    };
    if (c.isNegative())
      corners(c, d.isNegative() ? d : -one);
    if (d.sgt(zero))
      corners(c.sgt(zero) ? c : one, d);
    return r;
  }
  if (op == "rem") {
    // Smaller than the divisor in magnitude, no larger than the dividend,
    // and of the dividend's sign.
    APInt m = hull({c.abs(), d.abs()}).second;
    if (m.isZero())
      return std::nullopt;
    m = m - 1;
    return Range{a.isNegative() ? hull({a, -m}).second : zero,
                 b.sgt(zero) ? hull({b, m}).first : zero};
  }
  if (op == "band" || op == "bor" || op == "bxor") {
    bool nonneg = !a.isNegative() && !c.isNegative();
    if (nonneg && op == "band")
      return Range{zero, hull({b, d}).first};
    // Both operands fit k signed bits, so the result does too; with no sign
    // bit set on either side, it is not negative.
    unsigned k = std::max({a.getSignificantBits(), b.getSignificantBits(),
                           c.getSignificantBits(), d.getSignificantBits()});
    return Range{nonneg ? zero : APInt::getSignedMinValue(k).sext(w),
                 APInt::getSignedMaxValue(k).sext(w)};
  }
  if (op == "shl" || op == "shr") {
    if (shiftWidth == 0 || d.isNegative() || c.sge(shiftWidth))
      return std::nullopt;
    unsigned lo = c.isNegative() ? 0 : c.getZExtValue();
    unsigned hi = d.sge(shiftWidth) ? shiftWidth - 1 : d.getZExtValue();
    if (op == "shl")
      return hull({a.shl(lo), a.shl(hi), b.shl(lo), b.shl(hi)});
    return hull({a.ashr(lo), a.ashr(hi), b.ashr(lo), b.ashr(hi)});
  }
  return std::nullopt;
}

bool ConvertOp::isWidening() {
  auto in = getInput().getType(), out = getResult().getType();
  return widen(out.getLo()).sle(widen(in.getLo())) &&
         widen(in.getHi()).sle(widen(out.getHi()));
}

OpFoldResult LenOp::fold(FoldAdaptor) {
  if (auto array = dyn_cast<ArrayType>(getBuffer().getType()))
    return IntegerAttr::get(IndexType::get(getContext()), array.getLength());
  return {};
}

LogicalResult LoadOp::verify() {
  if (getResult().getType() != elementTypeOf(getBuffer().getType()))
    return emitOpError("result type must be the buffer's element type");
  return success();
}

LogicalResult ConstArrayOp::verify() {
  ArrayType t = getResult().getType();
  auto elem = mlir::dyn_cast<IntType>(t.getElementType());
  if (!elem) return emitOpError("elements must be integers");
  if (getValues().size() != t.getLength())
    return emitOpError("has ") << getValues().size() << " values for "
                               << t.getLength() << " elements";
  for (mlir::Attribute a : getValues()) {
    auto i = mlir::dyn_cast<mlir::IntegerAttr>(a);
    if (!i) return emitOpError("values must be integers");
    if (!elem.contains(i.getValue()))
      return emitOpError("value ")
             << llvm::toString(i.getValue(), 10, /*Signed=*/true)
             << " does not fit " << t.getElementType();
  }
  return success();
}

LogicalResult EmbedOp::verify() {
  if (getSymbol().empty())
    return emitOpError("symbol name must not be empty");
  if (getLength() < 0)
    return emitOpError("length must be non-negative");
  auto elem = mlir::dyn_cast<IntType>(getResult().getType().getElementType());
  if (!elem || elem.getLo() != 0 || elem.getHi() != 255)
    return emitOpError("result must be a slice of u8");
  return success();
}

LogicalResult StateOp::verify() {
  if (getSymbol().empty())
    return emitOpError("symbol name must not be empty");
  for (mlir::Attribute a : getInit())
    if (!mlir::isa<mlir::IntegerAttr>(a))
      return emitOpError("initial value must be integer attributes");
  return success();
}

LogicalResult CellsOp::verify() {
  if (getSymbol().empty())
    return emitOpError("symbol name must not be empty");
  if (getCount() < 1)
    return emitOpError("needs at least one cell");
  if (!mlir::isa<AtomicType>(getResult().getType().getElementType()))
    return emitOpError("result must be a slice of atomic cells");
  return success();
}

LogicalResult SliceOp::verify() {
  if (getResult().getType().getElementType() !=
      elementTypeOf(getBuffer().getType()))
    return emitOpError("result must be a slice of the buffer's element type");
  return success();
}

//===----------------------------------------------------------------------===//
// Recursive types (ADR 0047)
//===----------------------------------------------------------------------===//

LogicalResult DatatypeOp::verify() {
  if (getCtors().empty())
    return emitOpError("needs at least one constructor");
  if (getCtors().size() != getPayloads().size())
    return emitOpError("needs one payload type per constructor");
  for (size_t i = 0; i < getCtors().size(); ++i)
    for (size_t j = 0; j < i; ++j)
      if (getCtors()[i] == getCtors()[j])
        return emitOpError("has two constructors named ")
               << getCtors()[i];
  return success();
}

std::optional<unsigned> DatatypeOp::tagOf(StringRef name) {
  for (auto [i, c] : llvm::enumerate(getCtors().getAsValueRange<StringAttr>()))
    if (c == name) return i;
  return std::nullopt;
}

Type DatatypeOp::payloadOf(unsigned tag) {
  Type t = cast<TypeAttr>(getPayloads()[tag]).getValue();
  return isa<NoneType>(t) ? Type() : t;
}

// The datatype of `t`, if the module declares it.
static DatatypeOp datatypeOf(Operation *at, RecType t) {
  auto module = at->getParentOfType<ModuleOp>();
  if (!module) return {};
  for (DatatypeOp d : module.getOps<DatatypeOp>())
    if (d.getSymName() == t.getName()) return d;
  return {};
}

// A constructor's payload values: none, the payload itself, or, after
// ScalarizeRecords, a record payload's fields.
static LogicalResult checkPayload(Operation *op, DatatypeOp d,
                                  StringRef ctor, TypeRange values) {
  std::optional<unsigned> tag = d.tagOf(ctor);
  if (!tag)
    return op->emitOpError("'") << ctor << "' is not a constructor of @"
                                << d.getSymName();
  Type p = d.payloadOf(*tag);
  if (!p) {
    if (!values.empty())
      return op->emitOpError("'") << ctor << "' has no payload";
    return success();
  }
  if (values.size() == 1 && values[0] == p) return success();
  if (isa<RecordType>(p) && !values.empty()) return success();
  return op->emitOpError("the payload of '")
         << ctor << "' is " << p << ", found " << values.size() << " values";
}

LogicalResult RecMakeOp::verify() {
  DatatypeOp d = datatypeOf(*this, getType());
  if (!d) return emitOpError("no pia.datatype @") << getType().getName();
  return checkPayload(*this, d, getCtor(), getPayload().getTypes());
}

LogicalResult RecTagOp::verify() {
  DatatypeOp d = datatypeOf(*this, getInput().getType());
  if (!d)
    return emitOpError("no pia.datatype @") << getInput().getType().getName();
  IntType t = getType();
  if (!t.contains(APInt(kBoundWidth, 0)) ||
      !t.contains(APInt(kBoundWidth, d.getCtors().size() - 1)))
    return emitOpError("the tag's type must hold 0 to ")
           << d.getCtors().size() - 1;
  return success();
}

LogicalResult RecPayloadOp::verify() {
  DatatypeOp d = datatypeOf(*this, getInput().getType());
  if (!d)
    return emitOpError("no pia.datatype @") << getInput().getType().getName();
  return checkPayload(*this, d, getCtor(), getResultTypes());
}

LogicalResult RecMeasureOp::verify() {
  if (getKind() != "depth" && getKind() != "size")
    return emitOpError("measures 'depth' or 'size', not '") << getKind() << "'";
  return success();
}

LogicalResult CopyOp::verify() {
  if (getSrc().getType() != getDst().getType())
    return emitOpError("copies between arrays of one type, found ")
           << getSrc().getType() << " and " << getDst().getType();
  return success();
}

LogicalResult StoreOp::verify() {
  if (getValue().getType() != elementTypeOf(getBuffer().getType()))
    return emitOpError("stored value must have the buffer's element type");
  return success();
}

static LogicalResult checkTag(Operation *op, DynType dyn, Type tag) {
  if (!llvm::is_contained(dyn.getTags(), tag))
    return op->emitOpError() << tag << " is not one of the tags of " << dyn;
  return success();
}

LogicalResult DynWrapOp::verify() {
  return checkTag(*this, getResult().getType(), getInput().getType());
}
LogicalResult DynIsOp::verify() {
  return checkTag(*this, getInput().getType(), getTag());
}
LogicalResult DynUnwrapOp::verify() {
  return checkTag(*this, getInput().getType(), getResult().getType());
}

//===----------------------------------------------------------------------===//
// Spec-only int and real
//===----------------------------------------------------------------------===//

LogicalResult ExactConstantOp::verify() {
  StringRef v = getValue();
  auto [num, den] = v.split('/');
  StringRef digits = num;
  digits.consume_front("-");
  auto allDigits = [](StringRef s) {
    return !s.empty() && llvm::all_of(s, [](char c) { return c >= '0' && c <= '9'; });
  };
  if (!allDigits(digits) || (v.contains('/') && !allDigits(den)))
    return emitOpError("expected a rational 'n' or 'n/d', got '") << v << "'";
  if (v.contains('/') && isa<UnboundedIntType>(getType()))
    return emitOpError("an int constant has no denominator");
  return success();
}

LogicalResult ExactDivOp::verify() {
  if (!isa<RealType>(getType()))
    return emitOpError("divides reals only");
  return success();
}

LogicalResult ExactConvertOp::verify() {
  Type in = getInput().getType(), out = getType();
  if (isa<IntType>(in)) return success();
  if (isa<UnboundedIntType, FloatType>(in) && isa<RealType>(out))
    return success();
  return emitOpError("converts an integer to int or real, or an int or a "
                     "float to real, not ")
         << in << " to " << out;
}

LogicalResult ExactCmpOp::verify() {
  if (isa<SortType, NamesType>(getLhs().getType()) &&
      getPredicate() != CmpPredicate::eq && getPredicate() != CmpPredicate::ne)
    return emitOpError("compares values of a sort only for equality");
  return success();
}

// The operations on states with a name of their own (ADR 0144, section 3).
static LogicalResult holds(Operation *op, NamesType names, Type value) {
  if (names.getValueType() == value)
    return success();
  return op->emitOpError("has a value of type ") << value << " for " << names;
}

LogicalResult NamesAtOp::verify() {
  return holds(*this, getNames().getType(), getResult().getType());
}

LogicalResult NamesPutOp::verify() {
  return holds(*this, getNames().getType(), getValue().getType());
}

LogicalResult NamesFreshOp::verify() {
  if (getUsed().getType().getValueType().isInteger(1))
    return success();
  return emitOpError("reads which names were used");
}

LogicalResult NamesFillOp::verify() {
  return holds(*this, getResult().getType(), getValue().getType());
}

//===----------------------------------------------------------------------===//
// Atomics (ADR 0052)
//===----------------------------------------------------------------------===//

// Every operand and result that is a value of the cell has its element type,
// which is an integer type or bool.
static LogicalResult checkCell(Operation *op, AtomicType cell,
                               ArrayRef<Type> values) {
  Type elem = cell.getElementType();
  if (!isa<IntType>(elem) && !elem.isInteger(1))
    return op->emitOpError("holds an integer or bool, not ") << elem;
  for (Type t : values)
    if (t != elem)
      return op->emitOpError("value of type ")
             << t << " does not match the cell's " << elem;
  return success();
}

LogicalResult AtomicNewOp::verify() {
  return checkCell(*this, getType(), {getValue().getType()});
}
LogicalResult AtomicAtOp::verify() {
  auto cells = dyn_cast<SliceType>(getBuffer().getType());
  if (!cells || cells.getElementType() != getType())
    return emitOpError("takes a cell of type ")
           << getType() << " from " << getBuffer().getType();
  return checkCell(*this, getType(), {});
}
LogicalResult AtomicLoadOp::verify() {
  return checkCell(*this, getCell().getType(), {getType()});
}
LogicalResult AtomicStoreOp::verify() {
  return checkCell(*this, getCell().getType(), {getValue().getType()});
}
LogicalResult AtomicRmwOp::verify() {
  return checkCell(*this, getCell().getType(),
                   {getValue().getType(), getType()});
}
LogicalResult AtomicCasOp::verify() {
  return checkCell(
      *this, getCell().getType(),
      {getExpected().getType(), getDesired().getType(), getType()});
}
