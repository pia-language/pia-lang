// Codegen v0 (milestone M6). docs/codegen.md describes the lowering.

#include "codegen/Codegen.h"
#include "codegen/ArrayResults.h"
#include "codegen/Backedges.h"
#include "codegen/Phases.h"
#include "codegen/RowReads.h"
#include "codegen/SecretCheck.h"
#include "codegen/SliceBuffers.h"
#include "codegen/StackCheck.h"
#include "codegen/Stages.h"
#include "codegen/TailReturns.h"
#include "gpu/Place.h"

#include <algorithm>
#include <cctype>
#include <functional>
#include <map>
#include <optional>
#include <string>
#include <type_traits>
#include <utility>

#include "dialect/ContractDialect.h"
#include "dialect/PiaDialect.h"
#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/ControlFlow/IR/ControlFlow.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/Func/Transforms/FuncConversions.h"
#include "mlir/Dialect/Index/IR/IndexDialect.h"
#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/Dialect/MemRef/IR/MemRef.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/Dialect/SCF/Transforms/Patterns.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/BuiltinTypes.h"
#include "mlir/IR/IRMapping.h"
#include "mlir/IR/SymbolTable.h"
#include "mlir/Interfaces/SideEffectInterfaces.h"
#include "mlir/Pass/PassManager.h"
#include "mlir/Target/LLVMIR/Dialect/Builtin/BuiltinToLLVMIRTranslation.h"
#include "mlir/Target/LLVMIR/Dialect/LLVMIR/LLVMToLLVMIRTranslation.h"
#include "mlir/Transforms/DialectConversion.h"
#include "mlir/Transforms/Passes.h"
#include "support/Cat.h"
#include "transforms/Generators.h"
#include "transforms/PerThread.h"
#include "transforms/ScalarizeRecords.h"
#include "transforms/SpecState.h"
#include "transforms/WaitLoc.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::codegen {

using llvm::APInt;
using mlir::Location;
using mlir::LogicalResult;
using mlir::OpBuilder;
using mlir::Type;
using mlir::Value;

namespace {

//===----------------------------------------------------------------------===//
// Ranges and machine representations
//===----------------------------------------------------------------------===//

Range join(const Range &a, const Range &b) {
  return {a.lo.slt(b.lo) ? a.lo : b.lo, a.hi.sgt(b.hi) ? a.hi : b.hi};
}

// How a range is held in a machine integer.
struct Repr {
  unsigned width;
  bool isSigned;
};

unsigned roundWidth(unsigned bits) {
  for (unsigned w : {8u, 16u, 32u, 64u, 128u})
    if (bits <= w) return w;
  return (bits + 63) / 64 * 64;
}

Repr reprOf(const Range &r) {
  if (!r.lo.isNegative())
    return {roundWidth(std::max(1u, r.hi.getActiveBits())), false};
  return {roundWidth(std::max(r.lo.getSignificantBits(),
                              r.hi.getSignificantBits())),
          true};
}

Repr reprOf(IntType t) { return reprOf(rangeOf(t)); }

// A range type covers every value of a machine integer of its width, so
// wrapping into it is truncation.
bool isFullWidth(IntType t) {
  Range r = rangeOf(t);
  Repr repr = reprOf(r);
  if (repr.isSigned)
    return r.lo == APInt::getSignedMinValue(repr.width).sext(kExact) &&
           r.hi == APInt::getSignedMaxValue(repr.width).sext(kExact);
  return r.lo.isZero() && r.hi == APInt::getMaxValue(repr.width).zext(kExact);
}

enum class Arith { Add, Sub, Mul, Div, Rem, BAnd, BOr, BXor, Shl, Shr };

// The exact range of `a op b` for operands in the given ranges. Division
// and remainder are bounded by the operands' magnitudes. A shift amount is
// proved below the left operand's width, so at most `maxShift`.
Range exactRange(Arith kind, const Range &a, const Range &b,
                 unsigned maxShift = 0) {
  auto minOf = [](std::initializer_list<APInt> xs) {
    APInt m = *xs.begin();
    for (const APInt &x : xs)
      if (x.slt(m)) m = x;
    return m;
  };
  auto maxOf = [](std::initializer_list<APInt> xs) {
    APInt m = *xs.begin();
    for (const APInt &x : xs)
      if (x.sgt(m)) m = x;
    return m;
  };
  auto mag = [&](const Range &r) { return maxOf({r.lo.abs(), r.hi.abs()}); };
  switch (kind) {
    case Arith::Add:
      return {a.lo + b.lo, a.hi + b.hi};
    case Arith::Sub:
      return {a.lo - b.hi, a.hi - b.lo};
    case Arith::Mul: {
      APInt p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo,
            p4 = a.hi * b.hi;
      return {minOf({p1, p2, p3, p4}), maxOf({p1, p2, p3, p4})};
    }
    case Arith::Div: {
      APInt m = mag(a);
      return {-m, m};
    }
    case Arith::Rem: {
      APInt m = maxOf({mag(a), mag(b)});
      return {-m, m};
    }
    case Arith::BAnd:
    case Arith::BOr:
    case Arith::BXor: {
      // Both operands fit k signed bits, and so does the result.
      unsigned k = std::max({a.lo.getSignificantBits(),
                             a.hi.getSignificantBits(),
                             b.lo.getSignificantBits(),
                             b.hi.getSignificantBits()});
      bool nonneg = !a.lo.isNegative() && !b.lo.isNegative();
      APInt hi = APInt::getSignedMaxValue(k).sext(kExact);
      APInt lo = nonneg ? APInt(kExact, 0)
                        : APInt::getSignedMinValue(k).sext(kExact);
      return {lo, hi};
    }
    case Arith::Shl:
      return {minOf({a.lo, a.lo.shl(maxShift)}),
              maxOf({a.hi, a.hi.shl(maxShift)})};
    case Arith::Shr: {
      APInt zero(kExact, 0);
      return {minOf({a.lo, zero}), maxOf({a.hi, zero})};
    }
  }
  return a;
}

// Sign- or zero-extends, or truncates, `v` to `width` bits.
Value resize(OpBuilder &b, Location loc, Value v, bool isSigned,
             unsigned width) {
  unsigned from = v.getType().getIntOrFloatBitWidth();
  if (from == width) return v;
  Type to = b.getIntegerType(width);
  if (from > width) return make<mlir::arith::TruncIOp>(b, loc, to, v);
  if (isSigned) return make<mlir::arith::ExtSIOp>(b, loc, to, v);
  return make<mlir::arith::ExtUIOp>(b, loc, to, v);
}

Value constant(OpBuilder &b, Location loc, const APInt &value,
               unsigned width) {
  Type t = b.getIntegerType(width);
  return make<mlir::arith::ConstantOp>(
      b, loc, t, b.getIntegerAttr(t, value.sextOrTrunc(width)));
}

// Brings an exact result `r`, held as `repr`, into the result type under
// `mode`, and returns it in the result type's representation.
Value finish(OpBuilder &b, Location loc, Value r, Repr repr, IntType result,
             OverflowMode mode) {
  Range rr = rangeOf(result);
  Repr out = reprOf(rr);
  switch (mode) {
    case OverflowMode::proof:
      // The verifier proved the exact value lies in the result type.
      break;
    case OverflowMode::saturate: {
      Value lo = constant(b, loc, rr.lo, repr.width);
      Value hi = constant(b, loc, rr.hi, repr.width);
      if (repr.isSigned) {
        r = make<mlir::arith::MaxSIOp>(b, loc, r, lo);
        r = make<mlir::arith::MinSIOp>(b, loc, r, hi);
      } else {
        r = make<mlir::arith::MaxUIOp>(b, loc, r, lo);
        r = make<mlir::arith::MinUIOp>(b, loc, r, hi);
      }
      break;
    }
    case OverflowMode::trap: {
      using mlir::arith::CmpIPredicate;
      Value lo = constant(b, loc, rr.lo, repr.width);
      Value hi = constant(b, loc, rr.hi, repr.width);
      Value below = make<mlir::arith::CmpIOp>(
          b, loc, repr.isSigned ? CmpIPredicate::slt : CmpIPredicate::ult, r,
          lo);
      Value above = make<mlir::arith::CmpIOp>(
          b, loc, repr.isSigned ? CmpIPredicate::sgt : CmpIPredicate::ugt, r,
          hi);
      Value outside = make<mlir::arith::OrIOp>(b, loc, below, above);
      auto ifOp = make<mlir::scf::IfOp>(b, loc, outside, /*withElse=*/false);
      OpBuilder::InsertionGuard guard(b);
      b.setInsertionPoint(ifOp.thenBlock()->getTerminator());
      make<mlir::LLVM::Trap>(b, loc);
      break;
    }
    case OverflowMode::wrap: {
      if (isFullWidth(result)) break;  // truncation below wraps
      // lo + ((r - lo) mod size), with a non-negative mod, computed with
      // room for r - lo.
      unsigned w = repr.width * 2;
      Value x = resize(b, loc, r, repr.isSigned, w);
      APInt size = rr.hi - rr.lo + 1;
      Value lo = constant(b, loc, rr.lo, w);
      Value n = constant(b, loc, size, w);
      Value zero = constant(b, loc, APInt(kExact, 0), w);
      Value d = make<mlir::arith::SubIOp>(b, loc, x, lo);
      Value m = make<mlir::arith::RemSIOp>(b, loc, d, n);
      Value neg = make<mlir::arith::CmpIOp>(
          b, loc, mlir::arith::CmpIPredicate::slt, m, zero);
      Value fixed = make<mlir::arith::AddIOp>(b, loc, m, n);
      m = make<mlir::arith::SelectOp>(b, loc, neg, fixed, m);
      r = make<mlir::arith::AddIOp>(b, loc, m, lo);
      repr = {w, true};
      break;
    }
  }
  return resize(b, loc, r, repr.isSigned, out.width);
}

//===----------------------------------------------------------------------===//
// Type conversion
//===----------------------------------------------------------------------===//

// The buffer of a spec-only field of a buffer's records (ADR 0041): code
// only stores into it, and those stores are erased, so it holds nothing
// and C entry points leave it out.
bool isSpecBuffer(Type t) {
  if (auto s = mlir::dyn_cast<SliceType>(t)) return isSpecOnly(s.getElementType());
  if (auto a = mlir::dyn_cast<ArrayType>(t)) return isSpecOnly(a.getElementType());
  return false;
}

// The LLVM struct of a memref descriptor of rank 1, as the MemRef to LLVM
// lowering makes it.
mlir::LLVM::LLVMStructType descriptorType(mlir::MLIRContext *ctx) {
  auto i64 = mlir::IntegerType::get(ctx, 64);
  auto ptr = mlir::LLVM::LLVMPointerType::get(ctx);
  auto dims = mlir::LLVM::LLVMArrayType::get(i64, 1);
  return mlir::LLVM::LLVMStructType::getLiteral(ctx, {ptr, ptr, i64, dims, dims});
}

// A buffer in a recursive value: the address of its first element, and its
// length, 16 bytes as a record's slice has in a buffer (#2108).
mlir::LLVM::LLVMStructType bufferFieldType(mlir::MLIRContext *ctx) {
  return mlir::LLVM::LLVMStructType::getLiteral(
      ctx,
      {mlir::LLVM::LLVMPointerType::get(ctx), mlir::IntegerType::get(ctx, 64)});
}

// A spec-only field of a recursive value, which takes no bytes.
mlir::LLVM::LLVMArrayType noBytesType(mlir::MLIRContext *ctx) {
  return mlir::LLVM::LLVMArrayType::get(mlir::IntegerType::get(ctx, 8), 0);
}

class CoreTypes : public mlir::TypeConverter {
public:
  // A recursive value (ADR 0047, step 3) is laid out as its variant is
  // (ADR 0030): a struct of its tag and every constructor's payload
  // fields, in order. A buffer in a payload, such as a box's slot, is its
  // address and length, so a recursive occurrence is a pointer into
  // memory its allocator lent. Each type is an identified LLVM struct,
  // `pia.rec.tree`, so a box of a tree inside a tree is no cycle of types.
  struct RecLayout {
    mlir::LLVM::LLVMStructType type;
    // Each constructor's first field; field 0 is the tag.
    std::map<std::string, unsigned> first;
    std::map<std::string, unsigned> tag;
  };

  void addDatatypes(mlir::ModuleOp module) {
    mlir::MLIRContext *ctx = module.getContext();
    for (DatatypeOp d : module.getOps<DatatypeOp>())
      recs_[d.getSymName().str()].type =
          mlir::LLVM::LLVMStructType::getIdentified(
              ctx, ("pia.rec." + d.getSymName()).str());
    for (DatatypeOp d : module.getOps<DatatypeOp>()) {
      RecLayout &l = recs_[d.getSymName().str()];
      llvm::SmallVector<Type> fields{tagType(ctx, d.getCtors().size())};
      for (auto [i, c] :
           llvm::enumerate(d.getCtors().getAsValueRange<mlir::StringAttr>())) {
        l.first[c.str()] = fields.size();
        l.tag[c.str()] = i;
        llvm::SmallVector<Type> leaves;
        if (Type p = d.payloadOf(i)) {
          if (mlir::isa<RecordType>(p))
            transforms::recordLeaves(p, leaves);
          else
            leaves.push_back(p);
        }
        for (Type leaf : leaves) {
          Type f = convertType(leaf);
          if (f && mlir::isa<mlir::MemRefType>(f))
            f = bufferFieldType(ctx);
          if (!f || isSpecOnly(leaf))
            f = noBytesType(ctx);
          fields.push_back(f);
        }
      }
      (void)l.type.setBody(fields, /*isPacked=*/false);
    }
  }

  const RecLayout *layout(RecType t) const {
    auto it = recs_.find(t.getName().str());
    return it == recs_.end() ? nullptr : &it->second;
  }

  // The tag's type: as `rec_tag` gives it, the range 0 to n - 1.
  Type tagType(mlir::MLIRContext *ctx, size_t n) {
    return convertType(IntType::get(ctx, APInt(128, 0), APInt(128, n - 1)));
  }

  CoreTypes() {
    addConversion([](Type t) { return t; });
    addConversion([this](RecType t) -> std::optional<Type> {
      auto it = recs_.find(t.getName().str());
      if (it == recs_.end()) return std::nullopt;
      return Type(it->second.type);
    });
    addConversion([](IntType t) -> Type {
      return mlir::IntegerType::get(t.getContext(), reprOf(t).width);
    });
    // Spec-only state is erased (ADR 0041): what is left of it is a bit
    // that nothing reads, and LLVM drops it.
    addConversion([](Type t) -> std::optional<Type> {
      if (!isSpecOnly(t)) return std::nullopt;
      return mlir::IntegerType::get(t.getContext(), 1);
    });
    addConversion([this](ArrayType t) -> std::optional<Type> {
      Type elem = element(t.getElementType());
      if (!elem) return std::nullopt;
      return mlir::MemRefType::get({static_cast<int64_t>(t.getLength())},
                                   elem);
    });
    // An atomic cell is one element in memory (ADR 0052). A bool is held
    // as a byte, since LLVM's atomics take whole bytes.
    addConversion([this](AtomicType t) -> std::optional<Type> {
      Type elem = t.getElementType().isInteger(1)
                      ? mlir::IntegerType::get(t.getContext(), 8)
                      : element(t.getElementType());
      if (!elem)
        return std::nullopt;
      return mlir::MemRefType::get({1}, elem);
    });
    // A slice may start part way into its storage (`xs.[a .. b]`), so its
    // offset is dynamic. The descriptor is the same as an identity one's.
    addConversion([this](SliceType t) -> std::optional<Type> {
      Type elem = element(t.getElementType());
      if (!elem) return std::nullopt;
      auto layout = mlir::StridedLayoutAttr::get(
          t.getContext(), mlir::ShapedType::kDynamic, {1});
      return mlir::MemRefType::get({mlir::ShapedType::kDynamic}, elem, layout);
    });
    // A function reference's type, in machine types (ADR 0071). An
    // integer narrower than 32 bits, or a bool, travels as 32 bits, as C
    // passes and returns it on both targets, so C can call a reference
    // Pia made and Pia can call one C gave it.
    addConversion([this](mlir::FunctionType t) -> std::optional<Type> {
      llvm::SmallVector<Type> inputs, results;
      if (mlir::failed(convertTypes(t.getInputs(), inputs)) ||
          mlir::failed(convertTypes(t.getResults(), results)))
        return std::nullopt;
      llvm::SmallVector<Type> wide;
      for (Type u : inputs) {
        wide.push_back(referenceWidth(u));
        // A slice is its first element's address and its length.
        if (auto m = mlir::dyn_cast<mlir::MemRefType>(u);
            m && m.isDynamicDim(0))
          wide.push_back(mlir::IntegerType::get(t.getContext(), 64));
      }
      for (Type &u : results)
        u = referenceWidth(u);
      return mlir::FunctionType::get(t.getContext(), wide, results);
    });
    auto cast = [](OpBuilder &b, Type t, mlir::ValueRange in,
                   Location loc) -> Value {
      return make<mlir::UnrealizedConversionCastOp>(b, loc, t, in)
          .getResult(0);
    };
    addSourceMaterialization(cast);
    addTargetMaterialization(cast);
  }

 private:
   // A function reference's integer narrower than 32 bits, or bool, is 32
   // bits (ADR 0071), as C extends it, and a fixed array is an address.
   static Type referenceWidth(Type t) {
     // A fixed array is its first element's address, as C passes `const
     // T *`: a 64-bit integer, as a buffer of references holds them.
     if (mlir::isa<mlir::MemRefType>(t))
       return mlir::IntegerType::get(t.getContext(), 64);
     auto i = mlir::dyn_cast<mlir::IntegerType>(t);
     if (!i || i.getWidth() >= 32)
       return t;
     return mlir::IntegerType::get(t.getContext(), 32);
   }

  // Buffers hold scalars, and recursive values (ADR 0047).
  Type element(Type t) {
    Type c = convertType(t);
    if (c && mlir::isa<mlir::IntegerType, mlir::IndexType, mlir::FloatType,
                       mlir::LLVM::LLVMStructType>(c))
      return c;
    // A buffer of function references, such as a handler table's field
    // once its records are scalarized, holds addresses (ADR 0071), as
    // 64-bit integers: a memref holds no pointers, and both targets'
    // addresses are 64 bits (ADR 0049).
    if (c && mlir::isa<mlir::FunctionType>(c))
      return mlir::IntegerType::get(t.getContext(), 64);
    // A buffer of atomic cells holds what each cell does (ADR 0052).
    if (auto cell = mlir::dyn_cast_or_null<mlir::MemRefType>(c);
        cell && mlir::isa<AtomicType>(t))
      return cell.getElementType();
    // A buffer of fixed arrays holds each array in its C layout, an LLVM
    // struct of one LLVM array, so the buffer is one block of rows: its
    // length counts arrays, as C's does, and an element is one load.
    if (auto a = mlir::dyn_cast<ArrayType>(t)) {
      Type e = element(a.getElementType());
      if (!e)
        return {};
      return mlir::LLVM::LLVMStructType::getLiteral(
          t.getContext(), {mlir::LLVM::LLVMArrayType::get(
                              e, static_cast<unsigned>(a.getLength()))});
    }
    return {};
  }

  std::map<std::string, RecLayout> recs_;
};

//===----------------------------------------------------------------------===//
// Patterns
//===----------------------------------------------------------------------===//

// A function reference's address and a call through it (ADR 0071) keep
// their ops; the function type they carry changes to machine types, in
// which an integer narrower than 32 bits, or a bool, is 32 bits (see
// CoreTypes). The function a reference names keeps its own types, so when
// they differ the reference is to a thunk, `f$ref`, that narrows its
// arguments, calls `f`, and extends the result as C would.
bool isSignedValue(Type t) {
  auto i = mlir::dyn_cast<IntType>(t);
  return i && reprOf(i).isSigned;
}

Value widenValue(OpBuilder &b, Location loc, Value v, Type to, bool isSigned) {
  if (v.getType() == to)
    return v;
  if (isSigned)
    return make<mlir::arith::ExtSIOp>(b, loc, to, v);
  return make<mlir::arith::ExtUIOp>(b, loc, to, v);
}

Value narrowValue(OpBuilder &b, Location loc, Value v, Type to) {
  if (v.getType() == to)
    return v;
  return make<mlir::arith::TruncIOp>(b, loc, to, v);
}

// An element's size in bytes, as LLVM stores it: a power of two for a
// scalar, and for a fixed array (a struct of one LLVM array), its length
// times its element's.
// The size and alignment of a type held in memory, as LLVM lays it out on
// both targets (ADR 0049): integers, floats and pointers at their natural
// alignment, a struct's fields in order with padding, an array of its
// elements. A recursive value's struct (CoreTypes::addDatatypes) holds
// pointers and padding, so its size is not the sum of its fields'.
std::pair<int64_t, int64_t> layoutOf(Type t) {
  if (auto s = mlir::dyn_cast<mlir::LLVM::LLVMStructType>(t)) {
    int64_t at = 0;
    int64_t align = 1;
    for (Type f : s.getBody()) {
      auto [size, a] = layoutOf(f);
      at = llvm::alignTo(at, a) + size;
      align = std::max(align, a);
    }
    return {static_cast<int64_t>(llvm::alignTo(at, align)), align};
  }
  if (auto a = mlir::dyn_cast<mlir::LLVM::LLVMArrayType>(t)) {
    auto [size, align] = layoutOf(a.getElementType());
    return {size * static_cast<int64_t>(a.getNumElements()), align};
  }
  if (mlir::isa<mlir::LLVM::LLVMPointerType>(t))
    return {8, 8};
  unsigned bits = t.isIndex() ? 64 : t.getIntOrFloatBitWidth();
  int64_t bytes = llvm::PowerOf2Ceil(std::max(1u, (bits + 7) / 8));
  return {bytes, bytes};
}

int64_t elementBytes(Type t) { return layoutOf(t).first; }

// The address of a buffer's first element, in bytes: its storage's
// aligned pointer plus its offset.
Value firstAddress(OpBuilder &b, Location loc, Value src) {
  auto type = mlir::cast<mlir::MemRefType>(src.getType());
  int64_t bytes = elementBytes(type.getElementType());
  auto meta = make<mlir::memref::ExtractStridedMetadataOp>(b, loc, src);
  Value base = make<mlir::memref::ExtractAlignedPointerAsIndexOp>(b, loc, src);
  Value size = make<mlir::arith::ConstantIndexOp>(b, loc, bytes);
  Value skip = make<mlir::arith::MulIOp>(b, loc, meta.getOffset(), size);
  return make<mlir::arith::AddIOp>(b, loc, base, skip);
}

Value sliceAt(mlir::ConversionPatternRewriter &rw, Location loc,
              mlir::MemRefType type, Value addr, Value length);

// An argument as a reference passes it: a fixed array as its address.
Value referenceArg(mlir::ConversionPatternRewriter &rw, Location loc, Value v,
                   Type to, bool isSigned) {
  if (mlir::isa<mlir::MemRefType>(v.getType()))
    return make<mlir::arith::IndexCastOp>(rw, loc, to,
                                          firstAddress(rw, loc, v));
  return widenValue(rw, loc, v, to, isSigned);
}

// An argument a reference received, as its function takes it: the fixed
// array at an address, or a narrower integer.
Value ownArg(mlir::ConversionPatternRewriter &rw, Location loc, Value v,
             Type to) {
  if (auto m = mlir::dyn_cast<mlir::MemRefType>(to)) {
    Value n = make<mlir::arith::ConstantIndexOp>(rw, loc, m.getDimSize(0));
    return sliceAt(rw, loc, m, v, n);
  }
  return narrowValue(rw, loc, v, to);
}

struct FunctionConstantLowering
    : mlir::OpConversionPattern<mlir::func::ConstantOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(mlir::func::ConstantOp op, OpAdaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    auto pia = mlir::cast<mlir::FunctionType>(op.getType());
    auto wide = mlir::dyn_cast_or_null<mlir::FunctionType>(
        getTypeConverter()->convertType(pia));
    if (!wide)
      return mlir::failure();
    llvm::SmallVector<Type> inputs, results;
    if (mlir::failed(
            getTypeConverter()->convertTypes(pia.getInputs(), inputs)) ||
        mlir::failed(
            getTypeConverter()->convertTypes(pia.getResults(), results)))
      return mlir::failure();
    auto own = mlir::FunctionType::get(op.getContext(), inputs, results);
    if (own == wide) {
      rw.replaceOpWithNewOp<mlir::func::ConstantOp>(op, wide,
                                                    op.getValueAttr());
      return mlir::success();
    }
    auto module = op->getParentOfType<mlir::ModuleOp>();
    std::string name = (op.getValue() + "$ref").str();
    if (!module.lookupSymbol(name)) {
      OpBuilder::InsertionGuard guard(rw);
      rw.setInsertionPointToEnd(module.getBody());
      Location loc = op.getLoc();
      auto thunk = make<mlir::func::FuncOp>(rw, loc, name, wide);
      thunk.setPrivate();
      // The type's stack bound is on what the reference reaches: this.
      if (auto to = module.lookupSymbol<mlir::func::FuncOp>(op.getValue()))
        for (llvm::StringRef a : {"pia.stack_limit", "pia.stack_where",
                                  "pia.stack_source", "pia.stack_apart"})
          if (mlir::Attribute bound = to->getAttr(a))
            thunk->setAttr(a, bound);
      mlir::Block *body = thunk.addEntryBlock();
      rw.setInsertionPointToStart(body);
      llvm::SmallVector<Value> args;
      unsigned k = 0;
      for (Type t : inputs) {
        Value a = body->getArgument(k++);
        // A slice came as its address and its length.
        if (auto m = mlir::dyn_cast<mlir::MemRefType>(t);
            m && m.isDynamicDim(0)) {
          Value n = make<mlir::arith::IndexCastOp>(rw, loc, rw.getIndexType(),
                                                   body->getArgument(k++));
          args.push_back(sliceAt(rw, loc, m, a, n));
          continue;
        }
        args.push_back(ownArg(rw, loc, a, t));
      }
      auto call =
          make<mlir::func::CallOp>(rw, loc, op.getValue(), results, args);
      llvm::SmallVector<Value> rets;
      for (auto [i, r] : llvm::enumerate(call.getResults()))
        rets.push_back(widenValue(rw, loc, r, wide.getResult(i),
                                  isSignedValue(pia.getResult(i))));
      make<mlir::func::ReturnOp>(rw, loc, rets);
    }
    rw.replaceOpWithNewOp<mlir::func::ConstantOp>(
        op, wide, mlir::FlatSymbolRefAttr::get(op.getContext(), name));
    return mlir::success();
  }
};

struct CallIndirectLowering
    : mlir::OpConversionPattern<mlir::func::CallIndirectOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(mlir::func::CallIndirectOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    auto pia = mlir::cast<mlir::FunctionType>(op.getCallee().getType());
    auto wide = mlir::cast<mlir::FunctionType>(adaptor.getCallee().getType());
    Location loc = op.getLoc();
    llvm::SmallVector<Value> args;
    unsigned k = 0;
    for (auto [i, a] : llvm::enumerate(adaptor.getCalleeOperands())) {
      args.push_back(referenceArg(rw, loc, a, wide.getInput(k++),
                                  isSignedValue(pia.getInput(i))));
      // A slice passes its length after its address.
      if (auto m = mlir::dyn_cast<mlir::MemRefType>(a.getType());
          m && m.isDynamicDim(0))
        args.push_back(make<mlir::arith::IndexCastOp>(
            rw, loc, wide.getInput(k++),
            make<mlir::memref::DimOp>(rw, loc, a, 0)));
    }
    auto call =
        make<mlir::func::CallIndirectOp>(rw, loc, adaptor.getCallee(), args);
    llvm::SmallVector<Value> results;
    for (auto [i, r] : llvm::enumerate(call.getResults())) {
      Type own = getTypeConverter()->convertType(pia.getResult(i));
      results.push_back(narrowValue(rw, loc, r, own));
    }
    rw.replaceOp(op, results);
    return mlir::success();
  }
};

struct ConstantLowering : mlir::OpConversionPattern<ConstantOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      ConstantOp op, OpAdaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    auto t = mlir::cast<IntType>(op.getResult().getType());
    rw.replaceOp(op, constant(rw, op.getLoc(), op.getValue(),
                              reprOf(t).width));
    return mlir::success();
  }
};

template <typename OpTy, Arith kind>
struct ArithLowering : mlir::OpConversionPattern<OpTy> {
  using mlir::OpConversionPattern<OpTy>::OpConversionPattern;
  using OpAdaptor = typename OpTy::Adaptor;
  LogicalResult matchAndRewrite(
      OpTy op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto lt = mlir::cast<IntType>(op.getLhs().getType());
    auto rt = mlir::cast<IntType>(op.getRhs().getType());
    auto res = mlir::cast<IntType>(op.getResult().getType());
    OverflowMode mode = op.getOverflow();
    Range ra = rangeOf(lt), rb = rangeOf(rt);
    if (Value s = saturating(rw, loc, adaptor, lt, rt, res, mode)) {
      rw.replaceOp(op, s);
      return mlir::success();
    }
    // The computation width holds both operands, the result type and,
    // unless the result was proved to fit, the exact result.
    Range span = join(join(ra, rb), rangeOf(res));
    if (mode != OverflowMode::proof)
      span = join(span, exactRange(kind, ra, rb, lt.getStorageWidth() - 1));
    Repr c = reprOf(span);
    Value a = resize(rw, loc, adaptor.getLhs(), reprOf(lt).isSigned, c.width);
    Value b = resize(rw, loc, adaptor.getRhs(), reprOf(rt).isSigned, c.width);
    Value r;
    switch (kind) {
      case Arith::Add:
        r = make<mlir::arith::AddIOp>(rw, loc, a, b);
        break;
      case Arith::Sub:
        r = make<mlir::arith::SubIOp>(rw, loc, a, b);
        break;
      case Arith::Mul:
        r = make<mlir::arith::MulIOp>(rw, loc, a, b);
        break;
      case Arith::Div:
        r = c.isSigned ? Value(make<mlir::arith::DivSIOp>(rw, loc, a, b))
                       : Value(make<mlir::arith::DivUIOp>(rw, loc, a, b));
        break;
      case Arith::Rem:
        r = c.isSigned ? Value(make<mlir::arith::RemSIOp>(rw, loc, a, b))
                       : Value(make<mlir::arith::RemUIOp>(rw, loc, a, b));
        break;
      // Extended to the computation width, the operands' bits agree with
      // the exact integers', so these are exact (Pia.td).
      case Arith::BAnd:
        r = make<mlir::arith::AndIOp>(rw, loc, a, b);
        break;
      case Arith::BOr:
        r = make<mlir::arith::OrIOp>(rw, loc, a, b);
        break;
      case Arith::BXor:
        r = make<mlir::arith::XOrIOp>(rw, loc, a, b);
        break;
      case Arith::Shl:
        r = make<mlir::arith::ShLIOp>(rw, loc, a, b);
        break;
      case Arith::Shr:
        r = c.isSigned ? Value(make<mlir::arith::ShRSIOp>(rw, loc, a, b))
                       : Value(make<mlir::arith::ShRUIOp>(rw, loc, a, b));
        break;
    }
    // A proved result lies in the result type, which the computation
    // width holds, so the operation cannot wrap there: `nsw` in a signed
    // width and `nuw` in an unsigned one, which LLVM uses to widen
    // induction variables and fold address arithmetic. Not when the build
    // accepted unproved goals, since one of them may be this one.
    if (mode == OverflowMode::proof &&
        (kind == Arith::Add || kind == Arith::Sub || kind == Arith::Mul ||
         kind == Arith::Shl) &&
        op->hasAttr(kFact))
      if (auto f = mlir::dyn_cast_or_null<
              mlir::arith::ArithIntegerOverflowFlagsInterface>(
              r.getDefiningOp()))
        f->setAttr(f.getIntegerOverflowAttrName(),
                   mlir::arith::IntegerOverflowFlagsAttr::get(
                       rw.getContext(),
                       c.isSigned ? mlir::arith::IntegerOverflowFlags::nsw
                                  : mlir::arith::IntegerOverflowFlags::nuw));
    rw.replaceOp(op, finish(rw, loc, r, c, res, mode));
    return mlir::success();
  }

  // `a +| b` or `a -| b` into a machine integer type, from operands it
  // holds, as LLVM's saturating intrinsic in that width. Computed exactly
  // in a wider width and clamped, an i64 sum becomes an i128 add and
  // umin, which x86 lowers to five instructions and LLVM never folds back
  // (#1081); uadd.sat is add and sbb/or. Only at 64 bits: a narrower
  // clamp stays in arith, where a loop of them can still be raised to a
  // linalg map and vectorised, and LLVM folds it into the intrinsic itself.
  // Null when the shape doesn't fit.
  static Value saturating(mlir::ConversionPatternRewriter &rw, Location loc,
                          OpAdaptor adaptor, IntType lt, IntType rt,
                          IntType res, OverflowMode mode) {
    if (mode != OverflowMode::saturate ||
        (kind != Arith::Add && kind != Arith::Sub) || !isFullWidth(res))
      return {};
    Range rr = rangeOf(res);
    auto within = [&](const Range &r) {
      return r.lo.sge(rr.lo) && r.hi.sle(rr.hi);
    };
    if (!within(rangeOf(lt)) || !within(rangeOf(rt)))
      return {};
    Repr out = reprOf(rr);
    if (out.width < 64)
      return {};
    Value a = resize(rw, loc, adaptor.getLhs(), reprOf(lt).isSigned, out.width);
    Value b = resize(rw, loc, adaptor.getRhs(), reprOf(rt).isSigned, out.width);
    if (kind == Arith::Add)
      return out.isSigned ? Value(make<mlir::LLVM::SAddSat>(rw, loc, a, b))
                          : Value(make<mlir::LLVM::UAddSat>(rw, loc, a, b));
    return out.isSigned ? Value(make<mlir::LLVM::SSubSat>(rw, loc, a, b))
                        : Value(make<mlir::LLVM::USubSat>(rw, loc, a, b));
  }
};

// `clz`, `ctz`, `popcount` and `bswap` on the w-bit machine integer of an
// unsigned operand, through LLVM's intrinsics, which arm64 has instructions
// for (clz, rbit + clz, cnt, rev). A zero operand counts w (no poison).
template <typename OpTy>
struct BitLowering : mlir::OpConversionPattern<OpTy> {
  using mlir::OpConversionPattern<OpTy>::OpConversionPattern;
  using OpAdaptor = typename OpTy::Adaptor;
  LogicalResult matchAndRewrite(
      OpTy op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto in = mlir::cast<IntType>(op.getInput().getType());
    auto res = mlir::cast<IntType>(op.getResult().getType());
    unsigned w = in.getStorageWidth();
    Value x = resize(rw, loc, adaptor.getInput(), false, w);
    Type t = rw.getIntegerType(w);
    Value r;
    if constexpr (std::is_same_v<OpTy, ClzOp>)
      r = make<mlir::LLVM::CountLeadingZerosOp>(rw, loc, t, x, false);
    else if constexpr (std::is_same_v<OpTy, CtzOp>)
      r = make<mlir::LLVM::CountTrailingZerosOp>(rw, loc, t, x, false);
    else if constexpr (std::is_same_v<OpTy, PopcountOp>)
      r = make<mlir::LLVM::CtPopOp>(rw, loc, t, x);
    else
      r = w == 8 ? x : Value(make<mlir::LLVM::ByteSwapOp>(rw, loc, t, x));
    rw.replaceOp(op, resize(rw, loc, r, false, reprOf(res).width));
    return mlir::success();
  }
};

// `rotl x n` and `rotr x n` are funnel shifts of x with itself, at w bits.
// The amount is proved to be below w.
template <typename OpTy>
struct RotateLowering : mlir::OpConversionPattern<OpTy> {
  using mlir::OpConversionPattern<OpTy>::OpConversionPattern;
  using OpAdaptor = typename OpTy::Adaptor;
  LogicalResult matchAndRewrite(
      OpTy op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto in = mlir::cast<IntType>(op.getValue().getType());
    auto at = mlir::cast<IntType>(op.getAmount().getType());
    auto res = mlir::cast<IntType>(op.getResult().getType());
    unsigned w = in.getStorageWidth();
    Value x = resize(rw, loc, adaptor.getValue(), false, w);
    Value n = resize(rw, loc, adaptor.getAmount(), reprOf(at).isSigned, w);
    Type t = rw.getIntegerType(w);
    Value r;
    if constexpr (std::is_same_v<OpTy, RotlOp>)
      r = make<mlir::LLVM::FshlOp>(rw, loc, t, x, x, n);
    else
      r = make<mlir::LLVM::FshrOp>(rw, loc, t, x, x, n);
    rw.replaceOp(op, resize(rw, loc, r, false, reprOf(res).width));
    return mlir::success();
  }
};

struct ConvertLowering : mlir::OpConversionPattern<ConvertOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      ConvertOp op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    auto in = mlir::cast<IntType>(op.getInput().getType());
    auto res = mlir::cast<IntType>(op.getResult().getType());
    Repr c = reprOf(join(rangeOf(in), rangeOf(res)));
    Value v = resize(rw, op.getLoc(), adaptor.getInput(), reprOf(in).isSigned,
                     c.width);
    rw.replaceOp(op, finish(rw, op.getLoc(), v, c, res, op.getOverflow()));
    return mlir::success();
  }
};

// Floats and integers (M11). A range integer is held in its repr, whose
// signedness says which LLVM conversion reads it. Truncation toward zero is
// what fptosi and fptoui do, and the verifier proved the result fits the
// target's range, so neither can produce LLVM's poison.
struct IntToFloatLowering : mlir::OpConversionPattern<IntToFloatOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(IntToFloatOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Type t = op.getResult().getType();
    if (reprOf(mlir::cast<IntType>(op.getInput().getType())).isSigned)
      rw.replaceOpWithNewOp<mlir::arith::SIToFPOp>(op, t, adaptor.getInput());
    else
      rw.replaceOpWithNewOp<mlir::arith::UIToFPOp>(op, t, adaptor.getInput());
    return mlir::success();
  }
};

struct FloatToIntLowering : mlir::OpConversionPattern<FloatToIntOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(FloatToIntOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Repr r = reprOf(mlir::cast<IntType>(op.getResult().getType()));
    Type t = rw.getIntegerType(r.width);
    if (r.isSigned)
      rw.replaceOpWithNewOp<mlir::arith::FPToSIOp>(op, t, adaptor.getInput());
    else
      rw.replaceOpWithNewOp<mlir::arith::FPToUIOp>(op, t, adaptor.getInput());
    return mlir::success();
  }
};

// IRGen gives `to_bits` and `from_bits` the unsigned type of the float's
// width, whose repr is that width, so both are a bitcast.
template <typename OpTy>
struct BitcastLowering : mlir::OpConversionPattern<OpTy> {
  using mlir::OpConversionPattern<OpTy>::OpConversionPattern;
  using OpAdaptor = typename OpTy::Adaptor;
  LogicalResult
  matchAndRewrite(OpTy op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Type t = this->getTypeConverter()->convertType(op.getResult().getType());
    rw.replaceOpWithNewOp<mlir::arith::BitcastOp>(op, t, adaptor.getInput());
    return mlir::success();
  }
};

struct CmpLowering : mlir::OpConversionPattern<CmpOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      CmpOp op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    using mlir::arith::CmpIPredicate;
    Location loc = op.getLoc();
    auto lt = mlir::cast<IntType>(op.getLhs().getType());
    auto rt = mlir::cast<IntType>(op.getRhs().getType());
    Repr c = reprOf(join(rangeOf(lt), rangeOf(rt)));
    Value a = resize(rw, loc, adaptor.getLhs(), reprOf(lt).isSigned, c.width);
    Value b = resize(rw, loc, adaptor.getRhs(), reprOf(rt).isSigned, c.width);
    CmpIPredicate p = CmpIPredicate::eq;
    switch (op.getPredicate()) {
      case CmpPredicate::eq: p = CmpIPredicate::eq; break;
      case CmpPredicate::ne: p = CmpIPredicate::ne; break;
      case CmpPredicate::lt:
        p = c.isSigned ? CmpIPredicate::slt : CmpIPredicate::ult;
        break;
      case CmpPredicate::le:
        p = c.isSigned ? CmpIPredicate::sle : CmpIPredicate::ule;
        break;
      case CmpPredicate::gt:
        p = c.isSigned ? CmpIPredicate::sgt : CmpIPredicate::ugt;
        break;
      case CmpPredicate::ge:
        p = c.isSigned ? CmpIPredicate::sge : CmpIPredicate::uge;
        break;
    }
    rw.replaceOpWithNewOp<mlir::arith::CmpIOp>(op, p, a, b);
    return mlir::success();
  }
};

struct ToIndexLowering : mlir::OpConversionPattern<ToIndexOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      ToIndexOp op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    Type index = rw.getIndexType();
    if (reprOf(mlir::cast<IntType>(op.getInput().getType())).isSigned)
      rw.replaceOpWithNewOp<mlir::arith::IndexCastOp>(op, index,
                                                      adaptor.getInput());
    else
      rw.replaceOpWithNewOp<mlir::arith::IndexCastUIOp>(op, index,
                                                        adaptor.getInput());
    return mlir::success();
  }
};

struct FromIndexLowering : mlir::OpConversionPattern<FromIndexOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      FromIndexOp op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    // The index is proved to lie in the result type, so it is non-negative.
    Type t = getTypeConverter()->convertType(op.getResult().getType());
    rw.replaceOpWithNewOp<mlir::arith::IndexCastUIOp>(op, t,
                                                      adaptor.getInput());
    return mlir::success();
  }
};

struct LenLowering : mlir::OpConversionPattern<LenOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      LenOp op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    if (auto array = mlir::dyn_cast<ArrayType>(op.getBuffer().getType())) {
      rw.replaceOpWithNewOp<mlir::arith::ConstantIndexOp>(
          op, static_cast<int64_t>(array.getLength()));
      return mlir::success();
    }
    rw.replaceOpWithNewOp<mlir::memref::DimOp>(op, adaptor.getBuffer(), 0);
    return mlir::success();
  }
};

// A pointer to a fixed array's first element, to load or store it whole.
Value arrayPointer(OpBuilder &b, Location loc, Value array) {
  auto ptr = mlir::LLVM::LLVMPointerType::get(b.getContext());
  Value at = make<mlir::arith::IndexCastOp>(b, loc, b.getI64Type(),
                                            firstAddress(b, loc, array));
  return make<mlir::LLVM::IntToPtrOp>(b, loc, ptr, at);
}

// `at`, carrying the alias scopes resolveFacts gave `op` (#807) to the
// LLVM load or store the lowering makes from it, which keeps the location
// through the affine and vector passes too (settleAliases).
Location withScopes(mlir::Operation *op, Location at) {
  llvm::SmallVector<mlir::NamedAttribute> carried;
  for (llvm::StringRef name : {kAliasScopes, kNoAliasScopes, kAccessGroups})
    if (auto a = op->getAttrOfType<mlir::ArrayAttr>(name))
      carried.push_back(mlir::NamedAttribute(
          mlir::StringAttr::get(op->getContext(), name), a));
  if (carried.empty())
    return at;
  return mlir::FusedLoc::get(
      op->getContext(), {at},
      mlir::DictionaryAttr::get(op->getContext(), carried));
}

Value sliceFromPtr(OpBuilder &rw, Location loc, mlir::MemRefType type, Value p,
                   Value n);

struct LoadLowering : mlir::OpConversionPattern<LoadOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      LoadOp op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    // A load of a range type's element carries its `range` (#680) to the
    // LLVM load, in its location, which the conversion keeps
    // (settleRanges).
    Location at = op.getLoc();
    if (auto range = op->getAttrOfType<mlir::LLVM::ConstantRangeAttr>(kRange))
      at = mlir::FusedLoc::get(rw.getContext(), {at}, range);
    at = withScopes(op, at);
    if (op->hasAttr(PiaDialect::getInPlaceAttrName()) &&
        mlir::isa<ArrayType>(op.getType()))
      return readInPlace(op, adaptor, rw);
    Value load = make<mlir::memref::LoadOp>(
        rw, at, adaptor.getBuffer(), mlir::ValueRange{adaptor.getIndex()});
    Type want = getTypeConverter()->convertType(op.getType());
    // An array from a buffer of arrays is a value: a copy, on the stack,
    // of the row.
    if (mlir::isa<ArrayType>(op.getType())) {
      auto m = mlir::dyn_cast_or_null<mlir::MemRefType>(want);
      if (!m || !mlir::isa<mlir::LLVM::LLVMStructType>(load.getType()))
        return mlir::failure();
      // One slot per load, at the function's entry: an alloca where the
      // load is would take new stack on every iteration of a loop around
      // it and never give it back, so a long loop overflows the stack.
      // The slot is filled again at each load, so a row is good until the
      // same load runs again; one carried to the next iteration through
      // a terminator keeps its own slot where it is made.
      auto fn = op->getParentOfType<mlir::func::FuncOp>();
      bool carried = llvm::any_of(op->getUsers(), [](mlir::Operation *u) {
        return u->hasTrait<mlir::OpTrait::IsTerminator>();
      });
      Value row;
      if (fn && !carried) {
        mlir::OpBuilder::InsertionGuard guard(rw);
        rw.setInsertionPointToStart(&fn.getBody().front());
        row = make<mlir::memref::AllocaOp>(rw, op.getLoc(), m);
      } else {
        row = make<mlir::memref::AllocaOp>(rw, op.getLoc(), m);
      }
      make<mlir::LLVM::StoreOp>(rw, op.getLoc(), load,
                                arrayPointer(rw, op.getLoc(), row));
      rw.replaceOp(op, row);
      return mlir::success();
    }
    // A function reference is held as its address (ADR 0071), and is a
    // function value again once read.
    if (want && mlir::isa<mlir::FunctionType>(want)) {
      auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
      load = make<mlir::LLVM::IntToPtrOp>(rw, op.getLoc(), ptr, load);
      load = make<mlir::UnrealizedConversionCastOp>(rw, op.getLoc(), want, load)
                 .getResult(0);
    }
    rw.replaceOp(op, load);
    return mlir::success();
  }

  // The row where it lies in the buffer, which its part is written through
  // (#2410): a view of its elements, with no copy.
  LogicalResult readInPlace(LoadOp op, OpAdaptor adaptor,
                            mlir::ConversionPatternRewriter &rw) const {
    Location loc = op.getLoc();
    auto want = mlir::dyn_cast_or_null<mlir::MemRefType>(
        getTypeConverter()->convertType(op.getType()));
    auto buffer = mlir::cast<mlir::MemRefType>(adaptor.getBuffer().getType());
    if (!want ||
        !mlir::isa<mlir::LLVM::LLVMStructType>(buffer.getElementType()))
      return mlir::failure();
    auto i64 = rw.getI64Type();
    Value index =
        make<mlir::arith::IndexCastOp>(rw, loc, i64, adaptor.getIndex());
    Value row = make<mlir::LLVM::GEPOp>(
        rw, loc, mlir::LLVM::LLVMPointerType::get(rw.getContext()),
        buffer.getElementType(), arrayPointer(rw, loc, adaptor.getBuffer()),
        mlir::ValueRange{index});
    auto array = mlir::cast<ArrayType>(op.getType());
    Value n = make<mlir::LLVM::ConstantOp>(
        rw, loc, i64, rw.getI64IntegerAttr(array.getLength()));
    rw.replaceOp(op, sliceFromPtr(rw, loc, want, row, n));
    return mlir::success();
  }
};

// Constant data: a private constant memref.global, which LLVM places in
// read-only data, shared by every use of the same constant.
struct ConstArrayLowering : mlir::OpConversionPattern<ConstArrayOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      ConstArrayOp op, OpAdaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto type = mlir::dyn_cast_or_null<mlir::MemRefType>(
        getTypeConverter()->convertType(op.getType()));
    if (!type) return mlir::failure();
    auto elem = mlir::dyn_cast<mlir::IntegerType>(type.getElementType());
    if (!elem)
      return op.emitError() << "a constant array holds integers for now";
    llvm::SmallVector<APInt> values;
    for (mlir::Attribute a : op.getValues())
      values.push_back(
          mlir::cast<mlir::IntegerAttr>(a).getValue().sextOrTrunc(
              elem.getWidth()));
    auto init = mlir::DenseIntElementsAttr::get(
        mlir::RankedTensorType::get({type.getDimSize(0)}, elem), values);

    auto module = op->getParentOfType<mlir::ModuleOp>();
    std::string base =
        cat("__pia_const_",
            (op.getLabel() ? op.getLabel()->str() : std::string("lit")));
    // Reuse a global with this name and these values; otherwise pick a
    // fresh name.
    std::string name = base;
    for (unsigned n = 1;; ++n) {
      auto g = module.lookupSymbol<mlir::memref::GlobalOp>(name);
      if (!g) {
        mlir::OpBuilder::InsertionGuard guard(rw);
        rw.setInsertionPointToStart(module.getBody());
        make<mlir::memref::GlobalOp>(
            rw, loc, name, rw.getStringAttr("private"), type, init,
            /*constant=*/true, /*alignment=*/mlir::IntegerAttr());
        break;
      }
      if (g.getType() == type && g.getInitialValueAttr() == init) break;
      name = cat(base, "_", n);
    }
    rw.replaceOpWithNewOp<mlir::memref::GetGlobalOp>(op, type, name);
    return mlir::success();
  }
};

// Module state (ADR 0120): one writable global per state, made once and
// shared by every entry wrapper that binds it. It is private to the
// object, since importers never name another module's state.
struct StateLowering : mlir::OpConversionPattern<StateOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(StateOp op, OpAdaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto type = mlir::dyn_cast_or_null<mlir::MemRefType>(
        getTypeConverter()->convertType(op.getType()));
    if (!type)
      return mlir::failure();
    Type elem = type.getElementType();
    // A static has no arrays: its initial value is constants (constantLeaves).
    if (mlir::isa<mlir::LLVM::LLVMStructType>(elem) && isZero(op.getInit()) &&
        !op.getSymbol().starts_with(kStaticPrefix)) {
      rw.replaceOp(op, arrayState(op, type, rw));
      return mlir::success();
    }
    // An integer, or an index: half of a slice (splitSliceBuffers).
    unsigned width = 0;
    if (auto it = mlir::dyn_cast<mlir::IntegerType>(elem))
      width = it.getWidth();
    else if (mlir::isa<mlir::IndexType>(elem))
      width = mlir::IndexType::kInternalStorageBitWidth;
    if (!width || op.getInit().size() != 1)
      return op.emitError() << "a module state holds integers, bools, "
                               "slices, and records and variants of them, "
                               "for now";
    APInt v = mlir::cast<mlir::IntegerAttr>(op.getInit()[0])
                  .getValue()
                  .sextOrTrunc(width);
    auto init = mlir::DenseIntElementsAttr::get(
        mlir::RankedTensorType::get({type.getDimSize(0)}, elem), {v});
    auto module = op->getParentOfType<mlir::ModuleOp>();
    llvm::StringRef name = op.getSymbol();
    if (!module.lookupSymbol<mlir::memref::GlobalOp>(name)) {
      mlir::OpBuilder::InsertionGuard guard(rw);
      rw.setInsertionPointToStart(module.getBody());
      // An instance of a generic type's static is shared by every object
      // that uses it (ADR 0120, section 2): public here, and weak once it
      // is an LLVM global, so the linker keeps one.
      make<mlir::memref::GlobalOp>(
          rw, loc, name,
          rw.getStringAttr(name.starts_with(kStaticPrefix) ? "public"
                                                           : "private"),
          type, init,
          /*constant=*/false, /*alignment=*/mlir::IntegerAttr());
    }
    rw.replaceOpWithNewOp<mlir::memref::GetGlobalOp>(op, type, name);
    return mlir::success();
  }

  static bool isZero(mlir::ArrayAttr init) {
    return llvm::all_of(
        init.getAsRange<mlir::IntegerAttr>(),
        [](mlir::IntegerAttr a) { return a.getValue().isZero(); });
  }

  // A state that holds an array, or the array field of one that holds a
  // record (#2410): a global of zeros, which the launch gives its initial
  // value.
  static Value arrayState(StateOp op, mlir::MemRefType type,
                          mlir::ConversionPatternRewriter &rw) {
    Location loc = op.getLoc();
    auto module = op->getParentOfType<mlir::ModuleOp>();
    llvm::StringRef name = op.getSymbol();
    if (!module.lookupSymbol<mlir::LLVM::GlobalOp>(name)) {
      mlir::OpBuilder::InsertionGuard guard(rw);
      rw.setInsertionPointToStart(module.getBody());
      Type room = type.getElementType();
      auto global = make<mlir::LLVM::GlobalOp>(
          rw, loc, room, /*isConstant=*/false, mlir::LLVM::Linkage::Internal,
          name, mlir::Attribute());
      rw.createBlock(&global.getInitializerRegion());
      Value zero = make<mlir::LLVM::ZeroOp>(rw, loc, room);
      make<mlir::LLVM::ReturnOp>(rw, loc, zero);
    }
    Value at = make<mlir::LLVM::AddressOfOp>(
        rw, loc, mlir::LLVM::LLVMPointerType::get(rw.getContext()), name);
    Value one = make<mlir::LLVM::ConstantOp>(rw, loc, rw.getI64Type(),
                                             rw.getI64IntegerAttr(1));
    return sliceFromPtr(rw, loc, type, at, one);
  }
};

// `xs.[lo .. hi]`: the same storage, from the buffer's offset plus lo, with
// hi - lo elements.
struct SliceLowering : mlir::OpConversionPattern<SliceOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      SliceOp op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto type = mlir::dyn_cast_or_null<mlir::MemRefType>(
        getTypeConverter()->convertType(op.getType()));
    if (!type) return mlir::failure();
    Value src = adaptor.getBuffer();
    auto meta = make<mlir::memref::ExtractStridedMetadataOp>(rw, loc, src);
    Value offset = make<mlir::arith::AddIOp>(rw, loc, meta.getOffset(),
                                             adaptor.getLo());
    Value size =
        make<mlir::arith::SubIOp>(rw, loc, adaptor.getHi(), adaptor.getLo());
    rw.replaceOpWithNewOp<mlir::memref::ReinterpretCastOp>(
        op, type, src, mlir::OpFoldResult(offset),
        llvm::ArrayRef<mlir::OpFoldResult>{size},
        llvm::ArrayRef<mlir::OpFoldResult>{rw.getIndexAttr(1)});
    return mlir::success();
  }
};

// Where storage for a value made at `l` is, once it is moved to the start of
// `f`, so that a function allocates once however often a loop makes it: at
// the function's own line, so that a debugger's breakpoint on the value's
// line stops where the value is made. It keeps the local's name, and where
// that was declared.
Location atStart(Location l, mlir::func::FuncOp f) {
  if (transforms::waitedAt(l))
    return l;
  if (auto named = mlir::dyn_cast<mlir::NameLoc>(l))
    return mlir::NameLoc::get(named.getName(), atStart(named.getChildLoc(), f));
  if (auto local = mlir::dyn_cast<mlir::FusedLoc>(l))
    if (auto meta =
            mlir::dyn_cast_or_null<mlir::DictionaryAttr>(local.getMetadata())) {
      mlir::NamedAttrList with(meta);
      with.set("declared", mlir::LocationAttr(l));
      return mlir::FusedLoc::get(l.getContext(), {f.getLoc()},
                                 with.getDictionary(l.getContext()));
    }
  return f.getLoc();
}

// Storage of `type` for a value made by `op`, at the start of its function: one
// made in a branch or a loop would give the function a frame whose size is
// known only when it runs, which no stack bound can be checked against.
Value storageAtStart(mlir::Operation *op, mlir::MemRefType type,
                     mlir::ConversionPatternRewriter &rw) {
  auto fn = op->getParentOfType<mlir::func::FuncOp>();
  if (!fn)
    return make<mlir::memref::AllocaOp>(rw, op->getLoc(), type);
  mlir::OpBuilder::InsertionGuard guard(rw);
  rw.setInsertionPointToStart(&fn.getBody().front());
  return make<mlir::memref::AllocaOp>(rw, atStart(op->getLoc(), fn), type);
}

// An empty slice, the unused payload of a variant: zero elements of no
// storage in particular.
struct EmptyLowering : mlir::OpConversionPattern<EmptyOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      EmptyOp op, OpAdaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    auto type = mlir::dyn_cast_or_null<mlir::MemRefType>(
        getTypeConverter()->convertType(op.getType()));
    if (!type) return mlir::failure();
    auto none = mlir::MemRefType::get({0}, type.getElementType());
    Value storage = storageAtStart(op, none, rw);
    rw.replaceOpWithNewOp<mlir::memref::CastOp>(op, type, storage);
    return mlir::success();
  }
};

// What a local holds from here on, which DebugInfo.cpp takes away once it
// has told the debugger.
struct DebugLocalLowering : mlir::OpConversionPattern<DebugLocalOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(DebugLocalOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    rw.replaceOpWithNewOp<DebugLocalOp>(op, adaptor.getValues());
    return mlir::success();
  }
};

// A `with_arena`'s memory (#70): stack storage made once on entry to the
// function, so a `with_arena` in a loop does not grow the stack, and
// zeroed each time the `with_arena` is entered.
struct ErasedLowering : mlir::OpConversionPattern<ErasedOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      ErasedOp op, OpAdaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    Type t = getTypeConverter()->convertType(op.getType());
    if (!t) return mlir::failure();
    // Spec state's storage (ADR 0058) that a loop or a record still
    // carries: nothing reads or writes it, so a view of one byte of the
    // frame, at the type the carrier needs, stands in for it.
    if (auto m = mlir::dyn_cast<mlir::MemRefType>(t)) {
      auto one = mlir::MemRefType::get({1}, m.getElementType());
      Value cell = storageAtStart(op, one, rw);
      llvm::SmallVector<mlir::OpFoldResult> sizes, strides;
      // A dynamic size must be a value: a constant attribute would give
      // the cast a static shape that its dynamic result type disagrees
      // with.
      Value none;
      for (int64_t d : m.getShape()) {
        if (d == mlir::ShapedType::kDynamic && !none)
          none = make<mlir::arith::ConstantIndexOp>(rw, op.getLoc(), 0);
        sizes.push_back(d == mlir::ShapedType::kDynamic
                            ? mlir::OpFoldResult(none)
                            : mlir::OpFoldResult(rw.getIndexAttr(d)));
        strides.push_back(rw.getIndexAttr(1));
      }
      rw.replaceOpWithNewOp<mlir::memref::ReinterpretCastOp>(
          op, m, cell, rw.getIndexAttr(0), sizes, strides);
      return mlir::success();
    }
    rw.replaceOpWithNewOp<mlir::arith::ConstantOp>(op, t, rw.getZeroAttr(t));
    return mlir::success();
  }
};

// A contract's integers in a test build (ADR 0101, section 3).
struct WidenLowering : mlir::OpConversionPattern<WidenOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(WidenOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Repr r = reprOf(mlir::cast<IntType>(op.getInput().getType()));
    rw.replaceOp(op,
                 resize(rw, op.getLoc(), adaptor.getInput(), r.isSigned, 128));
    return mlir::success();
  }
};

struct NarrowLowering : mlir::OpConversionPattern<NarrowOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(NarrowOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Repr r = reprOf(mlir::cast<IntType>(op.getResult().getType()));
    rw.replaceOp(op, resize(rw, op.getLoc(), adaptor.getInput(),
                            /*isSigned=*/true, r.width));
    return mlir::success();
  }
};

// Copied element by element: memref.copy of a slice, whose offset is
// dynamic, may lower to a call of MLIR's own runtime, which a test's
// harness does not link.
struct SnapshotLowering : mlir::OpConversionPattern<SnapshotOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(SnapshotOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    Value src = adaptor.getBuffer();
    auto type = mlir::cast<mlir::MemRefType>(src.getType());
    auto plain = mlir::MemRefType::get(type.getShape(), type.getElementType());
    Value n = make<mlir::memref::DimOp>(rw, loc, src, 0);
    llvm::SmallVector<Value> sizes;
    if (type.isDynamicDim(0))
      sizes.push_back(n);
    Value copy = make<mlir::memref::AllocOp>(rw, loc, plain, sizes);
    Value zero = make<mlir::arith::ConstantIndexOp>(rw, loc, 0);
    Value one = make<mlir::arith::ConstantIndexOp>(rw, loc, 1);
    auto loop = make<mlir::scf::ForOp>(rw, loc, zero, n, one);
    {
      OpBuilder::InsertionGuard guard(rw);
      rw.setInsertionPointToStart(loop.getBody());
      Value at = loop.getInductionVar();
      Value x = make<mlir::memref::LoadOp>(rw, loc, src, at);
      make<mlir::memref::StoreOp>(rw, loc, x, copy, at);
    }
    if (plain != type)
      copy = make<mlir::memref::CastOp>(rw, loc, type, copy);
    rw.replaceOp(op, copy);
    return mlir::success();
  }
};

// `pia.copy src, dst`: memref.copy of every element.
struct CopyLowering : mlir::OpConversionPattern<CopyOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      CopyOp op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    rw.replaceOpWithNewOp<mlir::memref::CopyOp>(op, adaptor.getSrc(),
                                                adaptor.getDst());
    return mlir::success();
  }
};

struct RegionLowering : mlir::OpConversionPattern<RegionOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      RegionOp op, OpAdaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto type = mlir::dyn_cast_or_null<mlir::MemRefType>(
        getTypeConverter()->convertType(op.getType()));
    if (!type) return mlir::failure();
    Type elem = type.getElementType();
    auto fn = op->getParentOfType<mlir::func::FuncOp>();
    // A row of a local array of fixed arrays, such as `[box Shape; 2]`
    // whose boxes are cache lines, is the row's C layout (#1372).
    if (!mlir::isa<mlir::IntegerType, mlir::IndexType, mlir::FloatType,
                   mlir::LLVM::LLVMStructType>(elem) ||
        !fn)
      return mlir::failure();
    Value storage;
    {
      mlir::OpBuilder::InsertionGuard guard(rw);
      rw.setInsertionPointToStart(&fn.getBody().front());
      storage = make<mlir::memref::AllocaOp>(rw, atStart(loc, fn), type);
    }
    // Zero is all bits clear for an integer and for a float (+0.0).
    // An array of indices is a lowered array of slices' addresses or
    // lengths (splitSliceBuffers): zero is an empty slice.
    // A row is zero in every word.
    Value zero;
    if (mlir::isa<mlir::LLVM::LLVMStructType>(elem)) {
      zero = make<mlir::LLVM::ZeroOp>(rw, loc, elem);
    } else {
      mlir::TypedAttr zeroAttr =
          mlir::isa<mlir::FloatType>(elem)
              ? mlir::TypedAttr(rw.getFloatAttr(elem, 0.0))
          : mlir::isa<mlir::IndexType>(elem)
              ? mlir::TypedAttr(rw.getIndexAttr(0))
              : mlir::TypedAttr(rw.getIntegerAttr(elem, 0));
      zero = make<mlir::arith::ConstantOp>(rw, loc, elem, zeroAttr);
    }
    Value lo = make<mlir::arith::ConstantIndexOp>(rw, loc, 0);
    Value hi = make<mlir::arith::ConstantIndexOp>(
        rw, loc, static_cast<int64_t>(op.getType().getLength()));
    Value one = make<mlir::arith::ConstantIndexOp>(rw, loc, 1);
    auto loop = make<mlir::scf::ForOp>(rw, loc, lo, hi, one);
    {
      mlir::OpBuilder::InsertionGuard guard(rw);
      rw.setInsertionPoint(loop.getBody()->getTerminator());
      make<mlir::memref::StoreOp>(rw, loc, zero, storage,
                                  mlir::ValueRange{loop.getInductionVar()});
    }
    rw.replaceOp(op, storage);
    return mlir::success();
  }
};

// Builds a memref descriptor `{p, p, 0, [n], [1]}` for `n` elements at `p`.
Value sliceFromPtr(OpBuilder &rw, Location loc, mlir::MemRefType type, Value p,
                   Value n) {
  auto i64 = rw.getI64Type();
  auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
  auto dims = mlir::LLVM::LLVMArrayType::get(i64, 1);
  auto desc = mlir::LLVM::LLVMStructType::getLiteral(
      rw.getContext(), {ptr, ptr, i64, dims, dims});
  Value zero =
      make<mlir::LLVM::ConstantOp>(rw, loc, i64, rw.getI64IntegerAttr(0));
  Value one =
      make<mlir::LLVM::ConstantOp>(rw, loc, i64, rw.getI64IntegerAttr(1));
  Value d = make<mlir::LLVM::UndefOp>(rw, loc, desc);
  auto insert = [&](Value v, llvm::ArrayRef<int64_t> at) {
    d = make<mlir::LLVM::InsertValueOp>(rw, loc, d, v, at);
  };
  insert(p, {0});
  insert(p, {1});
  insert(zero, {2});
  insert(n, {3, 0});
  insert(one, {4, 0});
  return make<mlir::UnrealizedConversionCastOp>(rw, loc, mlir::TypeRange{type},
                                                mlir::ValueRange{d})
      .getResult(0);
}

// `unsafe view addr n`: a memref descriptor over foreign memory, built
// as the LLVM struct a memref lowers to, so its uses lower as usual.
// The memref descriptor of the `length` elements at the address `addr`,
// an i64: no offset, unit stride.
Value sliceAt(mlir::ConversionPatternRewriter &rw, Location loc,
              mlir::MemRefType type, Value addr, Value length) {
  auto i64 = rw.getI64Type();
  auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
  Value p = make<mlir::LLVM::IntToPtrOp>(rw, loc, ptr, addr);
  Value n = make<mlir::arith::IndexCastOp>(rw, loc, i64, length);
  return sliceFromPtr(rw, loc, type, p, n);
}

// Embedded binary blob (ADR 0070): for non-empty blobs, declare an external
// constant llvm.mlir.global (populated directly with a ConstantDataArray in
// translate()) and wrap its address in a slice descriptor; for empty blobs,
// cast a zero-length stack allocation as in EmptyLowering.
struct EmbedLowering : mlir::OpConversionPattern<EmbedOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(EmbedOp op, OpAdaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto sliceType = mlir::dyn_cast_or_null<mlir::MemRefType>(
        getTypeConverter()->convertType(op.getType()));
    if (!sliceType)
      return mlir::failure();
    int64_t len = op.getLength();
    if (len == 0) {
      auto none = mlir::MemRefType::get({0}, sliceType.getElementType());
      Value storage = storageAtStart(op, none, rw);
      rw.replaceOpWithNewOp<mlir::memref::CastOp>(op, sliceType, storage);
      return mlir::success();
    }
    auto i8 = rw.getI8Type();
    auto i64 = rw.getI64Type();
    auto arrType = mlir::LLVM::LLVMArrayType::get(i8, len);
    auto module = op->getParentOfType<mlir::ModuleOp>();
    llvm::StringRef sym = op.getSymbol();
    if (!module.lookupSymbol<mlir::LLVM::GlobalOp>(sym)) {
      mlir::OpBuilder::InsertionGuard guard(rw);
      rw.setInsertionPointToStart(module.getBody());
      make<mlir::LLVM::GlobalOp>(rw, loc, arrType, /*isConstant=*/true,
                                 mlir::LLVM::Linkage::External, sym,
                                 mlir::Attribute());
    }
    auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    Value p = make<mlir::LLVM::AddressOfOp>(rw, loc, ptr, sym);
    Value n =
        make<mlir::LLVM::ConstantOp>(rw, loc, i64, rw.getI64IntegerAttr(len));
    rw.replaceOp(op, sliceFromPtr(rw, loc, sliceType, p, n));
    return mlir::success();
  }
};

// State made of atomic cells (ADR 0132, section 9): a global of their bytes,
// in cache lines of its own, so that threads that write the cells do not slow
// down those that use what lies beside them.
struct CellsLowering : mlir::OpConversionPattern<CellsOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(CellsOp op, OpAdaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    constexpr uint64_t kApart = 128;
    Location loc = op.getLoc();
    auto type = mlir::dyn_cast_or_null<mlir::MemRefType>(
        getTypeConverter()->convertType(op.getType()));
    if (!type)
      return mlir::failure();
    auto module = op->getParentOfType<mlir::ModuleOp>();
    llvm::StringRef name = op.getSymbol();
    if (!module.lookupSymbol<mlir::LLVM::GlobalOp>(name)) {
      mlir::OpBuilder::InsertionGuard guard(rw);
      rw.setInsertionPointToStart(module.getBody());
      uint64_t width = type.getElementTypeBitWidth();
      uint64_t bytes = std::max<uint64_t>(1, (width + 7) / 8);
      uint64_t size = llvm::alignTo(bytes * op.getCount(), kApart);
      auto room = mlir::LLVM::LLVMArrayType::get(rw.getI8Type(), size);
      // Both targets are little-endian.
      std::string start;
      if (op.getFirst() != 0) {
        start.assign(size, '\0');
        for (uint64_t i = 0; i < bytes; ++i)
          start[i] = static_cast<char>(op.getFirst() >> (8 * i));
      }
      auto global = make<mlir::LLVM::GlobalOp>(
          rw, loc, room, /*isConstant=*/false,
          name.starts_with(kStaticPrefix) ? mlir::LLVM::Linkage::External
                                          : mlir::LLVM::Linkage::Internal,
          name,
          start.empty() ? mlir::Attribute()
                        : mlir::Attribute(rw.getStringAttr(start)),
          kApart);
      if (start.empty()) {
        rw.createBlock(&global.getInitializerRegion());
        Value zero = make<mlir::LLVM::ZeroOp>(rw, loc, room);
        make<mlir::LLVM::ReturnOp>(rw, loc, zero);
      }
    }
    auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    Value p = make<mlir::LLVM::AddressOfOp>(rw, loc, ptr, name);
    Value n = make<mlir::LLVM::ConstantOp>(
        rw, loc, rw.getI64Type(),
        rw.getI64IntegerAttr(static_cast<int64_t>(op.getCount())));
    rw.replaceOp(op, sliceFromPtr(rw, loc, type, p, n));
    return mlir::success();
  }
};

// A box over a concept (ADR 0046, the cache-line amendment) is one cache
// line of 64-bit words: the first holds its descriptor's address, and the
// object follows in its C layout, each field at its natural alignment.

// The bytes a field of machine type `t` takes in an object, which is also
// its alignment; 0 for a type an object cannot hold inline.
int64_t boxFieldBytes(Type t) {
  if (!t.isIntOrFloat())
    return 0;
  unsigned bits = t.getIntOrFloatBitWidth();
  int64_t bytes = llvm::PowerOf2Ceil(std::max(1u, (bits + 7) / 8));
  return bytes <= 8 ? bytes : 0;
}

// `p + bytes`, as an LLVM pointer.
Value bytesAfter(OpBuilder &b, Location loc, Value p, int64_t bytes) {
  auto ptr = mlir::LLVM::LLVMPointerType::get(b.getContext());
  return make<mlir::LLVM::GEPOp>(
      b, loc, ptr, b.getI8Type(), p,
      llvm::ArrayRef<mlir::LLVM::GEPArg>{static_cast<int32_t>(bytes)});
}

// Where each field of an object of machine types `leaves` goes in a box's
// inline storage, in its C layout; and the object's size and alignment.
// False when a field cannot be held inline.
// A buffer among the leaves `lent` names, those in a field that holds a
// container by loan (ADR 0105, views as boxes), is held as its address,
// and a slice's length after it, as a closure holds one.
struct BoxLayout {
  llvm::SmallVector<int64_t> offsets;
  int64_t size = 0, align = 1;
};
bool boxLayout(mlir::TypeRange leaves, BoxLayout &out,
               llvm::ArrayRef<int64_t> lent = {}) {
  int64_t end = 0;
  for (auto [i, t] : llvm::enumerate(leaves)) {
    int64_t bytes = boxFieldBytes(t);
    if (auto m = mlir::dyn_cast<mlir::MemRefType>(t);
        m && llvm::is_contained(lent, static_cast<int64_t>(i))) {
      end = llvm::alignTo(end, 8);
      out.offsets.push_back(end);
      end += m.isDynamicDim(0) ? 16 : 8;
      out.align = std::max<int64_t>(out.align, 8);
      continue;
    }
    if (bytes == 0)
      return false;
    end = llvm::alignTo(end, bytes);
    out.offsets.push_back(end);
    end += bytes;
    out.align = std::max(out.align, bytes);
  }
  out.size = llvm::alignTo(end, out.align);
  return true;
}

// Stores the leaf `v` of a boxed object at `at`: a buffer, which only a
// lent field holds, as its first element's address and a slice's length.
void storeBoxLeaf(OpBuilder &b, Location loc, Value v, Value at) {
  auto m = mlir::dyn_cast<mlir::MemRefType>(v.getType());
  if (!m) {
    make<mlir::LLVM::StoreOp>(b, loc, v, at);
    return;
  }
  auto i64 = b.getI64Type();
  make<mlir::LLVM::StoreOp>(
      b, loc,
      make<mlir::arith::IndexCastOp>(b, loc, i64, firstAddress(b, loc, v)), at);
  if (m.isDynamicDim(0))
    make<mlir::LLVM::StoreOp>(
        b, loc,
        make<mlir::arith::IndexCastOp>(b, loc, i64,
                                       make<mlir::memref::DimOp>(b, loc, v, 0)),
        bytesAfter(b, loc, at, 8));
}

// The leaf of type `t` storeBoxLeaf stored at `at`.
Value loadBoxLeaf(OpBuilder &b, Location loc, Type t, Value at) {
  auto m = mlir::dyn_cast<mlir::MemRefType>(t);
  if (!m)
    return make<mlir::LLVM::LoadOp>(b, loc, t, at);
  auto i64 = b.getI64Type();
  auto ptr = mlir::LLVM::LLVMPointerType::get(b.getContext());
  Value p = make<mlir::LLVM::LoadOp>(b, loc, ptr, at);
  Value n = m.isDynamicDim(0)
                ? Value(make<mlir::LLVM::LoadOp>(b, loc, i64,
                                                 bytesAfter(b, loc, at, 8)))
                : Value(make<mlir::LLVM::ConstantOp>(
                      b, loc, i64, b.getI64IntegerAttr(m.getDimSize(0))));
  return sliceFromPtr(b, loc, m, p, n);
}

// A requirement's arguments as a box's entry takes them, one ABI for every
// module that boxes a type under the concept: a buffer is its first
// element's address, and a slice its length after it. False when an
// argument has no place in an entry yet.
bool boxEntryArgs(OpBuilder &b, Location loc, mlir::ValueRange args,
                  llvm::SmallVector<Value> &out) {
  for (Value a : args) {
    auto m = mlir::dyn_cast<mlir::MemRefType>(a.getType());
    if (!m) {
      if (!boxFieldBytes(a.getType()))
        return false;
      out.push_back(a);
      continue;
    }
    Value at = make<mlir::arith::IndexCastOp>(b, loc, b.getI64Type(),
                                              firstAddress(b, loc, a));
    out.push_back(make<mlir::LLVM::IntToPtrOp>(
        b, loc, mlir::LLVM::LLVMPointerType::get(b.getContext()), at));
    if (m.isDynamicDim(0))
      out.push_back(make<mlir::arith::IndexCastOp>(
          b, loc, b.getI64Type(), make<mlir::memref::DimOp>(b, loc, a, 0)));
  }
  return true;
}

// The descriptor `sym`, declared if this module has not yet: `holds` may
// be lowered before the pack that says what the descriptor holds, and
// fills in its type.
mlir::LLVM::GlobalOp boxDescriptor(OpBuilder &b, mlir::ModuleOp module,
                                   Location loc, llvm::StringRef sym) {
  if (auto g = module.lookupSymbol<mlir::LLVM::GlobalOp>(sym))
    return g;
  mlir::OpBuilder::InsertionGuard guard(b);
  b.setInsertionPointToStart(module.getBody());
  return make<mlir::LLVM::GlobalOp>(b, loc, b.getI64Type(),
                                    /*isConstant=*/true,
                                    mlir::LLVM::Linkage::External, sym,
                                    mlir::Attribute());
}

// A box's words (ADR 0046, the cache-line amendment): the descriptor's
// address, then the lease, the allocator's address and its table's (0 for
// a box made without one), then the inline storage, from this word.
constexpr int64_t kBoxObjectWord = 3;
constexpr int64_t kBoxObject = kBoxObjectWord * 8;

// The drop entry of a descriptor whose type has no drop, and of the empty
// box's control block: it does nothing. addBoxEntries defines it.
constexpr llvm::StringLiteral kBoxNoDrop = "pia$box$nodrop";

// The concept's empty control block `sym`, defined here once per module
// and link-once across a program: size 0, alignment 1, no drop and null
// entries, since nothing calls through an empty box. A `holds` lowered
// first may have declared it as a placeholder, which this replaces.
void emptyBlock(mlir::ConversionPatternRewriter &rw, mlir::ModuleOp module,
                Location loc, llvm::StringRef sym, uint64_t entries) {
  if (auto g = module.lookupSymbol<mlir::LLVM::GlobalOp>(sym)) {
    if (!g.getInitializerRegion().empty())
      return;
    rw.eraseOp(g);
  }
  mlir::MLIRContext *ctx = rw.getContext();
  auto ptr = mlir::LLVM::LLVMPointerType::get(ctx);
  auto i64 = rw.getI64Type();
  llvm::SmallVector<Type> fields{i64, i64, ptr};
  for (uint64_t i = 0; i < entries; ++i)
    fields.push_back(ptr);
  auto type = mlir::LLVM::LLVMStructType::getLiteral(ctx, fields);
  mlir::OpBuilder::InsertionGuard guard(rw);
  rw.setInsertionPointToStart(module.getBody());
  auto g = make<mlir::LLVM::GlobalOp>(rw, loc, type, /*isConstant=*/true,
                                      mlir::LLVM::Linkage::LinkonceODR, sym,
                                      mlir::Attribute());
  mlir::Block *init = rw.createBlock(&g.getInitializerRegion());
  rw.setInsertionPointToStart(init);
  Value v = make<mlir::LLVM::ZeroOp>(rw, loc, type);
  Value one =
      make<mlir::LLVM::ConstantOp>(rw, loc, i64, rw.getI64IntegerAttr(1));
  v = make<mlir::LLVM::InsertValueOp>(rw, loc, v, one,
                                      llvm::ArrayRef<int64_t>{1});
  // Dropping an empty box does nothing, through the same entry as a full
  // one's.
  Value none = make<mlir::LLVM::AddressOfOp>(rw, loc, ptr, kBoxNoDrop);
  v = make<mlir::LLVM::InsertValueOp>(rw, loc, v, none,
                                      llvm::ArrayRef<int64_t>{2});
  make<mlir::LLVM::ReturnOp>(rw, loc, v);
}

// A stack slot for a box's words, so that its object has an address.
Value boxSlot(OpBuilder &b, Location loc, int64_t words) {
  auto ptr = mlir::LLVM::LLVMPointerType::get(b.getContext());
  Value one = make<mlir::LLVM::ConstantOp>(b, loc, b.getI64Type(),
                                           b.getI64IntegerAttr(1));
  auto line = mlir::LLVM::LLVMArrayType::get(b.getI64Type(), words);
  return make<mlir::LLVM::AllocaOp>(b, loc, ptr, line, one,
                                    static_cast<unsigned>(words * 8));
}

// A closure a borrowed reference points to (ADR 0071, section 4), as
// 8-byte words: one per field, and for a buffer its first element's
// address and, for a slice, its length after it. `pia.closure_unpack`
// reads the words back in the same order. An empty result means a field
// of a kind not built yet, reported on `op`.
std::optional<llvm::SmallVector<Value>>
closureWords(mlir::ConversionPatternRewriter &rw, mlir::Operation *op,
             mlir::ValueRange closure) {
  Location loc = op->getLoc();
  auto i64 = rw.getI64Type();
  llvm::SmallVector<Value> words;
  for (Value v : closure) {
    if (auto m = mlir::dyn_cast<mlir::MemRefType>(v.getType())) {
      words.push_back(make<mlir::arith::IndexCastOp>(rw, loc, i64,
                                                     firstAddress(rw, loc, v)));
      if (m.isDynamicDim(0))
        words.push_back(make<mlir::arith::IndexCastOp>(
            rw, loc, i64, make<mlir::memref::DimOp>(rw, loc, v, 0)));
      continue;
    }
    if (!mlir::isa<mlir::IntegerType, mlir::FloatType, mlir::IndexType>(
            v.getType())) {
      op->emitError() << "a borrowed reference to a lambda that captures a "
                      << v.getType() << " is not built yet";
      return std::nullopt;
    }
    words.push_back(v);
  }
  return words;
}

void storeWords(mlir::ConversionPatternRewriter &rw, Location loc, Value base,
                llvm::ArrayRef<Value> words) {
  for (auto [k, w] : llvm::enumerate(words))
    make<mlir::LLVM::StoreOp>(rw, loc, w,
                              bytesAfter(rw, loc, base, 8 * int64_t(k)));
}

// The closure in a slot of its maker's frame.
struct ClosureEnvLowering : mlir::OpConversionPattern<ClosureEnvOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(ClosureEnvOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto fn = op->getParentOfType<mlir::func::FuncOp>();
    auto i64 = rw.getI64Type();
    if (!fn)
      return mlir::failure();
    std::optional<llvm::SmallVector<Value>> words =
        closureWords(rw, op, adaptor.getClosure());
    if (!words)
      return mlir::failure();
    Value slot;
    {
      // At the function's entry, so that a loop makes one slot.
      mlir::OpBuilder::InsertionGuard guard(rw);
      rw.setInsertionPointToStart(&fn.getBody().front());
      auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
      Value one =
          make<mlir::LLVM::ConstantOp>(rw, loc, i64, rw.getI64IntegerAttr(1));
      auto line = mlir::LLVM::LLVMArrayType::get(
          i64, std::max<int64_t>(1, words->size()));
      slot = make<mlir::LLVM::AllocaOp>(rw, loc, ptr, line, one, 8);
    }
    storeWords(rw, loc, slot, *words);
    rw.replaceOp(op, make<mlir::LLVM::PtrToIntOp>(rw, loc, i64, slot));
    return mlir::success();
  }
};

// A stored function reference as a borrowed reference's second word,
// and back (ADR 0071, section 4): its address.
struct ReferenceEnvLowering : mlir::OpConversionPattern<ReferenceEnvOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(ReferenceEnvOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    Value v = make<mlir::UnrealizedConversionCastOp>(rw, op.getLoc(), ptr,
                                                     adaptor.getReference())
                  .getResult(0);
    rw.replaceOp(
        op, make<mlir::LLVM::PtrToIntOp>(rw, op.getLoc(), rw.getI64Type(), v));
    return mlir::success();
  }
};

// How deep a call of a function goes: a call of a routine that is never
// linked, which nameStackDepths replaces with a word of the object.
struct StackDepthLowering : mlir::OpConversionPattern<StackDepthOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(StackDepthOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    auto module = op->getParentOfType<mlir::ModuleOp>();
    if (!module.lookupSymbol(kStackDepth)) {
      mlir::OpBuilder::InsertionGuard guard(rw);
      rw.setInsertionPointToStart(module.getBody());
      make<mlir::LLVM::LLVMFuncOp>(rw, op.getLoc(), kStackDepth,
                                   mlir::LLVM::LLVMFunctionType::get(
                                       rw.getI64Type(), {ptr, rw.getI1Type()}));
    }
    Value f = make<mlir::UnrealizedConversionCastOp>(rw, op.getLoc(), ptr,
                                                     adaptor.getCode())
                  .getResult(0);
    Value beside = make<mlir::LLVM::ConstantOp>(rw, op.getLoc(), rw.getI1Type(),
                                                rw.getBoolAttr(op.getBeside()));
    rw.replaceOp(op, make<mlir::LLVM::CallOp>(
                         rw, op.getLoc(), mlir::TypeRange{rw.getI64Type()},
                         kStackDepth, mlir::ValueRange{f, beside}));
    return mlir::success();
  }
};

struct EnvReferenceLowering : mlir::OpConversionPattern<EnvReferenceOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(EnvReferenceOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Type want = getTypeConverter()->convertType(op.getType());
    if (!want || !mlir::isa<mlir::FunctionType>(want))
      return mlir::failure();
    auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    Value v =
        make<mlir::LLVM::IntToPtrOp>(rw, op.getLoc(), ptr, adaptor.getEnv());
    rw.replaceOp(
        op, make<mlir::UnrealizedConversionCastOp>(rw, op.getLoc(), want, v)
                .getResult(0));
    return mlir::success();
  }
};

// An `option` of a function reference at a C call (ADR 0071, amendment
// of 2026-11-28): one address, `NULL` for the constructor without one.
struct ToOneAddressLowering : mlir::OpConversionPattern<ToOneAddressOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(ToOneAddressOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    Type want = getTypeConverter()->convertType(op.getType());
    Value tag = adaptor.getTag();
    auto tt = mlir::dyn_cast<mlir::IntegerType>(tag.getType());
    if (!want || !tt)
      return mlir::failure();
    auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    Value ref = make<mlir::UnrealizedConversionCastOp>(rw, loc, ptr,
                                                       adaptor.getReference())
                    .getResult(0);
    Value some = make<mlir::arith::ConstantOp>(
        rw, loc, rw.getIntegerAttr(tt, op.getSome()));
    Value is = make<mlir::arith::CmpIOp>(
        rw, loc, mlir::arith::CmpIPredicate::eq, tag, some);
    Value null = make<mlir::LLVM::ZeroOp>(rw, loc, ptr);
    Value v = make<mlir::LLVM::SelectOp>(rw, loc, is, ref, null);
    rw.replaceOp(
        op,
        make<mlir::UnrealizedConversionCastOp>(rw, loc, want, v).getResult(0));
    return mlir::success();
  }
};

struct FromOneAddressLowering : mlir::OpConversionPattern<FromOneAddressOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(FromOneAddressOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto tt = mlir::dyn_cast_or_null<mlir::IntegerType>(
        getTypeConverter()->convertType(op.getType()));
    if (!tt)
      return mlir::failure();
    auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    Value ref = make<mlir::UnrealizedConversionCastOp>(rw, loc, ptr,
                                                       adaptor.getReference())
                    .getResult(0);
    Value null = make<mlir::LLVM::ZeroOp>(rw, loc, ptr);
    Value isNull = make<mlir::LLVM::ICmpOp>(
        rw, loc, mlir::LLVM::ICmpPredicate::eq, ref, null);
    Value none = make<mlir::arith::ConstantOp>(
        rw, loc, rw.getIntegerAttr(tt, op.getNone()));
    Value some = make<mlir::arith::ConstantOp>(
        rw, loc, rw.getIntegerAttr(tt, op.getSome()));
    rw.replaceOp(op, make<mlir::arith::SelectOp>(rw, loc, isNull, none, some));
    return mlir::success();
  }
};

// A closure stored back where `pia.closure_env` put it, after a lambda
// that writes what it captures.
struct ClosureStoreLowering : mlir::OpConversionPattern<ClosureStoreOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(ClosureStoreOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    Value env = adaptor.getEnv();
    if (env.getType() != rw.getI64Type())
      return mlir::failure();
    std::optional<llvm::SmallVector<Value>> words =
        closureWords(rw, op, adaptor.getClosure());
    if (!words)
      return mlir::failure();
    auto i64 = rw.getI64Type();
    auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    Value base = make<mlir::LLVM::IntToPtrOp>(rw, loc, ptr, env);
    int64_t k = 0;
    for (Value v : adaptor.getClosure()) {
      Value at = bytesAfter(rw, loc, base, 8 * k);
      auto m = mlir::dyn_cast<mlir::MemRefType>(v.getType());
      // A fixed array is the lambda's own copy, in a frame that ends with
      // the call: its elements go into the maker's array, whose address
      // the closure keeps (#1746).
      if (m && !m.isDynamicDim(0)) {
        Value addr = make<mlir::LLVM::LoadOp>(rw, loc, i64, at);
        Value n = make<mlir::arith::ConstantIndexOp>(rw, loc, m.getDimSize(0));
        make<mlir::memref::CopyOp>(rw, loc, v, sliceAt(rw, loc, m, addr, n));
        ++k;
        continue;
      }
      make<mlir::LLVM::StoreOp>(rw, loc, (*words)[k], at);
      ++k;
      if (m) {
        make<mlir::LLVM::StoreOp>(rw, loc, (*words)[k],
                                  bytesAfter(rw, loc, base, 8 * k));
        ++k;
      }
    }
    rw.eraseOp(op);
    return mlir::success();
  }
};

struct ClosureUnpackLowering : mlir::OpConversionPattern<ClosureUnpackOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(ClosureUnpackOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto i64 = rw.getI64Type();
    auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    llvm::SmallVector<Type> types;
    if (mlir::failed(
            getTypeConverter()->convertTypes(op.getResultTypes(), types)))
      return mlir::failure();
    Value env = adaptor.getEnv();
    if (env.getType() != i64)
      return mlir::failure();
    Value base = make<mlir::LLVM::IntToPtrOp>(rw, loc, ptr, env);
    int64_t k = 0;
    auto word = [&](Type t) {
      return make<mlir::LLVM::LoadOp>(rw, loc, t,
                                      bytesAfter(rw, loc, base, 8 * k++));
    };
    llvm::SmallVector<Value> out;
    for (Type t : types) {
      if (auto m = mlir::dyn_cast<mlir::MemRefType>(t)) {
        Value addr = word(i64);
        Value n = m.isDynamicDim(0)
                      ? Value(make<mlir::arith::IndexCastOp>(
                            rw, loc, rw.getIndexType(), word(i64)))
                      : Value(make<mlir::arith::ConstantIndexOp>(
                            rw, loc, m.getDimSize(0)));
        out.push_back(sliceAt(rw, loc, m, addr, n));
        continue;
      }
      out.push_back(word(t));
    }
    rw.replaceOp(op, out);
    return mlir::success();
  }
};

// Whether the `widen` that calls this pack is called: every type a module
// boxes has a pack for `widen`, but one too large for the line is boxed
// only by `make`, so a pack nothing reaches is no error.
bool packUsed(mlir::Operation *op) {
  auto pack = op->getParentOfType<mlir::func::FuncOp>();
  auto module = op->getParentOfType<mlir::ModuleOp>();
  if (!pack || !module)
    return true;
  auto uses = mlir::SymbolTable::getSymbolUses(pack, module);
  if (!uses)
    return true;
  for (const mlir::SymbolTable::SymbolUse &u : *uses) {
    auto widen = u.getUser()->getParentOfType<mlir::func::FuncOp>();
    if (!widen || !widen.getSymName().starts_with("widen"))
      return true;
    auto callers = mlir::SymbolTable::getSymbolUses(widen, module);
    if (!callers || !callers->empty())
      return true;
  }
  return false;
}

// `pia.box_pack`: the descriptor's address and the object's fields stored
// in a cache line, read back as its words. The descriptor is declared
// here, with what addBoxEntries and defineBoxDescriptors need to define it.
struct BoxPackLowering : mlir::OpConversionPattern<BoxPackOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(BoxPackOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    mlir::MLIRContext *ctx = rw.getContext();
    auto ptr = mlir::LLVM::LLVMPointerType::get(ctx);
    auto i64 = rw.getI64Type();
    int64_t words = op.getNumResults();
    // Made through a lease, the first operand is the block `box_give`
    // returned.
    mlir::ValueRange object = adaptor.getObject();
    Value block;
    if (op.getLease()) {
      if (object.empty())
        return mlir::failure();
      block = object.front();
      object = object.drop_front();
      // In a shared allocator, the block is a buffer of words: its first
      // element's address.
      if (auto m = mlir::dyn_cast<mlir::MemRefType>(block.getType())) {
        auto meta =
            make<mlir::memref::ExtractStridedMetadataOp>(rw, loc, block);
        Value base =
            make<mlir::memref::ExtractAlignedPointerAsIndexOp>(rw, loc, block);
        Value addr = make<mlir::arith::IndexCastOp>(rw, loc, i64, base);
        Value off =
            make<mlir::arith::IndexCastOp>(rw, loc, i64, meta.getOffset());
        Value width = make<mlir::LLVM::ConstantOp>(
            rw, loc, i64, rw.getI64IntegerAttr(m.getElementTypeBitWidth() / 8));
        Value bytes = make<mlir::LLVM::MulOp>(rw, loc, off, width);
        block = make<mlir::LLVM::AddOp>(rw, loc, addr, bytes);
      }
    }
    llvm::SmallVector<Type> leaves(object.getTypes());
    llvm::ArrayRef<int64_t> lent;
    if (auto l = op->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.lent_leaves"))
      lent = l.asArrayRef();
    BoxLayout layout;
    if (!boxLayout(leaves, layout, lent))
      return op.emitError()
             << "a box over a concept holds integers, floats, bools and "
                "records of them for now";
    llvm::ArrayRef<int64_t> offsets = layout.offsets;
    int64_t size = layout.size, align = layout.align;
    int64_t room = (words - kBoxObjectWord) * 8;
    bool secret = op->hasAttr("pia.holds_secret");
    bool outline = size > room || secret;
    if (outline && !block && !packUsed(op)) {
      make<mlir::LLVM::Trap>(rw, loc);
      Value zero =
          make<mlir::LLVM::ConstantOp>(rw, loc, i64, rw.getI64IntegerAttr(0));
      rw.replaceOp(op, llvm::SmallVector<Value>(words, zero));
      return mlir::success();
    }
    // A view too large for the line on every target is given a block from
    // the heap by its `widen` (ADR 0105, views as boxes), so one here fit
    // IRGen's line and not this target's, which no target makes smaller.
    if (outline && !block && op.getDescriptor().contains("$view_"))
      return op.emitError()
             << "internal compiler error: this view takes " << size
             << " bytes, more than the " << room
             << " a 'view e' box's line holds inline, and was not given a "
                "block (ADR 0105, views as boxes)";
    if (secret && !block)
      return op.emitError()
             << "this object holds a secret, which a box keeps in a block of "
                "its own and overwrites when it ends; make the box through a "
                "lease, as in 'make heap v' (ADR 0104)";
    if (outline && !block)
      return op.emitError()
             << "this object takes " << size << " bytes, more than the " << room
             << " a box's cache line holds inline; make the box through a "
                "lease, as in 'make heap v', which puts the object in a "
                "block of its own (ADR 0046)";
    auto module = op->getParentOfType<mlir::ModuleOp>();
    llvm::StringRef sym = op.getDescriptor();
    mlir::LLVM::GlobalOp g = boxDescriptor(rw, module, loc, sym);
    if (!g->hasAttr("pia.box_thunks")) {
      llvm::SmallVector<Type> entries{i64, i64, ptr};
      for (size_t i = 0; i < op.getThunks().size(); ++i)
        entries.push_back(ptr);
      g.setGlobalType(mlir::LLVM::LLVMStructType::getLiteral(ctx, entries));
      g->setAttr("pia.box_thunks", op.getThunks());
      if (auto drop = op.getDropAttr())
        g->setAttr("pia.box_drop", drop);
      g->setAttr("pia.box_leaves", rw.getTypeArrayAttr(leaves));
      g->setAttr("pia.box_offsets", rw.getDenseI64ArrayAttr(offsets));
      g->setAttr("pia.box_size", rw.getI64IntegerAttr(size));
      g->setAttr("pia.box_align", rw.getI64IntegerAttr(align));
      if (outline)
        g->setAttr("pia.box_outline", rw.getUnitAttr());
      if (secret)
        g->setAttr("pia.box_secret", rw.getUnitAttr());
    }
    Value slot = boxSlot(rw, loc, words);
    Value zero =
        make<mlir::LLVM::ConstantOp>(rw, loc, i64, rw.getI64IntegerAttr(0));
    for (int64_t w = 1; w < words; ++w)
      make<mlir::LLVM::StoreOp>(rw, loc, zero,
                                bytesAfter(rw, loc, slot, w * 8));
    Value desc = make<mlir::LLVM::AddressOfOp>(rw, loc, ptr, sym);
    make<mlir::LLVM::StoreOp>(rw, loc, desc, slot);
    // An object too large for the line is in its block, whose address
    // the inline storage holds, and the lease's words say how to give the
    // block back: the allocator's address (the heap has none) and its
    // table's.
    Value base = bytesAfter(rw, loc, slot, kBoxObject);
    if (outline) {
      make<mlir::LLVM::StoreOp>(rw, loc, block, base);
      Value table = make<mlir::LLVM::AddressOfOp>(rw, loc, ptr, *op.getLease());
      make<mlir::LLVM::StoreOp>(rw, loc, table, bytesAfter(rw, loc, slot, 16));
      base = make<mlir::LLVM::IntToPtrOp>(rw, loc, ptr, block);
    }
    for (auto [v, off] : llvm::zip_equal(object, offsets))
      storeBoxLeaf(rw, loc, v, bytesAfter(rw, loc, base, off));
    llvm::SmallVector<Value> out;
    for (int64_t w = 0; w < words; ++w)
      out.push_back(make<mlir::LLVM::LoadOp>(rw, loc, i64,
                                             bytesAfter(rw, loc, slot, w * 8)));
    rw.replaceOp(op, out);
    return mlir::success();
  }
};

// The heap's lease (ADR 0046, the 2026-11-30 amendment): its table,
// `pia$l$heap`, holds `give (allocator, size, align)`, which is `malloc`,
// and `take (allocator, block)`, which is `free`. The heap has no state,
// so its allocator's address is 0. Link-once, so one across a program.
constexpr llvm::StringLiteral kHeapLease = "pia$l$heap";

// A box made in a shared allocator (Pia.Mem.Shared, ADR 0120 step 9)
// whose block a `box_in` record beside it holds and gives back: the box
// only lays its object out in the block, so its lease's `take` does
// nothing, and `pia$l$words` is how many 8-byte words that block needs.
constexpr llvm::StringLiteral kHeldLease = "pia$l$held";
constexpr llvm::StringLiteral kWordsLease = "pia$l$words";

// `pia.box_give`: 1 when the object fits a box's line, so `make` needs no
// block, else a block from the lease's `give`, called by name since the
// lease's type is known, or 0 when it has no room.
struct BoxGiveLowering : mlir::OpConversionPattern<BoxGiveOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(BoxGiveOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    auto i64 = rw.getI64Type();
    if (op.getLease() != kHeapLease && op.getLease() != kWordsLease)
      return op.emitError() << "a box is made through the heap for now";
    llvm::SmallVector<Type> leaves(adaptor.getObject().getTypes());
    llvm::ArrayRef<int64_t> lent;
    if (auto l = op->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.lent_leaves"))
      lent = l.asArrayRef();
    BoxLayout layout;
    if (!boxLayout(leaves, layout, lent))
      return op.emitError()
             << "a box over a concept holds integers, floats, bools and "
                "records of them for now";
    // The words of a block that holds the object, at least one: a block
    // of 8-byte words is aligned for 8 bytes.
    if (op.getLease() == kWordsLease) {
      if (layout.align > 8)
        return op.emitError() << "an object aligned to " << layout.align
                              << " bytes cannot be boxed in a shared "
                                 "allocator's 8-byte words yet";
      int64_t n = std::max<int64_t>(1, (layout.size + 7) / 8);
      rw.replaceOpWithNewOp<mlir::LLVM::ConstantOp>(op, i64,
                                                    rw.getI64IntegerAttr(n));
      return mlir::success();
    }
    auto words = op->getAttrOfType<mlir::IntegerAttr>("pia.words");
    if (!words)
      return op.emitError() << "a box's give does not know the box's size";
    if (layout.size <= (words.getInt() - kBoxObjectWord) * 8 &&
        !op->hasAttr("pia.holds_secret")) {
      rw.replaceOpWithNewOp<mlir::LLVM::ConstantOp>(op, i64,
                                                    rw.getI64IntegerAttr(1));
      return mlir::success();
    }
    Value none = make<mlir::LLVM::ZeroOp>(rw, loc, ptr);
    Value size = make<mlir::LLVM::ConstantOp>(
        rw, loc, i64, rw.getI64IntegerAttr(layout.size));
    Value align = make<mlir::LLVM::ConstantOp>(
        rw, loc, i64, rw.getI64IntegerAttr(layout.align));
    auto fnType = mlir::LLVM::LLVMFunctionType::get(ptr, {ptr, i64, i64});
    auto call =
        make<mlir::LLVM::CallOp>(rw, loc, fnType,
                                 mlir::FlatSymbolRefAttr::get(rw.getStringAttr(
                                     (kHeapLease + "$give").str())),
                                 mlir::ValueRange{none, size, align});
    rw.replaceOpWithNewOp<mlir::LLVM::PtrToIntOp>(op, i64, call.getResult());
    return mlir::success();
  }
};

// Writes zeros over `size` bytes at `at`, in stores that the optimiser may
// not take for dead ones: a secret was there (ADR 0104, step 3).
void eraseBytes(OpBuilder &b, Location loc, Value at, Value size) {
  Value zero = make<mlir::LLVM::ConstantOp>(b, loc, b.getI8Type(),
                                            b.getI8IntegerAttr(0));
  make<mlir::LLVM::MemsetOp>(b, loc, at, zero, size, /*isVolatile=*/true);
}

void eraseBytes(OpBuilder &b, Location loc, Value at, int64_t size) {
  eraseBytes(b, loc, at,
             make<mlir::LLVM::ConstantOp>(b, loc, b.getI64Type(),
                                          b.getI64IntegerAttr(size)));
}

// Gives an out-of-line object's block back through the lease the box's
// words 1 and 2 hold, at `slot`: `take (allocator, block)` from its table.
void giveBack(OpBuilder &b, Location loc, Value slot, Value block) {
  auto ptr = mlir::LLVM::LLVMPointerType::get(b.getContext());
  Value allocator =
      make<mlir::LLVM::LoadOp>(b, loc, ptr, bytesAfter(b, loc, slot, 8));
  Value table =
      make<mlir::LLVM::LoadOp>(b, loc, ptr, bytesAfter(b, loc, slot, 16));
  Value take =
      make<mlir::LLVM::LoadOp>(b, loc, ptr, bytesAfter(b, loc, table, 8));
  auto fnType = mlir::LLVM::LLVMFunctionType::get(
      mlir::LLVM::LLVMVoidType::get(b.getContext()), {ptr, ptr});
  make<mlir::LLVM::CallOp>(b, loc, fnType,
                           mlir::ValueRange{take, allocator, block});
}

// `pia.box_call`: the requirement's entry, loaded from the descriptor the
// box's first word points to, called with the object's address and the
// other arguments. Where LLVM sees which descriptor the box holds, the
// loads fold and the call is direct.
struct BoxCallLowering : mlir::OpConversionPattern<BoxCallOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(BoxCallOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    int64_t words = op.getWords();
    mlir::ValueRange args = adaptor.getArgs();
    if (static_cast<int64_t>(args.size()) < words)
      return mlir::failure();
    llvm::SmallVector<Type> results;
    if (mlir::failed(
            getTypeConverter()->convertTypes(op.getResultTypes(), results)))
      return mlir::failure();
    // A receiver taken `inout`, a view's `step` (ADR 0105, views as
    // boxes): the entry walks the object in place in the line, and the
    // box's words after the call are the last results.
    bool inout = op->hasAttr("pia.inout");
    if (inout) {
      if (static_cast<int64_t>(results.size()) < words)
        return mlir::failure();
      results.resize(results.size() - words);
    }
    // A tuple or record result comes back as its fields, each an integer,
    // float or bool, as the entry's function returns them.
    if (llvm::any_of(results, [](Type t) { return !boxFieldBytes(t); }))
      return op.emitError() << "a call through a box returns integers, "
                               "floats and bools for now";
    Value slot = boxSlot(rw, loc, words);
    for (int64_t w = 0; w < words; ++w)
      make<mlir::LLVM::StoreOp>(rw, loc, args[w],
                                bytesAfter(rw, loc, slot, w * 8));
    // The results: the call's own, then the line's words read back.
    auto finish = [&](mlir::ValueRange own) {
      llvm::SmallVector<Value> out(own.begin(), own.end());
      if (inout)
        for (int64_t w = 0; w < words; ++w)
          out.push_back(make<mlir::LLVM::LoadOp>(
              rw, loc, rw.getI64Type(), bytesAfter(rw, loc, slot, w * 8)));
      if (out.empty())
        rw.eraseOp(op);
      else
        rw.replaceOp(op, out);
    };
    llvm::SmallVector<Value> passed{bytesAfter(rw, loc, slot, kBoxObject)};
    if (!boxEntryArgs(rw, loc, args.drop_front(words), passed))
      return op.emitError() << "a call through a box passes integers, floats, "
                               "bools and buffers of them for now";
    // A call whose type the verifier proved (`holds_t`, ADR 0046's
    // 2026-11-30 amendment) is to that type's entry by name: the box's
    // descriptor is not read.
    if (auto direct = op->getAttrOfType<mlir::StringAttr>("pia.direct")) {
      auto call =
          make<mlir::func::CallOp>(rw, loc, direct.getValue(), results, passed);
      finish(call.getResults());
      return mlir::success();
    }
    Value desc = make<mlir::LLVM::LoadOp>(rw, loc, ptr, slot);
    // The size, the alignment and the drop come first.
    Value fn = make<mlir::LLVM::LoadOp>(
        rw, loc, ptr,
        bytesAfter(rw, loc, desc,
                   8 * (3 + static_cast<int64_t>(op.getEntry()))));
    llvm::SmallVector<Type> params;
    llvm::SmallVector<Value> operands{fn};
    for (Value a : passed) {
      params.push_back(a.getType());
      operands.push_back(a);
    }
    // Several results are returned as one struct of them, as the entry's
    // function is lowered.
    Type result =
        results.empty() ? Type(mlir::LLVM::LLVMVoidType::get(rw.getContext()))
        : results.size() == 1 ? results.front()
                              : Type(mlir::LLVM::LLVMStructType::getLiteral(
                                    rw.getContext(), results));
    auto fnType = mlir::LLVM::LLVMFunctionType::get(result, params);
    auto call = make<mlir::LLVM::CallOp>(rw, loc, fnType, operands);
    if (results.empty()) {
      finish({});
    } else if (results.size() == 1) {
      finish(call.getResult());
    } else {
      llvm::SmallVector<Value> fields;
      for (int64_t i = 0; i < static_cast<int64_t>(results.size()); ++i)
        fields.push_back(make<mlir::LLVM::ExtractValueOp>(
            rw, loc, call.getResult(), llvm::ArrayRef<int64_t>{i}));
      finish(fields);
    }
    return mlir::success();
  }
};

// `pia.box_drop`: the descriptor's drop entry, the third word, called
// with the object's address. It drops the object; for a type with no drop,
// and for the empty box, it does nothing.
struct BoxDropLowering : mlir::OpConversionPattern<BoxDropOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(BoxDropOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    mlir::ValueRange box = adaptor.getBox();
    int64_t words = static_cast<int64_t>(box.size());
    if (words < 2 || box.front().getType() != rw.getI64Type())
      return mlir::failure();
    Value slot = boxSlot(rw, loc, words);
    for (int64_t w = 0; w < words; ++w)
      make<mlir::LLVM::StoreOp>(rw, loc, box[w],
                                bytesAfter(rw, loc, slot, w * 8));
    Value desc = make<mlir::LLVM::LoadOp>(rw, loc, ptr, slot);
    Value fn =
        make<mlir::LLVM::LoadOp>(rw, loc, ptr, bytesAfter(rw, loc, desc, 16));
    auto fnType = mlir::LLVM::LLVMFunctionType::get(
        mlir::LLVM::LLVMVoidType::get(rw.getContext()), {ptr});
    make<mlir::LLVM::CallOp>(
        rw, loc, fnType,
        mlir::ValueRange{fn, bytesAfter(rw, loc, slot, kBoxObject)});
    rw.eraseOp(op);
    return mlir::success();
  }
};

// `pia.box_holds`: whether the box's first word is the descriptor's
// address. Descriptors are link-once, so the address is the same in every
// module that boxes the type.
struct BoxHoldsLowering : mlir::OpConversionPattern<BoxHoldsOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(BoxHoldsOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    mlir::ValueRange box = adaptor.getBox();
    if (box.empty() || box.front().getType() != rw.getI64Type())
      return mlir::failure();
    auto module = op->getParentOfType<mlir::ModuleOp>();
    if (auto entries = op.getEntries())
      emptyBlock(rw, module, loc, op.getDescriptor(), *entries);
    else
      boxDescriptor(rw, module, loc, op.getDescriptor());
    Value desc =
        make<mlir::LLVM::AddressOfOp>(rw, loc, ptr, op.getDescriptor());
    Value addr = make<mlir::LLVM::PtrToIntOp>(rw, loc, rw.getI64Type(), desc);
    rw.replaceOpWithNewOp<mlir::LLVM::ICmpOp>(op, mlir::LLVM::ICmpPredicate::eq,
                                              box.front(), addr);
    return mlir::success();
  }
};

// `pia.box_unpack`: the object's fields, loaded from the offsets its C
// layout gives them after the descriptor's word, where `box_pack` stored
// them. A copy: the box keeps its words.
struct BoxUnpackLowering : mlir::OpConversionPattern<BoxUnpackOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(BoxUnpackOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    mlir::ValueRange box = adaptor.getBox();
    llvm::SmallVector<Type> leaves;
    if (mlir::failed(
            getTypeConverter()->convertTypes(op.getResultTypes(), leaves)))
      return mlir::failure();
    BoxLayout layout;
    if (!boxLayout(leaves, layout))
      return op.emitError()
             << "a box over a concept holds integers, floats, bools and "
                "records of them for now";
    int64_t words = static_cast<int64_t>(box.size());
    bool secret = op->hasAttr("pia.holds_secret");
    bool outline = layout.size > (words - kBoxObjectWord) * 8 || secret;
    auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    Value slot = boxSlot(rw, loc, words);
    for (int64_t w = 0; w < words; ++w)
      make<mlir::LLVM::StoreOp>(rw, loc, box[w],
                                bytesAfter(rw, loc, slot, w * 8));
    // An object out of line is copied from its block, which then goes
    // back to the lease: the box is emptied next.
    Value base = bytesAfter(rw, loc, slot, kBoxObject);
    if (outline)
      base = make<mlir::LLVM::LoadOp>(rw, loc, ptr, base);
    llvm::SmallVector<Value> out;
    for (auto [t, off] : llvm::zip_equal(leaves, layout.offsets))
      out.push_back(
          make<mlir::LLVM::LoadOp>(rw, loc, t, bytesAfter(rw, loc, base, off)));
    if (secret)
      eraseBytes(rw, loc, base, layout.size);
    if (outline)
      giveBack(rw, loc, slot, base);
    rw.replaceOp(op, out);
    return mlir::success();
  }
};

// `pia.box_empty`: a box whose first word is the address of the
// concept's static control block (emptyBlock).
struct BoxEmptyLowering : mlir::OpConversionPattern<BoxEmptyOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(BoxEmptyOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    auto i64 = rw.getI64Type();
    int64_t words = op.getNumResults();
    auto module = op->getParentOfType<mlir::ModuleOp>();
    llvm::StringRef sym = op.getDescriptor();
    emptyBlock(rw, module, loc, sym, op.getEntries());
    llvm::SmallVector<Value> out;
    Value desc = make<mlir::LLVM::AddressOfOp>(rw, loc, ptr, sym);
    out.push_back(make<mlir::LLVM::PtrToIntOp>(rw, loc, i64, desc));
    Value zero =
        make<mlir::LLVM::ConstantOp>(rw, loc, i64, rw.getI64IntegerAttr(0));
    for (int64_t w = 1; w < words; ++w)
      out.push_back(zero);
    rw.replaceOp(op, out);
    return mlir::success();
  }
};

// A fixed array as an element of a buffer, `row`, with every integer in it
// `fill`.
Value filledRow(OpBuilder &b, Location loc, mlir::LLVM::LLVMStructType row,
                int64_t fill) {
  if (fill == 0)
    return make<mlir::LLVM::ZeroOp>(b, loc, row);
  auto array = mlir::cast<mlir::LLVM::LLVMArrayType>(row.getBody().front());
  const int64_t n = array.getNumElements();
  Value all;
  if (auto in =
          mlir::dyn_cast<mlir::LLVM::LLVMStructType>(array.getElementType())) {
    Value one = filledRow(b, loc, in, fill);
    all = make<mlir::LLVM::UndefOp>(b, loc, array);
    for (int64_t i = 0; i < n; ++i)
      all = make<mlir::LLVM::InsertValueOp>(b, loc, all, one,
                                            llvm::ArrayRef<int64_t>{i});
  } else {
    auto it = mlir::cast<mlir::IntegerType>(array.getElementType());
    all = make<mlir::LLVM::ConstantOp>(
        b, loc, array,
        mlir::DenseElementsAttr::get(mlir::RankedTensorType::get({n}, it),
                                     b.getIntegerAttr(it, fill)));
  }
  return make<mlir::LLVM::InsertValueOp>(b, loc,
                                         make<mlir::LLVM::UndefOp>(b, loc, row),
                                         all, llvm::ArrayRef<int64_t>{0});
}

struct ViewLowering : mlir::OpConversionPattern<ViewOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(ViewOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    auto type = mlir::dyn_cast_or_null<mlir::MemRefType>(
        getTypeConverter()->convertType(op.getType()));
    Value addr = adaptor.getAddress();
    if (!type || addr.getType() != rw.getI64Type())
      return mlir::failure();
    Value len = adaptor.getLength();
    // A foreign function's `@length(n)` result: a null or all-ones pointer
    // is its failure, and the slice is empty.
    if (op->hasAttr("pia.may_fail")) {
      Location loc = op.getLoc();
      Value zero =
          make<mlir::arith::ConstantOp>(rw, loc, rw.getI64IntegerAttr(0));
      Value ones =
          make<mlir::arith::ConstantOp>(rw, loc, rw.getI64IntegerAttr(-1));
      Value isNull = make<mlir::arith::CmpIOp>(
          rw, loc, mlir::arith::CmpIPredicate::eq, addr, zero);
      Value isOnes = make<mlir::arith::CmpIOp>(
          rw, loc, mlir::arith::CmpIPredicate::eq, addr, ones);
      Value failed = make<mlir::arith::OrIOp>(rw, loc, isNull, isOnes);
      Value none = make<mlir::arith::ConstantIndexOp>(rw, loc, 0);
      len = make<mlir::arith::SelectOp>(rw, loc, failed, none, len);
    }
    // A cast from records whose fields do not lie side by side (#2397).
    if (op->hasAttr("pia.together")) {
      Location loc = op.getLoc();
      Value zero =
          make<mlir::arith::ConstantOp>(rw, loc, rw.getI64IntegerAttr(0));
      Value apart = make<mlir::arith::CmpIOp>(
          rw, loc, mlir::arith::CmpIPredicate::eq, addr, zero);
      Value none = make<mlir::arith::ConstantIndexOp>(rw, loc, 0);
      len = make<mlir::arith::SelectOp>(rw, loc, apart, none, len);
    }
    // A field of a buffer of records cast from bytes (ADR 0116, step 1):
    // it starts after the n elements of each larger field, offset bytes
    // per element.
    if (auto offset = op->getAttrOfType<mlir::IntegerAttr>("pia.offset")) {
      Location loc = op.getLoc();
      Value n = make<mlir::arith::IndexCastOp>(rw, loc, rw.getI64Type(), len);
      Value per = make<mlir::arith::ConstantOp>(
          rw, loc, rw.getI64IntegerAttr(offset.getInt()));
      Value skip = make<mlir::arith::MulIOp>(rw, loc, n, per);
      addr = make<mlir::arith::AddIOp>(rw, loc, addr, skip);
    }
    // `cast b`: bytes not aligned for the elements give an empty view.
    if (auto align = op->getAttrOfType<mlir::IntegerAttr>("pia.align")) {
      Location loc = op.getLoc();
      Value mask = make<mlir::arith::ConstantOp>(
          rw, loc, rw.getI64IntegerAttr(align.getInt() - 1));
      Value zero =
          make<mlir::arith::ConstantOp>(rw, loc, rw.getI64IntegerAttr(0));
      Value low = make<mlir::arith::AndIOp>(rw, loc, addr, mask);
      Value aligned = make<mlir::arith::CmpIOp>(
          rw, loc, mlir::arith::CmpIPredicate::eq, low, zero);
      Value none = make<mlir::arith::ConstantIndexOp>(rw, loc, 0);
      len = make<mlir::arith::SelectOp>(rw, loc, aligned, len, none);
    }
    Value view = sliceAt(rw, op.getLoc(), type, addr, len);
    // The bytes of secrets, given back to an allocator: a store that the
    // optimiser may not take for a dead one.
    if (op->hasAttr("pia.erases")) {
      Location loc = op.getLoc();
      if (!type.getElementType().isIntOrFloat())
        return op.emitOpError("a cast from secrets to what is not bytes");
      Value size = make<mlir::LLVM::ConstantOp>(
          rw, loc, rw.getI64Type(),
          rw.getI64IntegerAttr((type.getElementTypeBitWidth() + 7) / 8));
      Value n = make<mlir::LLVM::MulOp>(
          rw, loc,
          make<mlir::arith::IndexCastOp>(rw, loc, rw.getI64Type(), len), size);
      Value at = make<mlir::LLVM::IntToPtrOp>(
          rw, loc, mlir::LLVM::LLVMPointerType::get(rw.getContext()), addr);
      eraseBytes(rw, loc, at, n);
    }
    // `cast b` to bools or ranged integers: the bytes may hold any bit
    // pattern, so each element is set to the type's default first.
    if (auto fill = op->getAttrOfType<mlir::IntegerAttr>("pia.fill")) {
      Location loc = op.getLoc();
      // A buffer of slices' addresses and lengths are indices.
      Type et = type.getElementType();
      Value value;
      auto row = mlir::dyn_cast<mlir::LLVM::LLVMStructType>(et);
      if (row && !op->hasAttr("pia.fill_fields") && row.getBody().size() == 1 &&
          mlir::isa<mlir::LLVM::LLVMArrayType>(row.getBody().front())) {
        // A buffer of fixed arrays, a field of records cast from bytes
        // (#1325): each row starts zeroed, or with its elements' default.
        value = filledRow(rw, loc, row, fill.getInt());
      } else if (auto st = mlir::dyn_cast<mlir::LLVM::LLVMStructType>(et)) {
        // A recursive variant's buffer (ADR 0047): IRGen sized each
        // element for this struct, so a struct of any other size would
        // hand out blocks too small for it.
        auto want = op->getAttrOfType<mlir::IntegerAttr>("pia.elem_bytes");
        auto fields =
            op->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.fill_fields");
        if (!want || !fields ||
            fields.size() != static_cast<int64_t>(st.getBody().size()))
          return op.emitOpError("a cast to a recursive variant without its "
                                "layout from IRGen");
        if (layoutOf(st).first != want.getInt())
          return op.emitOpError(cat("a cast lays out ", want.getInt(),
                                    " bytes per element, but codegen lays the "
                                    "element out in ",
                                    layoutOf(st).first));
        // The first constructor, its integers at their defaults, its
        // slices empty: every field zero but those.
        value = make<mlir::LLVM::ZeroOp>(rw, loc, st);
        for (auto [i, f] : llvm::enumerate(st.getBody())) {
          int64_t v = fields[i];
          if (v == 0)
            continue;
          auto it = mlir::dyn_cast<mlir::IntegerType>(f);
          if (!it)
            return op.emitOpError("a nonzero fill for a field that is not "
                                  "an integer");
          Value c = make<mlir::LLVM::ConstantOp>(rw, loc, it,
                                                 rw.getIntegerAttr(it, v));
          value = make<mlir::LLVM::InsertValueOp>(
              rw, loc, value, c,
              llvm::ArrayRef<int64_t>{static_cast<int64_t>(i)});
        }
      } else if (mlir::isa<mlir::FloatType>(et) && fill.getInt() == 0) {
        value = make<mlir::arith::ConstantOp>(rw, loc, rw.getZeroAttr(et));
      } else if (!mlir::isa<mlir::IntegerType, mlir::IndexType>(et)) {
        return mlir::failure();
      } else {
        value = make<mlir::arith::ConstantOp>(
            rw, loc, rw.getIntegerAttr(et, fill.getInt()));
      }
      Value zero = make<mlir::arith::ConstantIndexOp>(rw, loc, 0);
      Value one = make<mlir::arith::ConstantIndexOp>(rw, loc, 1);
      make<mlir::scf::ForOp>(
          rw, loc, zero, len, one, mlir::ValueRange{},
          [&](mlir::OpBuilder &b, Location at, Value i, mlir::ValueRange) {
            mlir::memref::StoreOp::create(b, at, value, view,
                                          mlir::ValueRange{i});
            mlir::scf::YieldOp::create(b, at);
          });
    }
    rw.replaceOp(op, view);
    return mlir::success();
  }
};

// An element of a buffer of slices, rebuilt from its address and length
// (ADR 0048, section 4).
// `unsafe loan b`: the same elements at an address that LLVM cannot trace
// back to `b`. The empty block may have written `b` and kept its address,
// so what was stored in `b` is not carried past it, nor past a later call.
struct LoanLowering : mlir::OpConversionPattern<LoanOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(LoanOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto type = mlir::dyn_cast_or_null<mlir::MemRefType>(
        getTypeConverter()->convertType(op.getType()));
    Value b = adaptor.getBuffer();
    if (!type || !mlir::isa<mlir::MemRefType>(b.getType()))
      return mlir::failure();
    Type i64 = rw.getI64Type();
    Value addr =
        make<mlir::arith::IndexCastOp>(rw, loc, i64, firstAddress(rw, loc, b));
    Value hidden =
        make<mlir::LLVM::InlineAsmOp>(
            rw, loc, mlir::TypeRange{i64}, mlir::ValueRange{addr}, "",
            "=r,0,~{memory}", /*has_side_effects=*/true,
            /*is_align_stack=*/false,
            mlir::LLVM::tailcallkind::TailCallKind::None, /*convergent=*/false,
            mlir::LLVM::AsmDialectAttr(), mlir::ArrayAttr())
            .getResult(0);
    Value len = make<mlir::memref::DimOp>(rw, loc, b, 0);
    rw.replaceOp(op, sliceAt(rw, loc, type, hidden, len));
    return mlir::success();
  }
};

// An empty block that is told the buffer's address and says it changes
// memory: LLVM then takes the buffer to be read and written by it, and by any
// call after it, whatever the function was promised of its parameters.
struct ShareLowering : mlir::OpConversionPattern<ShareOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(ShareOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Value b = adaptor.getBuffer();
    if (!mlir::isa<mlir::MemRefType>(b.getType()))
      return mlir::failure();
    Location loc = op.getLoc();
    Value addr = make<mlir::arith::IndexCastOp>(rw, loc, rw.getI64Type(),
                                                firstAddress(rw, loc, b));
    make<mlir::LLVM::InlineAsmOp>(
        rw, loc, mlir::TypeRange{}, mlir::ValueRange{addr}, "", "r,~{memory}",
        /*has_side_effects=*/true,
        /*is_align_stack=*/false, mlir::LLVM::tailcallkind::TailCallKind::None,
        /*convergent=*/false, mlir::LLVM::AsmDialectAttr(), mlir::ArrayAttr());
    rw.eraseOp(op);
    return mlir::success();
  }
};

struct AtAddressLowering : mlir::OpConversionPattern<AtAddressOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(AtAddressOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    auto type = mlir::dyn_cast_or_null<mlir::MemRefType>(
        getTypeConverter()->convertType(op.getType()));
    if (!type)
      return mlir::failure();
    Value addr = make<mlir::arith::IndexCastOp>(
        rw, op.getLoc(), rw.getI64Type(), adaptor.getAddress());
    rw.replaceOp(op, sliceAt(rw, op.getLoc(), type, addr, adaptor.getLength()));
    return mlir::success();
  }
};

// The address of a slice's first element: its storage's aligned pointer
// plus its offset, in bytes.
struct AddressLowering : mlir::OpConversionPattern<AddressOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(AddressOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    Value src = adaptor.getSlice();
    if (!mlir::isa<mlir::MemRefType>(src.getType()))
      return mlir::failure();
    Value at = firstAddress(rw, loc, src);
    // The fields of a buffer of records are its bytes where they lie side by
    // side (#2397).
    if (auto offsets =
            op->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.offsets");
        offsets && !offsets.empty()) {
      Value n = make<mlir::memref::DimOp>(rw, loc, src, 0);
      Value together;
      for (auto [i, field] : llvm::enumerate(adaptor.getRest())) {
        Value per = make<mlir::arith::ConstantIndexOp>(rw, loc, offsets[i]);
        Value want = make<mlir::arith::AddIOp>(
            rw, loc, at, make<mlir::arith::MulIOp>(rw, loc, n, per));
        Value here =
            make<mlir::arith::CmpIOp>(rw, loc, mlir::arith::CmpIPredicate::eq,
                                      firstAddress(rw, loc, field), want);
        together =
            together
                ? make<mlir::arith::AndIOp>(rw, loc, together, here).getResult()
                : here;
      }
      Value none = make<mlir::arith::ConstantIndexOp>(rw, loc, 0);
      at = make<mlir::arith::SelectOp>(rw, loc, together, at, none);
    }
    rw.replaceOp(op, at);
    return mlir::success();
  }
};

struct AbortLowering : mlir::OpConversionPattern<AbortOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      AbortOp op, OpAdaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    llvm::SmallVector<Value> results;
    for (Type t : op.getResultTypes()) {
      Type c = getTypeConverter()->convertType(t);
      if (auto i = mlir::dyn_cast_or_null<mlir::IntegerType>(c)) {
        results.push_back(
            make<mlir::arith::ConstantOp>(rw, loc, i, rw.getIntegerAttr(i, 0)));
        continue;
      }
      // A record's buffer field (#1744): a slice of no elements, or an
      // inline array of ones nobody reads.
      if (auto m = mlir::dyn_cast_or_null<mlir::MemRefType>(c)) {
        if (m.hasStaticShape() && m.getLayout().isIdentity()) {
          results.push_back(storageAtStart(op, m, rw));
          continue;
        }
        auto none = mlir::MemRefType::get({0}, m.getElementType());
        Value storage = storageAtStart(op, none, rw);
        results.push_back(make<mlir::memref::CastOp>(rw, loc, m, storage));
        continue;
      }
      // A record never made: zeros of its layout, before the trap.
      if (!c || !mlir::LLVM::isCompatibleType(c))
        return mlir::failure();
      results.push_back(make<mlir::LLVM::ZeroOp>(rw, loc, c));
    }
    make<mlir::LLVM::Trap>(rw, loc);
    rw.replaceOp(op, results);
    return mlir::success();
  }
};

// The arguments C takes by address, `inout` and `out` scalars (#1723),
// counted as C counts them, a list of strings as one. What C left in each is
// one of the op's last results.
llvm::ArrayRef<int64_t> inoutArgs(ForeignOp op) {
  if (auto at = op->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.inout"))
    return at.asArrayRef();
  return {};
}

// The helpers that make a list of C strings, `char *const argv[]`, from
// Pia's list of slices.
constexpr llvm::StringLiteral kStringsCopy = "__pia_strings_copy";

// The operands of `op` that are the addresses of a list of strings, each
// with the list's lengths after it (SliceBuffers.cpp).
llvm::ArrayRef<int64_t> stringLists(ForeignOp op) {
  auto a = op->getAttrOfType<mlir::DenseI64ArrayAttr>(kStringLists);
  return a ? a.asArrayRef() : llvm::ArrayRef<int64_t>();
}

// Adds the two helpers to `module`:
//
//   size(lengths, count): the bytes the strings take, each with a NUL.
//   copy(list, bytes, addresses, lengths, count): writes the strings to
//     `bytes`, a NUL after each, and where each starts to `list`, with a
//     null address after the last.
void addStringHelpers(mlir::ModuleOp module) {
  mlir::MLIRContext *ctx = module.getContext();
  Location loc = module.getLoc();
  OpBuilder b(ctx);
  Type i8 = b.getI8Type(), i64 = b.getI64Type();
  auto ptr = mlir::LLVM::LLVMPointerType::get(ctx);
  auto c64 = [&](int64_t v) -> Value {
    return make<mlir::LLVM::ConstantOp>(b, loc, i64, b.getI64IntegerAttr(v));
  };
  auto at = [&](Type element, Value base, Value index) -> Value {
    return make<mlir::LLVM::GEPOp>(b, loc, ptr, element, base,
                                   llvm::ArrayRef<mlir::LLVM::GEPArg>{index});
  };
  // A function whose loop carries the bytes so far over each string:
  // `step` handles string `i`, whose length is given, and `finish` ends it.
  auto addLoop =
      [&](llvm::StringRef name, Type result, llvm::ArrayRef<Type> params,
          unsigned lengths,
          llvm::function_ref<void(mlir::Block *, Value i, Value sofar,
                                  Value length)>
              step,
          llvm::function_ref<void(mlir::Block *, Value total)> finish) {
        b.setInsertionPointToEnd(module.getBody());
        auto f = make<mlir::LLVM::LLVMFuncOp>(
            b, loc, name, mlir::LLVM::LLVMFunctionType::get(result, params),
            mlir::LLVM::Linkage::Internal);
        mlir::Block *entry = f.addEntryBlock(b);
        mlir::Region *body = entry->getParent();
        mlir::Block *head =
            b.createBlock(body, body->end(), {i64, i64}, {loc, loc});
        mlir::Block *each = b.createBlock(body, body->end());
        mlir::Block *done = b.createBlock(body, body->end());
        Value i = head->getArgument(0), sofar = head->getArgument(1);
        b.setInsertionPointToEnd(entry);
        Value zero = c64(0), one = c64(1);
        make<mlir::LLVM::BrOp>(b, loc, mlir::ValueRange{zero, zero}, head);
        b.setInsertionPointToEnd(head);
        Value more =
            make<mlir::LLVM::ICmpOp>(b, loc, mlir::LLVM::ICmpPredicate::ult, i,
                                     entry->getArguments().back());
        make<mlir::LLVM::CondBrOp>(b, loc, more, each, done);
        b.setInsertionPointToEnd(each);
        Value length = make<mlir::LLVM::LoadOp>(
            b, loc, i64, at(i64, entry->getArgument(lengths), i));
        step(entry, i, sofar, length);
        Value end = make<mlir::LLVM::AddOp>(b, loc, sofar, length);
        Value next = make<mlir::LLVM::AddOp>(b, loc, i, one);
        Value start = make<mlir::LLVM::AddOp>(b, loc, end, one);
        make<mlir::LLVM::BrOp>(b, loc, mlir::ValueRange{next, start}, head);
        b.setInsertionPointToEnd(done);
        finish(entry, sofar);
      };
  addLoop(
      kStringsSize, i64, {ptr, i64}, 0,
      [](mlir::Block *, Value, Value, Value) {},
      [&](mlir::Block *, Value total) {
        make<mlir::LLVM::ReturnOp>(b, loc, total);
      });
  addLoop(
      kStringsCopy, mlir::LLVM::LLVMVoidType::get(ctx),
      {ptr, ptr, ptr, ptr, i64}, 3,
      [&](mlir::Block *entry, Value i, Value sofar, Value length) {
        Value to = at(i8, entry->getArgument(1), sofar);
        Value from = make<mlir::LLVM::LoadOp>(
            b, loc, ptr, at(ptr, entry->getArgument(2), i));
        make<mlir::LLVM::MemcpyOp>(b, loc, to, from, length,
                                   /*isVolatile=*/false);
        Value nul =
            make<mlir::LLVM::ConstantOp>(b, loc, i8, b.getI8IntegerAttr(0));
        make<mlir::LLVM::StoreOp>(b, loc, nul, at(i8, to, length));
        make<mlir::LLVM::StoreOp>(b, loc, to,
                                  at(ptr, entry->getArgument(0), i));
      },
      [&](mlir::Block *entry, Value) {
        make<mlir::LLVM::StoreOp>(
            b, loc, make<mlir::LLVM::ZeroOp>(b, loc, ptr),
            at(ptr, entry->getArgument(0), entry->getArgument(4)));
        make<mlir::LLVM::ReturnOp>(b, loc, mlir::ValueRange{});
      });
}

// C's list of the `count` strings at `addresses` and `lengths`, on the
// stack. The strings are copied, so that each ends in the NUL that C
// looks for, which a slice does not promise.
Value stringList(OpBuilder &b, Location loc, Value addresses, Value lengths,
                 Value count) {
  Type i8 = b.getI8Type(), i64 = b.getI64Type();
  auto ptr = mlir::LLVM::LLVMPointerType::get(b.getContext());
  Value one = make<mlir::LLVM::ConstantOp>(b, loc, i64, b.getI64IntegerAttr(1));
  Value slots = make<mlir::LLVM::AddOp>(b, loc, count, one);
  Value list = make<mlir::LLVM::AllocaOp>(b, loc, ptr, ptr, slots, 8);
  Value size =
      make<mlir::LLVM::CallOp>(b, loc, mlir::TypeRange{i64}, kStringsSize,
                               mlir::ValueRange{lengths, count})
          .getResult();
  Value bytes = make<mlir::LLVM::AllocaOp>(b, loc, ptr, i8, size, 1);
  make<mlir::LLVM::CallOp>(
      b, loc, mlir::TypeRange{}, kStringsCopy,
      mlir::ValueRange{list, bytes, addresses, lengths, count});
  return list;
}

// A value as C passes it: its type, and how C extends one narrower than an
// int at the call (Apple arm64, and x86_64 System V as clang and GCC compile
// it).
struct CValue {
  Type type;
  std::optional<llvm::StringRef> ext;
  // Declared both signed and unsigned, so each call extends its own.
  bool mixed = false;
};

// A C function's signature, as one declaration or all of them give it.
struct CSignature {
  llvm::SmallVector<CValue> args;
  std::optional<CValue> result;
};

// The function type a symbol is declared with, on a `pia.foreign` whose own
// C types are others.
constexpr llvm::StringLiteral kDeclaredType = "pia.c_type";

// What a Pia declaration is called in the module if its own name is the C
// symbol's.
constexpr llvm::StringLiteral kRenamed = "pia$ffi$";

// The integer registers of Apple arm64. A later argument is on the stack,
// where it takes its own width.
constexpr size_t kCRegisters = 8;

CSignature signatureInC(ForeignOp op, const mlir::TypeConverter &types) {
  auto ptr = mlir::LLVM::LLVMPointerType::get(op.getContext());
  auto value = [&](Type t) -> CValue {
    Type c = types.convertType(t);
    if (c && mlir::isa<mlir::MemRefType, mlir::FunctionType>(c))
      return {ptr, std::nullopt};
    auto i = mlir::dyn_cast<IntType>(t);
    unsigned width = i ? reprOf(i).width : 0;
    if (t.isInteger(1))
      return {c, mlir::LLVM::LLVMDialect::getZExtAttrName()};
    if (!i || width >= 32)
      return {c, std::nullopt};
    return {c, i.isSigned() ? mlir::LLVM::LLVMDialect::getSExtAttrName()
                            : mlir::LLVM::LLVMDialect::getZExtAttrName()};
  };
  CSignature sig;
  // C takes a list of strings as one pointer, not Pia's two buffers.
  for (auto [i, a] : llvm::enumerate(op.getArgs()))
    if (!llvm::is_contained(stringLists(op), int64_t(i) - 1))
      sig.args.push_back(value(a.getType()));
  // C takes an `inout` scalar by address and returns nothing for it.
  llvm::ArrayRef<int64_t> inout = inoutArgs(op);
  for (int64_t i : inout)
    sig.args[i] = {ptr, std::nullopt};
  if (op.getNumResults() > inout.size())
    sig.result = value(op.getResult(0).getType());
  // A @deref function returns a pointer in C, and its call loads the
  // result through it.
  if (op->hasAttr("pia.deref"))
    sig.result = CValue{ptr, std::nullopt};
  return sig;
}

// Makes `all`, what earlier declarations of a C function say of one value,
// say what `one` does too. False if C would pass the two differently.
bool agreeInC(CValue &all, const CValue &one) {
  if (all.type != one.type) {
    auto a = mlir::dyn_cast<mlir::IntegerType>(all.type);
    auto b = mlir::dyn_cast<mlir::IntegerType>(one.type);
    auto isPtr = [](Type t) {
      return mlir::isa<mlir::LLVM::LLVMPointerType>(t);
    };
    if (a && b && std::max(a.getWidth(), b.getWidth()) == 8 &&
        std::min(a.getWidth(), b.getWidth()) == 1) {
      // A bool is a byte.
      all.type = a.getWidth() == 8 ? a : b;
    } else if ((isPtr(all.type) && b && b.getWidth() == 64) ||
               (isPtr(one.type) && a && a.getWidth() == 64)) {
      all.type = isPtr(all.type) ? all.type : one.type;
    } else {
      return false;
    }
  }
  if (all.ext != one.ext)
    all.mixed = true;
  return true;
}

std::string nameInC(const CValue &v) {
  if (mlir::isa<mlir::LLVM::LLVMPointerType>(v.type))
    return "an address";
  if (v.type.isInteger(1))
    return "a bool";
  if (auto i = mlir::dyn_cast<mlir::IntegerType>(v.type))
    return cat("an integer of ", i.getWidth(), " bits");
  return v.type.isF32() ? "an f32" : "an f64";
}

// Adds the declaration `one` of a C function to `all`, the earlier ones.
// Returns what C would do differently for the two, or nothing. The first
// `named` arguments alone are compared if the function is variadic. `there`
// and `here` are the Pia functions that make the declarations.
std::string mergeInC(CSignature &all, const CSignature &one,
                     std::optional<int64_t> named, llvm::StringRef there,
                     llvm::StringRef here) {
  auto both = [&](const std::string &a, const std::string &b) {
    return cat(a, " in '", there.str(), "' and ", b, " in '", here.str(), "'");
  };
  if (!named && all.args.size() != one.args.size())
    return cat("the number of arguments is ",
               both(cat(all.args.size()), cat(one.args.size())));
  size_t count = named ? size_t(*named) : all.args.size();
  for (size_t i = 0; i < count; ++i) {
    CValue before = all.args[i];
    if (!agreeInC(all.args[i], one.args[i]))
      return cat("argument ", i + 1, " is ",
                 both(nameInC(before), nameInC(one.args[i])));
    if (all.args[i].mixed && i >= kCRegisters)
      return cat("argument ", i + 1, " is signed in one of '", there.str(),
                 "' and '", here.str(), "' and unsigned in the other");
  }
  // A caller may leave a result unread.
  if (!all.result) {
    all.result = one.result;
  } else if (one.result) {
    CValue before = *all.result;
    if (!agreeInC(*all.result, *one.result))
      return cat("the result is ", both(nameInC(before), nameInC(*one.result)));
  }
  return "";
}

// `v`, one of the C types of a declaration, as the `type` that C passes it
// at for another declaration of the function.
Value asInC(mlir::ConversionPatternRewriter &rw, Location loc, Value v,
            Type type, bool isSigned) {
  Type from = v.getType();
  if (from == type)
    return v;
  if (mlir::isa<mlir::FunctionType>(from) ||
      mlir::isa<mlir::FunctionType>(type))
    return make<mlir::UnrealizedConversionCastOp>(rw, loc, type, v)
        .getResult(0);
  if (mlir::isa<mlir::LLVM::LLVMPointerType>(type))
    return make<mlir::LLVM::IntToPtrOp>(rw, loc, type, v);
  if (mlir::isa<mlir::LLVM::LLVMPointerType>(from))
    return make<mlir::LLVM::PtrToIntOp>(rw, loc, type, v);
  if (type.isInteger(1))
    return make<mlir::LLVM::ICmpOp>(
        rw, loc, mlir::LLVM::ICmpPredicate::ne, v,
        make<mlir::LLVM::ConstantOp>(rw, loc, from,
                                     rw.getIntegerAttr(from, 0)));
  if (isSigned)
    return make<mlir::LLVM::SExtOp>(rw, loc, type, v);
  return make<mlir::LLVM::ZExtOp>(rw, loc, type, v);
}

// `pia.foreign`: a call of the C function, which the pre-pass in
// lowerToCore declared. A buffer is passed as a pointer to its first
// element (#55), and an `inout` scalar as the address of a stack slot,
// read back after the call.
struct ForeignLowering : mlir::OpConversionPattern<ForeignOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      ForeignOp op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    llvm::ArrayRef<int64_t> lists = stringLists(op);
    // The copies of the lists live for the call alone, so that a call in a
    // loop does not grow the stack.
    Value saved;
    if (!lists.empty()) {
      saved = make<mlir::LLVM::StackSaveOp>(rw, loc, ptr);
      rw.setInsertionPointAfter(op);
      make<mlir::LLVM::StackRestoreOp>(rw, loc, saved);
      rw.setInsertionPoint(op);
    }
    llvm::SmallVector<Value> args;
    // Which of them are signed integers.
    llvm::SmallVector<bool> isSigned;
    Value addresses;
    for (auto [i, v] : llvm::enumerate(adaptor.getArgs())) {
      if (auto m = mlir::dyn_cast<mlir::MemRefType>(v.getType())) {
        auto meta = make<mlir::memref::ExtractStridedMetadataOp>(rw, loc, v);
        Value base = make<mlir::memref::ExtractAlignedPointerAsIndexOp>(
            rw, loc, v);
        Value addr = make<mlir::arith::IndexCastOp>(rw, loc, rw.getI64Type(),
                                                    base);
        Value p = make<mlir::LLVM::IntToPtrOp>(rw, loc, ptr, addr);
        Value off = make<mlir::arith::IndexCastOp>(rw, loc, rw.getI64Type(),
                                                   meta.getOffset());
        bool isList = llvm::is_contained(lists, int64_t(i));
        v = make<mlir::LLVM::GEPOp>(
            rw, loc, ptr,
            isList || addresses ? Type(rw.getI64Type()) : m.getElementType(), p,
            llvm::ArrayRef<mlir::LLVM::GEPArg>{mlir::LLVM::GEPArg(off)});
        if (isList) {
          addresses = v;
          continue;
        }
        if (addresses) {
          v = stringList(rw, loc, addresses, v,
                         make<mlir::arith::IndexCastOp>(
                             rw, loc, rw.getI64Type(), meta.getSizes()[0]));
          addresses = Value();
        }
      }
      args.push_back(v);
      auto t = mlir::dyn_cast<IntType>(op.getArgs()[i].getType());
      isSigned.push_back(t && t.isSigned());
    }
    // A bool is a byte in memory, as C's is, and an i1 as a value; a
    // function reference is its address.
    Type i1 = rw.getI1Type(), i8 = rw.getI8Type();
    llvm::SmallVector<std::pair<Value, Type>> slots;
    for (int64_t i : inoutArgs(op)) {
      Value v = args[i];
      Type type = v.getType();
      if (type == i1)
        v = make<mlir::LLVM::ZExtOp>(rw, loc, i8, v);
      else if (mlir::isa<mlir::FunctionType>(type))
        v = make<mlir::UnrealizedConversionCastOp>(rw, loc, ptr, v)
                .getResult(0);
      Value slot;
      {
        // At the function's entry, so that a loop makes one slot.
        mlir::OpBuilder::InsertionGuard guard(rw);
        auto fn = op->getParentOfType<mlir::func::FuncOp>();
        rw.setInsertionPointToStart(&fn.getBody().front());
        Value one = make<mlir::LLVM::ConstantOp>(rw, loc, rw.getI64Type(),
                                                 rw.getI64IntegerAttr(1));
        slot = make<mlir::LLVM::AllocaOp>(rw, loc, ptr, v.getType(), one);
      }
      make<mlir::LLVM::StoreOp>(rw, loc, v, slot);
      args[i] = slot;
      slots.push_back({slot, type});
    }
    // The other function references go as the pointers the symbol is
    // declared with.
    for (Value &v : args)
      if (mlir::isa<mlir::FunctionType>(v.getType()))
        v = asInC(rw, loc, v, ptr, false);
    // Another declaration of the symbol may give it other types that C
    // passes alike.
    mlir::FunctionType declared;
    if (auto t = op->getAttrOfType<mlir::TypeAttr>(kDeclaredType)) {
      declared = mlir::cast<mlir::FunctionType>(t.getValue());
      for (auto [i, type] : llvm::enumerate(declared.getInputs()))
        args[i] = asInC(rw, loc, args[i], type, isSigned[i]);
    }
    // A `@serial` function's call, with the read through what it returned,
    // holds the lock (Emit.cpp's defineSerialLock).
    auto lock = [&](llvm::StringRef routine) {
      if (op->hasAttr("pia.serial"))
        make<mlir::LLVM::CallOp>(rw, loc, mlir::TypeRange{}, routine,
                                 mlir::ValueRange{});
    };
    // The op's results: C's own, then what it left in each slot.
    auto finish = [&](mlir::ValueRange own) {
      lock(kSerialLeave);
      llvm::SmallVector<Value> all(own);
      for (auto [slot, type] : slots) {
        bool isFunction = mlir::isa<mlir::FunctionType>(type);
        Type held = type == i1 ? i8 : isFunction ? Type(ptr) : type;
        Value v = make<mlir::LLVM::LoadOp>(rw, loc, held, slot);
        if (isFunction)
          v = make<mlir::UnrealizedConversionCastOp>(rw, loc, type, v)
                  .getResult(0);
        if (type == i1)
          v = make<mlir::LLVM::ICmpOp>(
              rw, loc, mlir::LLVM::ICmpPredicate::ne, v,
              make<mlir::LLVM::ConstantOp>(rw, loc, i8,
                                           rw.getI8IntegerAttr(0)));
        all.push_back(v);
      }
      rw.replaceOp(op, all);
      return mlir::success();
    };
    // C's own result as the type this declaration gives it, if it reads it.
    auto own = llvm::drop_end(op.getResultTypes(), slots.size());
    auto returned = [&](mlir::ValueRange got) {
      llvm::SmallVector<Value> values;
      for (auto [v, t] : llvm::zip(got, own))
        values.push_back(
            asInC(rw, loc, v, getTypeConverter()->convertType(t), false));
      return values;
    };
    if (op->hasAttr("pia.variadic") || op->hasAttr("pia.deref")) {
      auto module = op->getParentOfType<mlir::ModuleOp>();
      auto callee = module.lookupSymbol<mlir::LLVM::LLVMFuncOp>(op.getSymbol());
      if (!callee)
        return rw.notifyMatchFailure(op, "no llvm.func declaration");
      lock(kSerialEnter);
      auto call = make<mlir::LLVM::CallOp>(rw, loc, callee, args);
      if (!op->hasAttr("pia.deref"))
        return finish(returned(call->getResults()));
      // C returned a pointer to the result: read it here, so that the
      // pointer never reaches Pia (ADR 0057, section 5).
      Type result = getTypeConverter()->convertType(op.getResult(0).getType());
      auto load = make<mlir::LLVM::LoadOp>(rw, loc, result, call.getResult());
      return finish(load.getResult());
    }
    // A function reference is a pointer in the declaration, so that one
    // symbol may be called at several function types (`dlsym` is).
    llvm::SmallVector<Type> results;
    if (declared) {
      results.assign(declared.getResults().begin(),
                     declared.getResults().end());
    } else {
      for (Type t : own) {
        Type c = getTypeConverter()->convertType(t);
        results.push_back(c && mlir::isa<mlir::FunctionType>(c) ? Type(ptr)
                                                                : c);
      }
    }
    lock(kSerialEnter);
    auto call =
        make<mlir::func::CallOp>(rw, loc, op.getSymbol(), results, args);
    return finish(returned(call.getResults()));
  }
};

//===----------------------------------------------------------------------===//
// Recursive values (ADR 0047, step 3)
//===----------------------------------------------------------------------===//

// The value `v` of a payload as `field` holds it: a buffer as its address and
// length.
Value toField(mlir::ConversionPatternRewriter &rw, Location loc, Value v,
              Type field) {
  auto type = mlir::dyn_cast<mlir::MemRefType>(v.getType());
  if (!type)
    return v;
  mlir::MLIRContext *ctx = rw.getContext();
  Type i64 = rw.getI64Type();
  Value d =
      make<mlir::UnrealizedConversionCastOp>(
          rw, loc, mlir::TypeRange{descriptorType(ctx)}, mlir::ValueRange{v})
          .getResult(0);
  auto part = [&](llvm::ArrayRef<int64_t> at) -> Value {
    return make<mlir::LLVM::ExtractValueOp>(rw, loc, d, at);
  };
  Value bytes = make<mlir::LLVM::ConstantOp>(
      rw, loc, i64, rw.getI64IntegerAttr(elementBytes(type.getElementType())));
  Value skip = make<mlir::LLVM::MulOp>(rw, loc, part({2}), bytes);
  Value first = make<mlir::LLVM::GEPOp>(
      rw, loc, mlir::LLVM::LLVMPointerType::get(ctx),
      mlir::IntegerType::get(ctx, 8), part({1}), mlir::ValueRange{skip});
  Value out = make<mlir::LLVM::UndefOp>(rw, loc, field);
  out = make<mlir::LLVM::InsertValueOp>(rw, loc, out, first,
                                        llvm::ArrayRef<int64_t>{0});
  return make<mlir::LLVM::InsertValueOp>(rw, loc, out, part({3, 0}),
                                         llvm::ArrayRef<int64_t>{1});
}

// What `field` holds, as the `type` of the payload's value.
Value fromField(mlir::ConversionPatternRewriter &rw, Location loc, Value field,
                Type type) {
  // Spec-only: a bit that nothing reads.
  if (mlir::isa<mlir::LLVM::LLVMArrayType>(field.getType()))
    return make<mlir::LLVM::ZeroOp>(rw, loc, type);
  if (!mlir::isa<mlir::MemRefType>(type))
    return field;
  Type i64 = rw.getI64Type();
  Value first = make<mlir::LLVM::ExtractValueOp>(rw, loc, field,
                                                 llvm::ArrayRef<int64_t>{0});
  Value length = make<mlir::LLVM::ExtractValueOp>(rw, loc, field,
                                                  llvm::ArrayRef<int64_t>{1});
  auto word = [&](int64_t n) -> Value {
    return make<mlir::LLVM::ConstantOp>(rw, loc, i64, rw.getI64IntegerAttr(n));
  };
  Value d = make<mlir::LLVM::UndefOp>(rw, loc, descriptorType(rw.getContext()));
  auto put = [&](Value v, llvm::ArrayRef<int64_t> at) {
    d = make<mlir::LLVM::InsertValueOp>(rw, loc, d, v, at);
  };
  put(first, {0});
  put(first, {1});
  put(word(0), {2});
  put(length, {3, 0});
  put(word(1), {4, 0});
  return make<mlir::UnrealizedConversionCastOp>(rw, loc, mlir::TypeRange{type},
                                                mlir::ValueRange{d})
      .getResult(0);
}

// A value of the constructor `ctor`: its tag, and its payload in the
// constructor's fields. The other constructors' fields are zero, which
// nothing reads.
struct RecMakeLowering : mlir::OpConversionPattern<RecMakeOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      RecMakeOp op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    auto &types = *static_cast<const CoreTypes *>(getTypeConverter());
    const CoreTypes::RecLayout *l = types.layout(op.getType());
    if (!l) return mlir::failure();
    Location loc = op.getLoc();
    unsigned tag = l->tag.at(op.getCtor().str());
    Value v = make<mlir::LLVM::ZeroOp>(rw, loc, l->type);
    Type tt = l->type.getBody()[0];
    Value k = make<mlir::LLVM::ConstantOp>(rw, loc, tt,
                                           rw.getIntegerAttr(tt, tag));
    v = make<mlir::LLVM::InsertValueOp>(rw, loc, v, k, llvm::ArrayRef<int64_t>{0});
    unsigned at = l->first.at(op.getCtor().str());
    for (Value p : adaptor.getPayload()) {
      Type field = l->type.getBody()[at];
      if (field != noBytesType(rw.getContext()))
        v = make<mlir::LLVM::InsertValueOp>(
            rw, loc, v, toField(rw, loc, p, field),
            llvm::ArrayRef<int64_t>{static_cast<int64_t>(at)});
      ++at;
    }
    rw.replaceOp(op, v);
    return mlir::success();
  }
};

struct RecTagLowering : mlir::OpConversionPattern<RecTagOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      RecTagOp op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    Type t = getTypeConverter()->convertType(op.getType());
    Value tag = make<mlir::LLVM::ExtractValueOp>(rw, op.getLoc(), adaptor.getInput(),
                                                 llvm::ArrayRef<int64_t>{0});
    if (tag.getType() != t) return mlir::failure();
    rw.replaceOp(op, tag);
    return mlir::success();
  }
};

struct RecPayloadLowering : mlir::OpConversionPattern<RecPayloadOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      RecPayloadOp op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    auto &types = *static_cast<const CoreTypes *>(getTypeConverter());
    const CoreTypes::RecLayout *l = types.layout(op.getInput().getType());
    if (!l) return mlir::failure();
    Location loc = op.getLoc();
    unsigned at = l->first.at(op.getCtor().str());
    llvm::SmallVector<Value> out;
    for (Type r : op.getResultTypes()) {
      Type t = getTypeConverter()->convertType(r);
      if (!t) return mlir::failure();
      Value f = make<mlir::LLVM::ExtractValueOp>(
          rw, loc, adaptor.getInput(),
          llvm::ArrayRef<int64_t>{static_cast<int64_t>(at++)});
      out.push_back(fromField(rw, loc, f, t));
    }
    rw.replaceOp(op, out);
    return mlir::success();
  }
};

// The last op, in the block of `row`, that reads the array `row` loads, or
// null when something but a load or a `len` uses it: a row of a row is read
// for as long as its own elements are.
mlir::Operation *lastRead(LoadOp row) {
  mlir::Operation *last = row;
  llvm::SmallVector<mlir::Operation *> work(row->getUsers());
  while (!work.empty()) {
    mlir::Operation *use = work.pop_back_val();
    if (!mlir::isa<LoadOp, LenOp>(use))
      return nullptr;
    if (mlir::isa<ArrayType>(use->getResult(0).getType()))
      work.append(use->user_begin(), use->user_end());
    mlir::Operation *at = row->getBlock()->findAncestorOpInBlock(*use);
    if (!at)
      return nullptr;
    if (last->isBeforeInBlock(at))
      last = at;
  }
  return last;
}

// Whether `op`, or an op in it, may write or free memory.
bool mayChangeMemory(mlir::Operation *op) {
  auto effects = mlir::getEffectsRecursively(op);
  return !effects ||
         llvm::any_of(
             *effects, [](const mlir::MemoryEffects::EffectInstance &e) {
               return mlir::isa<mlir::MemoryEffects::Write,
                                mlir::MemoryEffects::Free>(e.getEffect());
             });
}

// Marks each load of an array from a buffer of arrays whose elements are all
// read before any memory changes: they are read where they lie, so that
// `xs.[k].[i]` does not copy the row to read one of them (#2411).
void readRowsInPlace(mlir::ModuleOp module) {
  module.walk([](LoadOp row) {
    if (!mlir::isa<ArrayType>(row.getType()))
      return;
    mlir::Operation *last = lastRead(row);
    if (!last)
      return;
    for (mlir::Operation *op = row; op != last;) {
      op = op->getNextNode();
      if (mayChangeMemory(op))
        return;
    }
    row->setAttr(PiaDialect::getInPlaceAttrName(),
                 mlir::UnitAttr::get(row.getContext()));
  });
}

struct StoreLowering : mlir::OpConversionPattern<StoreOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      StoreOp op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    // Its part was written where it lies (readInPlace).
    if (op->hasAttr(PiaDialect::getInPlaceAttrName())) {
      rw.eraseOp(op);
      return mlir::success();
    }
    Value v = adaptor.getValue();
    // An array into a buffer of arrays: its row, read whole.
    auto buffer = mlir::cast<mlir::MemRefType>(adaptor.getBuffer().getType());
    if (mlir::isa<mlir::MemRefType>(v.getType()) &&
        mlir::isa<mlir::LLVM::LLVMStructType>(buffer.getElementType()))
      v = make<mlir::LLVM::LoadOp>(rw, op.getLoc(), buffer.getElementType(),
                                   arrayPointer(rw, op.getLoc(), v));
    // A function reference is stored as its address (ADR 0071).
    if (mlir::isa<mlir::FunctionType>(v.getType())) {
      auto ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
      v = make<mlir::UnrealizedConversionCastOp>(rw, op.getLoc(), ptr, v)
              .getResult(0);
      v = make<mlir::LLVM::PtrToIntOp>(rw, op.getLoc(), rw.getI64Type(), v);
    }
    auto store = rw.replaceOpWithNewOp<mlir::memref::StoreOp>(
        op, v, adaptor.getBuffer(), mlir::ValueRange{adaptor.getIndex()});
    store->setLoc(withScopes(op, store.getLoc()));
    return mlir::success();
  }
};

//===----------------------------------------------------------------------===//
// Atomics (ADR 0052)
//===----------------------------------------------------------------------===//

// A cell is a one-element memref, and its ops are LLVM atomics on the
// memref's aligned pointer. LLVM's backends pick each target's instructions
// (ADR 0052, section 5); `relaxed` is LLVM's `monotonic`.
mlir::LLVM::AtomicOrdering llvmOrder(MemoryOrder o) {
  using L = mlir::LLVM::AtomicOrdering;
  switch (o) {
  case MemoryOrder::relaxed:
    return L::monotonic;
  case MemoryOrder::acquire:
    return L::acquire;
  case MemoryOrder::release:
    return L::release;
  case MemoryOrder::acq_rel:
    return L::acq_rel;
  case MemoryOrder::seq_cst:
    return L::seq_cst;
  }
  return L::seq_cst;
}

// The failure order a compare-and-swap loop uses for an op of order `o`:
// its read half, which is all a failed exchange does.
mlir::LLVM::AtomicOrdering readHalf(MemoryOrder o) {
  using L = mlir::LLVM::AtomicOrdering;
  switch (o) {
  case MemoryOrder::acquire:
  case MemoryOrder::acq_rel:
    return L::acquire;
  case MemoryOrder::seq_cst:
    return L::seq_cst;
  default:
    return L::monotonic;
  }
}

// Inside a `@target(x86_64_linux)` item, code may rely on TSO (ADR 0052,
// section 6): a relaxed load is emitted as acquire and a relaxed store as
// release, which x86_64 compiles to the same `mov`, and a relaxed
// read-modify-write as acq_rel, which a `lock` prefix already is. So LLVM
// may no longer reorder them, which is what the proof of such an item may
// assume. Each access is tagged `pia.tso` with its source location, and
// translate() checks after LLVM's optimiser that every tagged access is
// still that strong and still there.
bool reliesOnTso(mlir::Operation *op) {
  auto fn = op->getParentOfType<mlir::func::FuncOp>();
  auto t = fn ? fn->getAttrOfType<mlir::StringAttr>("pia.target") : nullptr;
  return t && t.getValue() == "x86_64_linux";
}

// `o`, or `strong` in its place when `o` is relaxed and the op relies on
// TSO.
MemoryOrder tsoOrder(bool tso, MemoryOrder o, MemoryOrder strong) {
  return tso && o == MemoryOrder::relaxed ? strong : o;
}

// The source location an access is tagged with: file:line:col.
std::string sourceOf(Location loc) {
  if (auto f = mlir::dyn_cast<mlir::FileLineColLoc>(loc))
    return cat(f.getFilename().str(), ":", f.getLine(), ":", f.getColumn());
  if (auto n = mlir::dyn_cast<mlir::NameLoc>(loc))
    return sourceOf(n.getChildLoc());
  return "?";
}

void tagTso(bool tso, mlir::Operation *access, Location loc) {
  if (tso)
    access->setAttr(kTsoAttr,
                    mlir::StringAttr::get(access->getContext(), sourceOf(loc)));
}

// A cell's address and how its values are held there. A bool is a byte,
// since LLVM's atomics take whole bytes.
struct CellAccess {
  Value ptr;
  mlir::IntegerType storage;
  unsigned align;
  bool isBool;
  bool isSigned;

  Value toStorage(OpBuilder &b, Location loc, Value v) const {
    if (!isBool)
      return v;
    return make<mlir::arith::ExtUIOp>(b, loc, storage, v);
  }
  Value fromStorage(OpBuilder &b, Location loc, Value v) const {
    if (!isBool)
      return v;
    Value zero = make<mlir::arith::ConstantOp>(b, loc, storage,
                                               b.getIntegerAttr(storage, 0));
    return make<mlir::arith::CmpIOp>(b, loc, mlir::arith::CmpIPredicate::ne, v,
                                     zero);
  }
};

CellAccess cellAccess(OpBuilder &b, Location loc, AtomicType cell,
                      Value memref) {
  auto ptr = mlir::LLVM::LLVMPointerType::get(b.getContext());
  Value base =
      make<mlir::memref::ExtractAlignedPointerAsIndexOp>(b, loc, memref);
  Value addr = make<mlir::arith::IndexCastOp>(b, loc, b.getI64Type(), base);
  CellAccess c;
  c.ptr = make<mlir::LLVM::IntToPtrOp>(b, loc, ptr, addr);
  c.storage = mlir::cast<mlir::IntegerType>(
      mlir::cast<mlir::MemRefType>(memref.getType()).getElementType());
  c.align = c.storage.getWidth() / 8;
  c.isBool = cell.getElementType().isInteger(1);
  auto it = mlir::dyn_cast<IntType>(cell.getElementType());
  c.isSigned = it && reprOf(it).isSigned;
  return c;
}

// `atomic_new v`: the cell's memory is a slot in the function's frame,
// allocated at entry so that a cell made in a loop does not grow the stack.
struct AtomicNewLowering : mlir::OpConversionPattern<AtomicNewOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(AtomicNewOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto type = mlir::dyn_cast_or_null<mlir::MemRefType>(
        getTypeConverter()->convertType(op.getType()));
    auto fn = op->getParentOfType<mlir::func::FuncOp>();
    if (!type || !fn)
      return mlir::failure();
    Value storage;
    {
      mlir::OpBuilder::InsertionGuard guard(rw);
      rw.setInsertionPointToStart(&fn.getBody().front());
      storage = make<mlir::memref::AllocaOp>(rw, atStart(loc, fn), type);
    }
    Value v = adaptor.getValue();
    if (v.getType() != type.getElementType())
      v = make<mlir::arith::ExtUIOp>(rw, loc, type.getElementType(), v);
    Value zero = make<mlir::arith::ConstantIndexOp>(rw, loc, 0);
    make<mlir::memref::StoreOp>(rw, loc, v, storage, mlir::ValueRange{zero});
    rw.replaceOp(op, storage);
    return mlir::success();
  }
};

// `c.[i]`: the memory of the one element, seen as a cell of its own.
struct AtomicAtLowering : mlir::OpConversionPattern<AtomicAtOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(AtomicAtOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    auto type = mlir::dyn_cast_or_null<mlir::MemRefType>(
        getTypeConverter()->convertType(op.getType()));
    if (!type)
      return mlir::failure();
    Value base = make<mlir::memref::ExtractAlignedPointerAsIndexOp>(
        rw, loc, adaptor.getBuffer());
    auto parts = make<mlir::memref::ExtractStridedMetadataOp>(
        rw, loc, adaptor.getBuffer());
    Value bytes = make<mlir::arith::ConstantIndexOp>(
        rw, loc, elementBytes(type.getElementType()));
    Value from = make<mlir::arith::AddIOp>(rw, loc, parts.getOffset(),
                                           adaptor.getIndex());
    Value skip = make<mlir::arith::MulIOp>(rw, loc, from, bytes);
    Value addr = make<mlir::arith::IndexCastOp>(
        rw, loc, rw.getI64Type(),
        make<mlir::arith::AddIOp>(rw, loc, base, skip));
    Value one = make<mlir::arith::ConstantIndexOp>(rw, loc, 1);
    Value cell = sliceAt(
        rw, loc, mlir::cast<mlir::MemRefType>(adaptor.getBuffer().getType()),
        addr, one);
    rw.replaceOpWithNewOp<mlir::memref::CastOp>(op, type, cell);
    return mlir::success();
  }
};

struct AtomicLoadLowering : mlir::OpConversionPattern<AtomicLoadOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(AtomicLoadOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    CellAccess c =
        cellAccess(rw, loc, op.getCell().getType(), adaptor.getCell());
    bool tso = reliesOnTso(op);
    auto load = make<mlir::LLVM::LoadOp>(
        rw, loc, c.storage, c.ptr, c.align, /*isVolatile=*/false,
        /*isNonTemporal=*/false, /*isInvariant=*/false,
        /*isInvariantGroup=*/false, /*isNoundef=*/false,
        llvmOrder(tsoOrder(tso, op.getOrder(), MemoryOrder::acquire)));
    tagTso(tso, load, loc);
    if (op.getOrdered())
      orderAfter(rw, loc, load);
    rw.replaceOp(op, c.fromStorage(rw, loc, load));
    return mlir::success();
  }

  // `@ordered`: a fake control dependency on the value just loaded, which
  // orders the load before every later store of its thread on arm64, as
  // the RC11 paper's ARM mapping does. LLVM would delete a branch to the
  // next instruction, so it is inline assembly, with a placeholder that
  // translate() replaces by the target's instructions; its memory clobber
  // also keeps LLVM from moving later accesses above it.
  static void orderAfter(OpBuilder &b, Location loc, Value v) {
    Value wide = v;
    if (v.getType().getIntOrFloatBitWidth() < 64)
      wide = make<mlir::arith::ExtUIOp>(b, loc, b.getI64Type(), v);
    make<mlir::LLVM::InlineAsmOp>(
        b, loc, mlir::TypeRange{}, mlir::ValueRange{wide}, kOrderedAsm,
        "r,~{memory}", /*has_side_effects=*/true, /*is_align_stack=*/false,
        mlir::LLVM::tailcallkind::TailCallKind::None, /*convergent=*/false,
        mlir::LLVM::AsmDialectAttr(), mlir::ArrayAttr());
  }
};

struct AtomicStoreLowering : mlir::OpConversionPattern<AtomicStoreOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(AtomicStoreOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    CellAccess c =
        cellAccess(rw, loc, op.getCell().getType(), adaptor.getCell());
    bool tso = reliesOnTso(op);
    auto store = make<mlir::LLVM::StoreOp>(
        rw, loc, c.toStorage(rw, loc, adaptor.getValue()), c.ptr, c.align,
        /*isVolatile=*/false, /*isNonTemporal=*/false,
        /*isInvariantGroup=*/false,
        llvmOrder(tsoOrder(tso, op.getOrder(), MemoryOrder::release)));
    tagTso(tso, store, loc);
    rw.eraseOp(op);
    return mlir::success();
  }
};

struct AtomicCasLowering : mlir::OpConversionPattern<AtomicCasOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(AtomicCasOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Location loc = op.getLoc();
    CellAccess c =
        cellAccess(rw, loc, op.getCell().getType(), adaptor.getCell());
    bool tso = reliesOnTso(op);
    auto pair = make<mlir::LLVM::AtomicCmpXchgOp>(
        rw, loc, c.ptr, c.toStorage(rw, loc, adaptor.getExpected()),
        c.toStorage(rw, loc, adaptor.getDesired()),
        llvmOrder(tsoOrder(tso, op.getSuccess(), MemoryOrder::acq_rel)),
        llvmOrder(tsoOrder(tso, op.getFailure(), MemoryOrder::acquire)),
        llvm::StringRef(), c.align);
    tagTso(tso, pair, loc);
    Value old = make<mlir::LLVM::ExtractValueOp>(rw, loc, pair,
                                                 llvm::ArrayRef<int64_t>{0});
    rw.replaceOp(op, c.fromStorage(rw, loc, old));
    return mlir::success();
  }
};

// The read-modify-writes. An add or sub lowers by its stated mode (ADR
// 0052, section 2): `wrap` and `proof` are one atomicrmw; `trap` is one
// too, after which the exact result is computed from the old value it
// returns and checked as ordinary trap arithmetic is; `saturate` is a
// compare-and-swap loop, so no wrapped value is ever stored.
struct AtomicRmwLowering : mlir::OpConversionPattern<AtomicRmwOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(AtomicRmwOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    using B = mlir::LLVM::AtomicBinOp;
    Location loc = op.getLoc();
    CellAccess c =
        cellAccess(rw, loc, op.getCell().getType(), adaptor.getCell());
    Value v = c.toStorage(rw, loc, adaptor.getValue());
    bool add = op.getKind() == RmwKind::add;
    bool arith = add || op.getKind() == RmwKind::sub;
    if (arith && op.getOverflow() == OverflowMode::saturate) {
      rw.replaceOp(op, saturatingLoop(rw, op, c, v, add));
      return mlir::success();
    }
    B bin = B::xchg;
    switch (op.getKind()) {
    case RmwKind::swap:
      bin = B::xchg;
      break;
    case RmwKind::add:
      bin = B::add;
      break;
    case RmwKind::sub:
      bin = B::sub;
      break;
    case RmwKind::band:
      bin = B::_and;
      break;
    case RmwKind::bor:
      bin = B::_or;
      break;
    case RmwKind::bxor:
      bin = B::_xor;
      break;
    case RmwKind::min:
      bin = c.isSigned ? B::min : B::umin;
      break;
    case RmwKind::max:
      bin = c.isSigned ? B::max : B::umax;
      break;
    }
    bool tso = reliesOnTso(op);
    auto rmw = make<mlir::LLVM::AtomicRMWOp>(
        rw, loc, bin, c.ptr, v,
        llvmOrder(tsoOrder(tso, op.getOrder(), MemoryOrder::acq_rel)),
        llvm::StringRef(), c.align);
    tagTso(tso, rmw, loc);
    Value old = rmw;
    if (arith && op.getOverflow() == OverflowMode::trap)
      finish(rw, loc, exact(rw, loc, c, old, v, add),
             Repr{2 * c.storage.getWidth(), true},
             mlir::cast<IntType>(op.getType()), OverflowMode::trap);
    rw.replaceOp(op, c.fromStorage(rw, loc, old));
    return mlir::success();
  }

  // `old + v` or `old - v` exactly, at twice the cell's width.
  static Value exact(OpBuilder &b, Location loc, const CellAccess &c, Value old,
                     Value v, bool add) {
    unsigned w = 2 * c.storage.getWidth();
    Value x = resize(b, loc, old, c.isSigned, w);
    Value y = resize(b, loc, v, c.isSigned, w);
    if (add)
      return make<mlir::arith::AddIOp>(b, loc, x, y);
    return make<mlir::arith::SubIOp>(b, loc, x, y);
  }

  // Exchanges the old value for the clamped result until no other task
  // changed the cell in between; the result is the old value it replaced.
  static Value saturatingLoop(mlir::ConversionPatternRewriter &rw,
                              AtomicRmwOp op, const CellAccess &c, Value v,
                              bool add) {
    Location loc = op.getLoc();
    auto t = mlir::cast<IntType>(op.getType());
    bool tso = reliesOnTso(op);
    MemoryOrder order = tsoOrder(tso, op.getOrder(), MemoryOrder::acq_rel);
    auto first = make<mlir::LLVM::LoadOp>(
        rw, loc, c.storage, c.ptr, c.align, false, false, false, false, false,
        llvmOrder(tsoOrder(tso, MemoryOrder::relaxed, MemoryOrder::acquire)));
    tagTso(tso, first, loc);
    auto loop = make<mlir::scf::WhileOp>(
        rw, loc, mlir::TypeRange{c.storage},
        mlir::ValueRange{first.getResult()},
        [&](OpBuilder &b, Location l, mlir::ValueRange args) {
          Value old = args[0];
          Value next = finish(b, l, exact(b, l, c, old, v, add),
                              Repr{2 * c.storage.getWidth(), true}, t,
                              OverflowMode::saturate);
          auto pair = make<mlir::LLVM::AtomicCmpXchgOp>(
              b, l, c.ptr, old, next, llvmOrder(order), readHalf(order),
              llvm::StringRef(), c.align);
          tagTso(tso, pair, l);
          Value seen = make<mlir::LLVM::ExtractValueOp>(
              b, l, pair, llvm::ArrayRef<int64_t>{0});
          Value done = make<mlir::LLVM::ExtractValueOp>(
              b, l, pair, llvm::ArrayRef<int64_t>{1});
          Value yes = make<mlir::arith::ConstantOp>(b, l, b.getBoolAttr(true));
          Value again = make<mlir::arith::XOrIOp>(b, l, done, yes);
          make<mlir::scf::ConditionOp>(b, l, again, mlir::ValueRange{seen});
        },
        [&](OpBuilder &b, Location l, mlir::ValueRange args) {
          make<mlir::scf::YieldOp>(b, l, args);
        });
    return loop.getResult(0);
  }
};

struct FenceLowering : mlir::OpConversionPattern<FenceOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(FenceOp op, OpAdaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    make<mlir::LLVM::FenceOp>(rw, op.getLoc(), llvmOrder(op.getOrder()));
    rw.eraseOp(op);
    return mlir::success();
  }
};

// The lock of a `@locked` state (ADR 0132, section 9) is a word that is 1
// while a thread has it, in 128 bytes of its own, so that threads that wait
// for it do not slow down those that use what is beside it. Emit.cpp's
// defineStateLock gives the two routines their bodies.
struct StateLockLowering : mlir::OpConversionPattern<StateLockOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult
  matchAndRewrite(StateLockOp op, OpAdaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    constexpr int64_t kApart = 128;
    auto module = op->getParentOfType<mlir::ModuleOp>();
    std::string name = cat(op.getSymbol().str(), "$lock");
    Type byte = rw.getI8Type();
    Type ptr = mlir::LLVM::LLVMPointerType::get(rw.getContext());
    llvm::StringRef routine = op.getGive() ? kStateGive : kStateTake;
    if (!module.lookupSymbol<mlir::LLVM::GlobalOp>(name)) {
      mlir::OpBuilder::InsertionGuard guard(rw);
      rw.setInsertionPointToStart(module.getBody());
      auto room = mlir::LLVM::LLVMArrayType::get(byte, kApart);
      auto global = make<mlir::LLVM::GlobalOp>(
          rw, op.getLoc(), room, /*isConstant=*/false,
          mlir::LLVM::Linkage::Internal, name, mlir::Attribute(), kApart);
      rw.createBlock(&global.getInitializerRegion());
      Value zero = make<mlir::LLVM::ZeroOp>(rw, op.getLoc(), room);
      make<mlir::LLVM::ReturnOp>(rw, op.getLoc(), zero);
    }
    Value at = make<mlir::LLVM::AddressOfOp>(rw, op.getLoc(), ptr, name);
    rw.replaceOpWithNewOp<mlir::LLVM::CallOp>(op, mlir::TypeRange{}, routine,
                                              mlir::ValueRange{at});
    return mlir::success();
  }
};

bool isContractStatement(mlir::Operation *op) {
  return mlir::isa<contract::RequiresOp, contract::EnsuresOp, contract::CheckOp,
                   contract::ShowOp, contract::InvariantOp,
                   contract::DecreasesOp, contract::AssertOp,
                   contract::AssumeOp, contract::ObligationOp,
                   contract::HavocOthersOp, contract::ReadsOp,
                   contract::RevealOp, contract::PlacedOp, contract::TellsOp>(
      op);
}

// An op whose results are unused and that has no effect but reading.
bool isDead(mlir::Operation *op) {
  if (op->getNumResults() == 0 || !op->use_empty()) return false;
  if (op->hasTrait<mlir::OpTrait::IsTerminator>()) return false;
  if (mlir::isa<contract::ContractDialect>(op->getDialect())) return true;
  if (mlir::isa<LoadOp>(op)) return true;
  return mlir::isMemoryEffectFree(op);
}

}  // namespace

//===----------------------------------------------------------------------===//
// Stages
//===----------------------------------------------------------------------===//

namespace {
// A buffer of recursive values (ADR 0047) is a memref of their LLVM
// struct, which MemRef's lowering loads and stores as any element. MLIR
// lets a memref hold only types that say they may be its elements.
struct StructElement
    : mlir::MemRefElementTypeInterface::ExternalModel<
          StructElement, mlir::LLVM::LLVMStructType> {};
}  // namespace

void loadDialects(mlir::MLIRContext &ctx) {
  ctx.loadDialect<mlir::arith::ArithDialect, mlir::cf::ControlFlowDialect,
                  mlir::func::FuncDialect, mlir::index::IndexDialect,
                  mlir::LLVM::LLVMDialect, mlir::memref::MemRefDialect,
                  mlir::scf::SCFDialect>();
  if (!mlir::isa<mlir::MemRefElementTypeInterface>(
          mlir::LLVM::LLVMStructType::getLiteral(&ctx, {})))
    mlir::LLVM::LLVMStructType::attachInterface<StructElement>(ctx);
  mlir::registerBuiltinDialectTranslation(ctx);
  mlir::registerLLVMDialectTranslation(ctx);
}

std::string linkSymbol(llvm::StringRef path, llvm::StringRef name) {
  std::string p = path.str();
  std::replace(p.begin(), p.end(), '.', '$');
  return cat("__pia$", p, "$", cName(name));
}

namespace {

// An imported overload's name as its own module spells it (#447). The
// importer names the module's own types by their path, `get(Repro.A.box)`,
// where the module says `get(box)`, and an overload's link symbol carries
// its parameter types, so the path comes off each type the module itself
// defines. A type of a module nested in it, `Repro.A.Sub.t`, keeps its path,
// as the module spells it too.
std::string definerSpelling(llvm::StringRef path, llvm::StringRef name) {
  size_t open = name.find('(');
  if (open == llvm::StringRef::npos)
    return name.str();
  std::string prefix = (path + ".").str();
  auto isIdent = [](char c) {
    return std::isalnum(static_cast<unsigned char>(c)) || c == '_' || c == '\'';
  };
  std::string out = name.take_front(open).str();
  for (size_t i = open; i < name.size();) {
    bool starts = !isIdent(name[i - 1]) && name[i - 1] != '.';
    if (starts && name.substr(i).starts_with(prefix)) {
      size_t j = i + prefix.size();
      while (j < name.size() && isIdent(name[j]))
        ++j;
      if (j > i + prefix.size() && (j == name.size() || name[j] != '.')) {
        out += name.slice(i + prefix.size(), j);
        i = j;
        continue;
      }
    }
    out += name[i++];
  }
  return out;
}
} // namespace

// Keeps an `@fp(contract)` product from being fused anywhere the
// verifier did not see it fused (#887). The verifier lets a licensed add
// or subtract fuse with a licensed product it reads directly, and bounds
// that case (ADR 0038). Every other way a product reaches an add takes it
// as a float already rounded: stored to a buffer and read back, chosen by
// an `if`, carried round a loop, negated, or put in a record. MLIR and
// LLVM see through each of those, folding the `if` or forwarding a store
// to its load, and LLVM would then fuse the product into an add the proof
// took as separate, as in `s.[0] <- a * b; s.[0] + c` becoming
// `fma(a, b, c)` while `s.[0]` holds the rounded product. So each use of a
// licensed product other than a float operation or comparison reading it
// reads it through `llvm.arithmetic.fence`, which neither optimises
// across. A product only read by arithmetic, as in a dot product, keeps
// no fence. A kernel placed on the GPU takes the fences out again and
// keeps its adds from fusing instead (`forbidContraction`).
static void fenceEscapingProducts(mlir::ModuleOp module) {
  auto escapes = [](mlir::OpOperand &use) {
    return !mlir::isa<mlir::arith::AddFOp, mlir::arith::SubFOp,
                      mlir::arith::MulFOp, mlir::arith::DivFOp,
                      mlir::arith::RemFOp, mlir::arith::CmpFOp>(use.getOwner());
  };
  llvm::SmallVector<mlir::arith::MulFOp> products;
  module.walk([&](mlir::arith::MulFOp mul) {
    if (mlir::arith::bitEnumContainsAll(mul.getFastmath(),
                                        mlir::arith::FastMathFlags::contract) &&
        llvm::any_of(mul->getUses(), escapes))
      products.push_back(mul);
  });
  if (products.empty())
    return;
  module.getContext()->getOrLoadDialect<mlir::LLVM::LLVMDialect>();
  for (mlir::arith::MulFOp mul : products) {
    OpBuilder b(mul->getContext());
    b.setInsertionPointAfter(mul);
    Value fence = make<mlir::LLVM::ArithmeticFenceOp>(
        b, mul.getLoc(), mul.getType(), mul.getResult());
    mul.getResult().replaceUsesWithIf(fence, [&](mlir::OpOperand &use) {
      return use.getOwner() != fence.getDefiningOp() && escapes(use);
    });
  }
}

void eraseContracts(mlir::ModuleOp module) {
  // A function's copy in a theory's model only explains its failed goals
  // (ADR 0036), and nothing but another copy calls it.
  for (auto f : llvm::make_early_inc_range(module.getOps<mlir::func::FuncOp>()))
    if (f->hasAttr("pia.witness_of"))
      f.erase();
  // A generic's proof over sorts (ADR 0043) is for the verifier only, and so
  // is an instance only such a proof calls, at a stand-in for its caller's
  // function parameter (#1694).
  for (auto f : llvm::make_early_inc_range(module.getOps<mlir::func::FuncOp>()))
    if (f->hasAttr("pia.generic_proof") || f->hasAttr("pia.at_stand_ins"))
      f.erase();
  // A module's lookupSymbol scans all its operations, and the walks below
  // look up the callee of every call, many times over: in a file of a few
  // hundred functions, that was most of this function's time (#878). The
  // tables index the functions as they stand, and are made again after the
  // imports are renamed.
  std::optional<mlir::SymbolTable> table(std::in_place, module);
  // A constant of `Target` used in code, such as `Target.page_size`, is the
  // value its model gives for the target compiled for (ADR 0049): the
  // model's definition is a constant, which takes the call's place.
  module.walk([&](mlir::func::CallOp call) {
    auto f = table->lookup<mlir::func::FuncOp>(call.getCallee());
    if (!f)
      return;
    auto of = f->getAttrOfType<mlir::StringAttr>("pia.target_value");
    if (!of)
      return;
    auto def = table->lookup<mlir::func::FuncOp>(of.getValue());
    if (!def || def.getBody().empty())
      return;
    auto ret = mlir::dyn_cast<mlir::func::ReturnOp>(
        def.getBody().front().getTerminator());
    if (!ret || ret.getNumOperands() != 1 || call.getNumResults() != 1)
      return;
    // The value and the ops it is computed from, such as a literal and
    // its conversion, all without regions or block arguments.
    mlir::OpBuilder b(call);
    mlir::IRMapping map;
    std::function<Value(Value)> copy = [&](Value v) -> Value {
      if (Value done = map.lookupOrNull(v))
        return done;
      mlir::Operation *op = v.getDefiningOp();
      if (!op || op->getNumRegions() != 0 || mlir::isa<mlir::func::CallOp>(op))
        return Value();
      for (Value o : op->getOperands())
        if (!copy(o))
          return Value();
      mlir::Operation *c = b.clone(*op, map);
      return c->getResult(mlir::cast<mlir::OpResult>(v).getResultNumber());
    };
    Value v = copy(ret.getOperand(0));
    if (!v || v.getType() != call.getResult(0).getType())
      return;
    call.getResult(0).replaceAllUsesWith(v);
    call.erase();
  });
  // An imported function's body is its interface's contract, for the
  // verifier. The code is in its module's object file, so what remains is
  // a declaration of the module's link symbol (ADR 0039).
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    auto from = f->getAttrOfType<mlir::StringAttr>(PiaDialect::getImportAttrName());
    if (!from) continue;
    // An imported lemma or spec function has no code in its module: it is
    // erased here with the local ones, calls and all.
    if (auto ghost = f->getAttrOfType<mlir::StringAttr>("pia.import_ghost")) {
      f->setAttr(ghost.getValue() == "spec"    ? PiaDialect::getSpecAttrName()
                 : ghost.getValue() == "lemma" ? PiaDialect::getLemmaAttrName()
                                               : PiaDialect::getAxiomAttrName(),
                 mlir::UnitAttr::get(module.getContext()));
      f->removeAttr(PiaDialect::getImportAttrName());
      continue;
    }
    llvm::StringRef local = f.getSymName();
    local.consume_front(from.getValue());
    local.consume_front(".");
    auto link = mlir::StringAttr::get(
        module.getContext(),
        linkSymbol(from.getValue(), definerSpelling(from.getValue(), local)));
    (void)mlir::SymbolTable::replaceAllSymbolUses(f, link, module);
    f.setSymName(link);
    f.getBody().getBlocks().clear();
    f.setPrivate();
    f->removeAttr(PiaDialect::getImportAttrName());
  }
  // Nothing below adds, erases or renames a function until the last loop.
  table.emplace(module);
  // Lemmas and spec functions exist only for the verifier: calls to them,
  // and the functions themselves, are erased (docs/codegen.md).
  auto isLemma = [&](mlir::func::CallOp call) {
    auto f = table->lookup<mlir::func::FuncOp>(call.getCallee());
    return f && f->hasAttr(PiaDialect::getLemmaAttrName());
  };
  llvm::SmallVector<mlir::Operation *> statements;
  module.walk([&](mlir::Operation *op) {
    if (isContractStatement(op)) statements.push_back(op);
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
      if (isLemma(call)) statements.push_back(op);
  });
  // What only feeds a contract never runs, so it goes with the contract,
  // calls included: a contract evaluates both sides of `&&`, so code kept
  // for one could load out of bounds, and a call to another module's
  // function, a declaration here, would otherwise stay (it is not known to
  // be pure). An op is contract-only when each of its uses is in a
  // contract statement or in a contract-only op. Ops that write are kept.
  llvm::SmallPtrSet<mlir::Operation *, 32> contractOnly;
  llvm::SmallPtrSet<mlir::Operation *, 32> isStatement(statements.begin(),
                                                       statements.end());
  auto insideOnly = [&](mlir::Operation *user) {
    for (mlir::Operation *p = user; p; p = p->getParentOp())
      if (isStatement.count(p) || contractOnly.count(p)) return true;
    return false;
  };
  // A spec parameter's argument is specification too (ADR 0058): the call
  // drops it, so what computes it never runs, as with `h (old x)` passed
  // for `spec w`. Left in code, a call of a code function there would keep
  // the `old` it reads, which code cannot lower.
  auto specOperand = [&](mlir::OpOperand &use) {
    auto call = mlir::dyn_cast<mlir::func::CallOp>(use.getOwner());
    if (!call)
      return false;
    auto f = table->lookup<mlir::func::FuncOp>(call.getCallee());
    unsigned at = use.getOperandNumber();
    return f && at < f.getNumArguments() &&
           f.getArgAttr(at, PiaDialect::getSpecStateAttrName());
  };
  auto specOnlyUse = [&](mlir::OpOperand &use) {
    return specOperand(use) || insideOnly(use.getOwner());
  };
  // Whether erasing `op` could lose an effect: a write, an allocation, or
  // a call that code makes, unless it calls a spec function. Such a call
  // may write whatever it takes: a foreign function, an atomic or the
  // program's own state needs no buffer (#2071). A loop whose results only a
  // contract reads, such as an insertion sort's inner loop, still moves
  // elements. A quantifier, `forall` or `exists`, never runs, so nothing in it
  // can write: a call of a concept's function, such as `same x z` under a
  // postcondition's `forall`, goes with it.
  // A branch IRGen made for a contract, such as a postcondition's
  // `match`, never runs either, nor does a call in a lemma's argument.
  auto contractOp = [](mlir::Operation *op) {
    return op->hasAttr("pia.in_contract") || op->hasAttr("pia.in_ghost") ||
           (op->getDialect() &&
            op->getDialect()->getNamespace() ==
                contract::ContractDialect::getDialectNamespace());
  };
  auto writes = [&](mlir::Operation *op) {
    if (contractOp(op))
      return false;
    bool w = false;
    op->walk<mlir::WalkOrder::PreOrder>([&](mlir::Operation *in) {
      if (in != op && contractOp(in))
        return mlir::WalkResult::skip();
      if (auto e = mlir::dyn_cast<mlir::MemoryEffectOpInterface>(in))
        if (e.hasEffect<mlir::MemoryEffects::Write>() ||
            e.hasEffect<mlir::MemoryEffects::Allocate>() ||
            e.hasEffect<mlir::MemoryEffects::Free>())
          w = true;
      if (mlir::isa<StoreOp>(in))
        w = true;
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(in)) {
        auto f = table->lookup<mlir::func::FuncOp>(call.getCallee());
        bool spec = f && (f->hasAttr(PiaDialect::getSpecAttrName()) ||
                          f->hasAttr(PiaDialect::getLemmaAttrName()));
        if (!spec)
          w = true;
      }
      return mlir::WalkResult::advance();
    });
    return w;
  };
  for (bool changed = true; changed;) {
    changed = false;
    module.walk([&](mlir::Operation *op) {
      if (contractOnly.count(op) || isStatement.count(op)) return;
      if (op->getNumResults() == 0 || op->use_empty()) return;
      if (op->hasTrait<mlir::OpTrait::IsTerminator>()) return;
      if (mlir::isa<mlir::func::FuncOp>(op)) return;
      for (Value r : op->getResults())
        for (mlir::OpOperand &use : r.getUses())
          if (!specOnlyUse(use))
            return;
      if (writes(op)) return;
      contractOnly.insert(op);
      changed = true;
    });
  }
  // Outermost first, so a feeder inside another goes with it.
  llvm::SmallVector<mlir::Operation *> feeders;
  module.walk<mlir::WalkOrder::PreOrder>([&](mlir::Operation *op) {
    if (!contractOnly.count(op)) return mlir::WalkResult::advance();
    feeders.push_back(op);
    return mlir::WalkResult::skip();
  });
  for (mlir::Operation *op : statements) op->erase();
  // A spec argument whose computation goes stands erased until
  // eraseSpecState drops it with the callee's spec parameter.
  for (mlir::Operation *op : feeders)
    for (Value r : op->getResults())
      for (mlir::OpOperand &use : llvm::make_early_inc_range(r.getUses()))
        if (specOperand(use)) {
          OpBuilder b(use.getOwner());
          use.set(make<ErasedOp>(b, use.getOwner()->getLoc(), r.getType()));
        }
  // Users come after definitions, so the last goes first.
  for (mlir::Operation *op : llvm::reverse(feeders))
    if (op->use_empty()) op->erase();
  transforms::eraseSpecState(module);
  // Spec-only state (ADR 0041): code may store a spec value in a
  // parameter, local or field of a spec-only type, but never computes with
  // one, so each spec computation still in code only feeds such places.
  // It becomes `pia.erased`, and the parameters and results that carry it
  // are marked for the C entry points, which leave them out.
  auto specCallee = [&](mlir::func::FuncOp f) {
    return f && (f->hasAttr(PiaDialect::getLemmaAttrName()) ||
                 f->hasAttr(PiaDialect::getSpecAttrName()) ||
                 f->hasAttr(PiaDialect::getAxiomAttrName()));
  };
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    if (specCallee(f)) continue;
    mlir::FunctionType ft = f.getFunctionType();
    for (unsigned i = 0; i < ft.getNumInputs(); ++i)
      if (isSpecOnly(ft.getInput(i)) || isSpecBuffer(ft.getInput(i)))
        f.setArgAttr(i, kErased, mlir::UnitAttr::get(module.getContext()));
    for (unsigned i = 0; i < ft.getNumResults(); ++i)
      if (isSpecOnly(ft.getResult(i)))
        f.setResultAttr(i, kErased, mlir::UnitAttr::get(module.getContext()));
    llvm::SmallVector<mlir::Operation *> spec;
    f.walk<mlir::WalkOrder::PreOrder>([&](mlir::Operation *op) {
      if (op->getNumResults() == 0 || op->getNumRegions() > 0) return;
      if (mlir::isa<ErasedOp>(op)) return;
      if (!llvm::all_of(op->getResultTypes(), isSpecOnly)) return;
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
        if (!specCallee(table->lookup<mlir::func::FuncOp>(call.getCallee())))
          return;
      spec.push_back(op);
    });
    // A store into a spec-only field's buffer writes what nothing reads.
    // The store that empties an element moved out of a buffer of boxes
    // stays: the program may read the element's length (ADR 0048,
    // section 6).
    f.walk([&](StoreOp store) {
      if (isSpecBuffer(store.getBuffer().getType()))
        spec.push_back(store);
    });
    // A spec-only field's view, from a cast to a buffer of records (ADR
    // 0116, step 1), lays nothing over the bytes.
    f.walk([&](ViewOp view) {
      if (isSpecBuffer(view.getType()))
        spec.push_back(view);
    });
    // Uses come after definitions, so the last is replaced first.
    for (mlir::Operation *op : llvm::reverse(spec)) {
      OpBuilder b(op);
      for (Value r : op->getResults())
        r.replaceAllUsesWith(make<ErasedOp>(b, op->getLoc(), r.getType()));
      op->erase();
    }
  }
  // Whatever only fed a contract is now unused. Erase it, innermost and
  // last first, until nothing changes.
  for (bool changed = true; changed;) {
    changed = false;
    // A set: an unused spec call may be dead both ways below, and must
    // be erased once.
    llvm::SetVector<mlir::Operation *> dead;
    llvm::SmallVector<mlir::Operation *> deadRegions;
    module.walk<mlir::WalkOrder::PostOrder>([&](mlir::Operation *op) {
      if (isDead(op))
        dead.insert(op);
      // A spec function is pure, so an unused call to one, such as one
      // that only a contract read, is dead too.
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
        if (call->use_empty() && call.getNumResults() > 0)
          if (auto f = table->lookup<mlir::func::FuncOp>(call.getCallee()))
            if (f->hasAttr(PiaDialect::getSpecAttrName()))
              dead.insert(op);
      // An unused region op, such as the `scf.if` of a `match` in a
      // contract, is dead when all it holds is: its nested spec calls
      // still have uses, inside it, so the loop above never reaches them.
      if (op->getNumRegions() > 0 && op->getNumResults() > 0 &&
          op->use_empty() && !op->hasTrait<mlir::OpTrait::IsTerminator>() &&
          !mlir::isa<mlir::func::FuncOp>(op)) {
        bool pure = true;
        op->walk([&](mlir::Operation *in) {
          if (in == op || in->hasTrait<mlir::OpTrait::IsTerminator>() ||
              in->getNumRegions() > 0)
            return mlir::WalkResult::advance();
          if (mlir::isa<contract::ContractDialect>(in->getDialect()) ||
              mlir::isa<LoadOp, ErasedOp>(in) || mlir::isMemoryEffectFree(in))
            return mlir::WalkResult::advance();
          if (auto call = mlir::dyn_cast<mlir::func::CallOp>(in))
            if (auto f = table->lookup<mlir::func::FuncOp>(call.getCallee()))
              if (f->hasAttr(PiaDialect::getSpecAttrName()))
                return mlir::WalkResult::advance();
          pure = false;
          return mlir::WalkResult::interrupt();
        });
        if (pure)
          deadRegions.push_back(op);
      }
    });
    // The walk is post-order, so a dead region op, such as a quantifier,
    // comes after the dead ops in its body and is erased before them.
    // Erasing it frees them, so they leave `dead` with it and are never
    // read again (#1177).
    llvm::SmallPtrSet<mlir::Operation *, 16> gone;
    for (mlir::Operation *op : llvm::reverse(dead)) {
      if (gone.contains(op) || !op->use_empty())
        continue;
      if (op->getNumRegions() > 0)
        op->walk([&](mlir::Operation *in) { gone.insert(in); });
      op->erase();
      changed = true;
    }
    // A dead region op goes once nothing inside it is about to be erased,
    // outermost first, so no op is erased twice.
    if (changed) continue;
    for (mlir::Operation *op : deadRegions) {
      bool outermost = llvm::none_of(deadRegions, [&](mlir::Operation *o) {
        return o != op && o->isProperAncestor(op);
      });
      if (!outermost || !op->use_empty()) continue;
      op->erase();
      changed = true;
    }
  }
  // A cost counter adds each callee's bound (ADR 0062), which may call a
  // spec function, as `Pia.Math.Log.bits (len xs)` does. The counter is
  // carried through loops, so it is not contract-only and outlives the
  // erasure above. Nothing in code reads it, and code calls a spec
  // function nowhere else, so what is left of such a call is 0, or nothing
  // where it is no integer, such as what an `if` in a bound tests, and LLVM
  // removes the counter.
  llvm::SmallVector<mlir::func::CallOp> counted;
  module.walk([&](mlir::func::CallOp call) {
    auto in = call->getParentOfType<mlir::func::FuncOp>();
    if (in && (in->hasAttr(PiaDialect::getLemmaAttrName()) ||
               in->hasAttr(PiaDialect::getSpecAttrName()) ||
               in->hasAttr(PiaDialect::getAxiomAttrName())))
      return;
    auto f = table->lookup<mlir::func::FuncOp>(call.getCallee());
    if (f && f->hasAttr(PiaDialect::getSpecAttrName()) &&
        call->getNumResults() > 0)
      counted.push_back(call);
  });
  for (mlir::func::CallOp call : counted) {
    OpBuilder b(call);
    for (Value r : call->getResults()) {
      Value none;
      if (mlir::isa<IntType>(r.getType()))
        none = make<ConstantOp>(
            b, call.getLoc(), r.getType(),
            b.getIntegerAttr(b.getIntegerType(128), llvm::APInt(128, 0)));
      else if (r.getType().isInteger(1))
        none = make<mlir::arith::ConstantIntOp>(b, call.getLoc(), 0, 1);
      else
        none = make<ErasedOp>(b, call.getLoc(), r.getType());
      r.replaceAllUsesWith(none);
    }
    call.erase();
  }
  for (auto f : llvm::make_early_inc_range(module.getOps<mlir::func::FuncOp>()))
    if (f->hasAttr(PiaDialect::getLemmaAttrName()) ||
        f->hasAttr(PiaDialect::getSpecAttrName()) ||
        f->hasAttr(PiaDialect::getAxiomAttrName()))
      f.erase();
  // What is left is the code the proofs were about. A generator's body
  // becomes the steps that run it (#77); a failure is reported, and leaves
  // an op that nothing lowers.
  (void)transforms::splitGenerators(module);
  transforms::settlePerThread(module);
  markStackSources(module);
  placeSecretMarks(module);
  fenceEscapingProducts(module);
}

// The heap's lease, `pia$l$heap` (BoxGiveLowering), defined before the
// conversion when anything boxes through it: `give` is `malloc`, whose
// blocks are aligned for every field a box holds, and `take` is `free`.
static void addHeldLease(mlir::ModuleOp module);

static void addHeapLease(mlir::ModuleOp module) {
  addHeldLease(module);
  bool used = false;
  module.walk([&](BoxGiveOp g) { used |= g.getLease() == kHeapLease; });
  if (!used || module.lookupSymbol(kHeapLease))
    return;
  mlir::MLIRContext *ctx = module.getContext();
  OpBuilder b(ctx);
  Location loc = module.getLoc();
  auto ptr = mlir::LLVM::LLVMPointerType::get(ctx);
  auto i64 = b.getI64Type();
  auto none = mlir::LLVM::LLVMVoidType::get(ctx);
  b.setInsertionPointToEnd(module.getBody());
  auto declare = [&](llvm::StringRef name, mlir::LLVM::LLVMFunctionType t) {
    if (!module.lookupSymbol(name))
      make<mlir::LLVM::LLVMFuncOp>(b, loc, name, t);
  };
  declare("malloc", mlir::LLVM::LLVMFunctionType::get(ptr, {i64}));
  declare("free", mlir::LLVM::LLVMFunctionType::get(none, {ptr}));
  auto define = [&](llvm::StringRef name, mlir::LLVM::LLVMFunctionType t) {
    mlir::OpBuilder::InsertionGuard guard(b);
    auto f = make<mlir::LLVM::LLVMFuncOp>(b, loc, name, t,
                                          mlir::LLVM::Linkage::LinkonceODR);
    mlir::Block *body = f.addEntryBlock(b);
    b.setInsertionPointToStart(body);
    return body;
  };
  std::string give = (kHeapLease + "$give").str();
  std::string take = (kHeapLease + "$take").str();
  {
    mlir::Block *body =
        define(give, mlir::LLVM::LLVMFunctionType::get(ptr, {ptr, i64, i64}));
    OpBuilder in = OpBuilder::atBlockBegin(body);
    auto call = make<mlir::LLVM::CallOp>(
        in, loc, mlir::LLVM::LLVMFunctionType::get(ptr, {i64}),
        mlir::FlatSymbolRefAttr::get(in.getStringAttr("malloc")),
        mlir::ValueRange{body->getArgument(1)});
    make<mlir::LLVM::ReturnOp>(in, loc, call.getResult());
  }
  {
    mlir::Block *body =
        define(take, mlir::LLVM::LLVMFunctionType::get(none, {ptr, ptr}));
    OpBuilder in = OpBuilder::atBlockBegin(body);
    make<mlir::LLVM::CallOp>(
        in, loc, mlir::LLVM::LLVMFunctionType::get(none, {ptr}),
        mlir::FlatSymbolRefAttr::get(in.getStringAttr("free")),
        mlir::ValueRange{body->getArgument(1)});
    make<mlir::LLVM::ReturnOp>(in, loc, mlir::ValueRange{});
  }
  auto type = mlir::LLVM::LLVMStructType::getLiteral(ctx, {ptr, ptr});
  auto g = make<mlir::LLVM::GlobalOp>(b, loc, type, /*isConstant=*/true,
                                      mlir::LLVM::Linkage::LinkonceODR,
                                      kHeapLease, mlir::Attribute());
  OpBuilder in =
      OpBuilder::atBlockBegin(b.createBlock(&g.getInitializerRegion()));
  Value v = make<mlir::LLVM::UndefOp>(in, loc, type);
  v = make<mlir::LLVM::InsertValueOp>(
      in, loc, v, make<mlir::LLVM::AddressOfOp>(in, loc, ptr, give),
      llvm::ArrayRef<int64_t>{0});
  v = make<mlir::LLVM::InsertValueOp>(
      in, loc, v, make<mlir::LLVM::AddressOfOp>(in, loc, ptr, take),
      llvm::ArrayRef<int64_t>{1});
  make<mlir::LLVM::ReturnOp>(in, loc, v);
}

// The lease of a box made in a shared allocator, `pia$l$held`: the
// `box_in` beside the box gives its block back, so `take` does nothing,
// and nothing gives through it.
static void addHeldLease(mlir::ModuleOp module) {
  bool used = false;
  module.walk([&](BoxPackOp p) { used |= p.getLease() == kHeldLease; });
  if (!used || module.lookupSymbol(kHeldLease))
    return;
  mlir::MLIRContext *ctx = module.getContext();
  OpBuilder b(ctx);
  Location loc = module.getLoc();
  auto ptr = mlir::LLVM::LLVMPointerType::get(ctx);
  auto i64 = b.getI64Type();
  auto none = mlir::LLVM::LLVMVoidType::get(ctx);
  b.setInsertionPointToEnd(module.getBody());
  std::string give = (kHeldLease + "$give").str();
  std::string take = (kHeldLease + "$take").str();
  auto define = [&](llvm::StringRef name, mlir::LLVM::LLVMFunctionType t) {
    mlir::OpBuilder::InsertionGuard guard(b);
    auto f = make<mlir::LLVM::LLVMFuncOp>(b, loc, name, t,
                                          mlir::LLVM::Linkage::LinkonceODR);
    mlir::Block *body = f.addEntryBlock(b);
    b.setInsertionPointToStart(body);
    return body;
  };
  {
    mlir::Block *body =
        define(give, mlir::LLVM::LLVMFunctionType::get(ptr, {ptr, i64, i64}));
    OpBuilder in = OpBuilder::atBlockBegin(body);
    Value null = make<mlir::LLVM::ZeroOp>(in, loc, ptr);
    make<mlir::LLVM::ReturnOp>(in, loc, null);
  }
  {
    mlir::Block *body =
        define(take, mlir::LLVM::LLVMFunctionType::get(none, {ptr, ptr}));
    OpBuilder in = OpBuilder::atBlockBegin(body);
    make<mlir::LLVM::ReturnOp>(in, loc, mlir::ValueRange{});
  }
  auto type = mlir::LLVM::LLVMStructType::getLiteral(ctx, {ptr, ptr});
  auto g = make<mlir::LLVM::GlobalOp>(b, loc, type, /*isConstant=*/true,
                                      mlir::LLVM::Linkage::LinkonceODR,
                                      kHeldLease, mlir::Attribute());
  OpBuilder in =
      OpBuilder::atBlockBegin(b.createBlock(&g.getInitializerRegion()));
  Value v = make<mlir::LLVM::UndefOp>(in, loc, type);
  v = make<mlir::LLVM::InsertValueOp>(
      in, loc, v, make<mlir::LLVM::AddressOfOp>(in, loc, ptr, give),
      llvm::ArrayRef<int64_t>{0});
  v = make<mlir::LLVM::InsertValueOp>(
      in, loc, v, make<mlir::LLVM::AddressOfOp>(in, loc, ptr, take),
      llvm::ArrayRef<int64_t>{1});
  make<mlir::LLVM::ReturnOp>(in, loc, v);
}

// The entries of each box descriptor (ADR 0046, the cache-line amendment):
// for each requirement, a function that takes the object's address and
// the requirement's other arguments, loads the object's fields from their
// offsets, and calls the type's thunk, the Pia function that calls the
// requirement on a value. Named `<descriptor>$<k>`.
static LogicalResult addBoxEntries(mlir::ModuleOp module) {
  OpBuilder b(module.getContext());
  auto ptr = mlir::LLVM::LLVMPointerType::get(module.getContext());
  llvm::SmallVector<mlir::LLVM::GlobalOp> descriptors;
  for (auto g : module.getOps<mlir::LLVM::GlobalOp>())
    if (g->hasAttr("pia.box_thunks"))
      descriptors.push_back(g);
  // The drop entry that does nothing, wherever a box is. The conversion
  // has run, so a box is a descriptor or an empty control block naming it:
  // a module that takes boxes but widens nothing has only the latter
  // (#1372).
  bool boxes = !descriptors.empty();
  module.walk([&](mlir::LLVM::AddressOfOp op) {
    if (op.getGlobalName() == kBoxNoDrop)
      boxes = true;
  });
  // An LLVM function from the start, so that the empty control blocks,
  // made during the conversion, can name it; one across a program, like
  // them.
  if (boxes && !module.lookupSymbol(kBoxNoDrop)) {
    b.setInsertionPointToEnd(module.getBody());
    auto fnType = mlir::LLVM::LLVMFunctionType::get(
        mlir::LLVM::LLVMVoidType::get(module.getContext()), {ptr});
    auto none =
        make<mlir::LLVM::LLVMFuncOp>(b, module.getLoc(), kBoxNoDrop, fnType,
                                     mlir::LLVM::Linkage::LinkonceODR);
    b.setInsertionPointToStart(none.addEntryBlock(b));
    make<mlir::LLVM::ReturnOp>(b, module.getLoc(), mlir::ValueRange{});
  }
  for (mlir::LLVM::GlobalOp g : descriptors) {
    auto thunks = g->getAttrOfType<mlir::ArrayAttr>("pia.box_thunks");
    auto leaves = g->getAttrOfType<mlir::ArrayAttr>("pia.box_leaves");
    auto offsets = g->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.box_offsets");
    Location loc = g.getLoc();
    // The requirements' entries, numbered from 0, then the drop's.
    llvm::SmallVector<std::pair<std::string, llvm::StringRef>> entries;
    for (auto [k, t] : llvm::enumerate(thunks))
      entries.emplace_back(std::to_string(k),
                           mlir::cast<mlir::StringAttr>(t).getValue());
    if (auto drop = g->getAttrOfType<mlir::StringAttr>("pia.box_drop"))
      entries.emplace_back("drop", drop.getValue());
    // An object out of line is at the address its box's inline storage
    // holds; dropping it also gives its block back through the lease.
    // One that holds a secret is overwritten first, and its entries clear
    // what they loaded, as any function that holds one does.
    bool outline = g->hasAttr("pia.box_outline");
    bool secret = g->hasAttr("pia.box_secret");
    int64_t size = g->getAttrOfType<mlir::IntegerAttr>("pia.box_size").getInt();
    if (outline && !g->hasAttr("pia.box_drop")) {
      b.setInsertionPointToEnd(module.getBody());
      auto entry =
          make<mlir::func::FuncOp>(b, loc, (g.getSymName() + "$drop").str(),
                                   b.getFunctionType({ptr}, {}));
      entry.setPrivate();
      mlir::Block *body = entry.addEntryBlock();
      b.setInsertionPointToStart(body);
      Value at = body->getArgument(0);
      Value block = make<mlir::LLVM::LoadOp>(b, loc, ptr, at);
      if (secret)
        eraseBytes(b, loc, block, size);
      giveBack(b, loc, bytesAfter(b, loc, at, -kBoxObject), block);
      make<mlir::func::ReturnOp>(b, loc, mlir::ValueRange{});
      // The descriptor's drop entry is now this one (defineBoxDescriptors).
      g->setAttr("pia.box_drop", b.getStringAttr(kBoxNoDrop));
    }
    for (const auto &[k, name] : entries) {
      auto thunk = module.lookupSymbol<mlir::func::FuncOp>(name);
      if (!thunk)
        return g.emitError() << "the box's thunk '" << name << "' is missing";
      mlir::FunctionType ft = thunk.getFunctionType();
      unsigned n = leaves.size();
      bool same = ft.getNumInputs() >= n;
      for (unsigned i = 0; same && i < n; ++i)
        same =
            ft.getInput(i) == mlir::cast<mlir::TypeAttr>(leaves[i]).getValue();
      if (!same)
        return g.emitError() << "the box's thunk '" << name
                             << "' does not take the object's fields";
      // An array the thunk returned now goes into a buffer its caller
      // passes after its own arguments (arrayResultsToBuffers): `arrays`
      // holds where each was among its results.
      llvm::ArrayRef<int64_t> arrays;
      if (auto a = thunk->getAttrOfType<mlir::DenseI64ArrayAttr>(
              "pia.array_results"))
        arrays = a.asArrayRef();
      unsigned results = ft.getNumResults() + arrays.size();
      llvm::SmallVector<Type> inputs{ptr};
      // A buffer comes as boxEntryArgs passes it: its address, and a
      // slice's length after it.
      llvm::ArrayRef<Type> passed =
          ft.getInputs().drop_front(n).drop_back(arrays.size());
      for (Type a : passed) {
        auto m = mlir::dyn_cast<mlir::MemRefType>(a);
        inputs.push_back(m ? Type(ptr) : a);
        if (m && m.isDynamicDim(0))
          inputs.push_back(b.getI64Type());
      }
      // A thunk whose receiver is `inout`, a view's `step`, gives the
      // object's fields back after its own results: the entry stores them
      // where it loaded them, in the box's line (ADR 0105, views as
      // boxes).
      bool inout = thunk->hasAttr("pia.box_inout");
      if (inout && results < n)
        return g.emitError()
               << "the box's thunk '" << name
               << "' does not give the object's fields back: " << "it gives "
               << results << " values for " << n << " fields";
      // The first field among the results, and so the number of the
      // thunk's own.
      unsigned firstField = inout ? results - n : results;
      // An array among the object's fields goes back into the buffer it
      // was loaded from (for a field lent to the box, the container's
      // own, which the thunk only reads); one among the thunk's own
      // results has no place in an entry yet.
      for (int64_t r : arrays)
        if (static_cast<unsigned>(r) < firstField)
          return g.emitError() << "the box's thunk '" << name
                               << "' returns an array, which a call through "
                               << "a box cannot return yet";
      llvm::ArrayRef<Type> own = ft.getResults();
      if (inout)
        own = own.drop_back(n - arrays.size());
      b.setInsertionPointToEnd(module.getBody());
      auto entry =
          make<mlir::func::FuncOp>(b, loc, (g.getSymName() + "$" + k).str(),
                                   b.getFunctionType(inputs, own));
      entry.setPrivate();
      if (secret)
        entry->setAttr("pia.holds_secret", b.getUnitAttr());
      mlir::Block *body = entry.addEntryBlock();
      b.setInsertionPointToStart(body);
      Value at = body->getArgument(0);
      Value base =
          outline ? Value(make<mlir::LLVM::LoadOp>(b, loc, ptr, at)) : at;
      llvm::SmallVector<Value> callArgs;
      for (unsigned i = 0; i < n; ++i)
        callArgs.push_back(loadBoxLeaf(
            b, loc, mlir::cast<mlir::TypeAttr>(leaves[i]).getValue(),
            bytesAfter(b, loc, base, offsets[i])));
      unsigned arg = 1;
      for (Type a : passed) {
        Value v = body->getArgument(arg++);
        if (auto m = mlir::dyn_cast<mlir::MemRefType>(a)) {
          Value len = m.isDynamicDim(0)
                          ? Value(body->getArgument(arg++))
                          : Value(make<mlir::LLVM::ConstantOp>(
                                b, loc, b.getI64Type(),
                                b.getI64IntegerAttr(m.getDimSize(0))));
          v = sliceFromPtr(b, loc, m, v, len);
        }
        callArgs.push_back(v);
      }
      // Each array field's buffer is the one it was loaded from; the
      // thunk's copy into it leaves it where the box has it.
      llvm::SmallVector<bool> inPlace(n, false);
      for (int64_t r : arrays) {
        unsigned i = r - firstField;
        inPlace[i] = true;
        callArgs.push_back(callArgs[i]);
      }
      auto call = make<mlir::func::CallOp>(b, loc, thunk, callArgs);
      // The concept's stack bound is on what the box's call reaches, the
      // entry, whose frame the thunk's own bound leaves out.
      for (llvm::StringRef a : {"pia.stack_limit", "pia.stack_where"})
        if (mlir::Attribute bound = thunk->getAttr(a))
          entry->setAttr(a, bound);
      if (outline && secret && k == "drop")
        eraseBytes(b, loc, base, size);
      if (outline && k == "drop")
        giveBack(b, loc, bytesAfter(b, loc, at, -kBoxObject), base);
      mlir::ValueRange back = call.getResults();
      if (inout) {
        unsigned returned = n - arrays.size();
        mlir::ValueRange fields = back.take_back(returned);
        unsigned next = 0;
        for (unsigned i = 0; i < n; ++i)
          if (!inPlace[i])
            storeBoxLeaf(b, loc, fields[next++],
                         bytesAfter(b, loc, base, offsets[i]));
        back = back.drop_back(returned);
      }
      make<mlir::func::ReturnOp>(b, loc, back);
    }
  }
  return mlir::success();
}

void defineBoxDescriptors(mlir::ModuleOp module) {
  mlir::MLIRContext *ctx = module.getContext();
  OpBuilder b(ctx);
  auto ptr = mlir::LLVM::LLVMPointerType::get(ctx);
  auto i64 = b.getI64Type();
  for (auto g : module.getOps<mlir::LLVM::GlobalOp>()) {
    auto thunks = g->getAttrOfType<mlir::ArrayAttr>("pia.box_thunks");
    if (!thunks)
      continue;
    Location loc = g.getLoc();
    mlir::Block *init = b.createBlock(&g.getInitializerRegion());
    b.setInsertionPointToStart(init);
    Value v = make<mlir::LLVM::UndefOp>(b, loc, g.getType());
    auto word = [&](llvm::StringRef attr) -> Value {
      return make<mlir::LLVM::ConstantOp>(
          b, loc, i64,
          b.getI64IntegerAttr(
              g->getAttrOfType<mlir::IntegerAttr>(attr).getInt()));
    };
    v = make<mlir::LLVM::InsertValueOp>(b, loc, v, word("pia.box_size"),
                                        llvm::ArrayRef<int64_t>{0});
    v = make<mlir::LLVM::InsertValueOp>(b, loc, v, word("pia.box_align"),
                                        llvm::ArrayRef<int64_t>{1});
    std::string drop = g->hasAttr("pia.box_drop")
                           ? (g.getSymName() + "$drop").str()
                           : kBoxNoDrop.str();
    v = make<mlir::LLVM::InsertValueOp>(
        b, loc, v, make<mlir::LLVM::AddressOfOp>(b, loc, ptr, drop),
        llvm::ArrayRef<int64_t>{2});
    for (size_t k = 0; k < thunks.size(); ++k) {
      Value f = make<mlir::LLVM::AddressOfOp>(
          b, loc, ptr, (g.getSymName() + "$" + llvm::Twine(k)).str());
      v = make<mlir::LLVM::InsertValueOp>(
          b, loc, v, f, llvm::ArrayRef<int64_t>{static_cast<int64_t>(3 + k)});
    }
    make<mlir::LLVM::ReturnOp>(b, loc, v);
    // One per type and concept across a program, so that `take` in any
    // module recognises a box packed in another by its address.
    g.setLinkage(mlir::LLVM::Linkage::LinkonceODR);
    for (llvm::StringRef a :
         {"pia.box_thunks", "pia.box_leaves", "pia.box_offsets", "pia.box_size",
          "pia.box_align", "pia.box_drop", "pia.box_outline", "pia.box_secret"})
      g->removeAttr(a);
  }
}

// `pia.foreign "pia$par$gather"(%x)`, marked `pia.gather`: the slice of
// every iteration's argument to a collective (ADR 0086). It becomes a
// call of a private declaration per element type, so that the type
// conversion gives it a memref, and the phase split finds it by name.
static LogicalResult declareGathers(mlir::ModuleOp module) {
  llvm::SmallVector<ForeignOp> gathers;
  module.walk([&](ForeignOp op) {
    if (op->hasAttr("pia.gather"))
      gathers.push_back(op);
  });
  std::map<std::string, std::string> names;
  for (ForeignOp op : gathers) {
    if (op.getNumResults() != 1 || op.getArgs().size() != 1)
      return op.emitError("internal error: a gather takes one value and "
                          "makes one slice");
    mlir::FunctionType ft = mlir::FunctionType::get(
        module.getContext(), op.getArgs().getTypes(), op.getResultTypes());
    std::string key;
    llvm::raw_string_ostream os(key);
    os << ft;
    auto [it, fresh] = names.try_emplace(key, kGatherPrefix.str() +
                                                  std::to_string(names.size()));
    if (fresh) {
      mlir::OpBuilder b = mlir::OpBuilder::atBlockEnd(module.getBody());
      auto decl = make<mlir::func::FuncOp>(b, op.getLoc(), it->second, ft);
      decl.setPrivate();
    }
    mlir::OpBuilder b(op);
    auto call = make<mlir::func::CallOp>(b, op.getLoc(), it->second,
                                         op.getResultTypes(), op.getArgs());
    op.getResult(0).replaceAllUsesWith(call.getResult(0));
    op.erase();
  }
  return mlir::success();
}

// A `spread` (ADR 0060) reaches codegen as an `scf.for` marked
// `pia.spread`, so that the verifier sees an ordinary loop. Its iterations
// own disjoint cells, which the verifier proved, so here it becomes an
// `scf.parallel`, whose parts the workers run (Spreads.h).
// A spread with collectives (ADR 0086) is split into phases first, each
// an `scf.parallel` of its own.
static LogicalResult lowerSpreads(mlir::ModuleOp module) {
  llvm::SmallVector<mlir::scf::ForOp> spreads;
  module.walk([&](mlir::scf::ForOp f) {
    if (f->hasAttr("pia.spread"))
      spreads.push_back(f);
  });
  for (mlir::scf::ForOp f : spreads) {
    if (f->hasAttr("pia.collectives")) {
      if (mlir::failed(splitIntoPhases(f)))
        return mlir::failure();
      continue;
    }
    mlir::OpBuilder b(f);
    auto par = make<mlir::scf::ParallelOp>(
        b, f.getLoc(), mlir::ValueRange{f.getLowerBound()},
        mlir::ValueRange{f.getUpperBound()}, mlir::ValueRange{f.getStep()});
    mlir::Block *src = f.getBody();
    mlir::Block *dst = par.getBody();
    // The index keeps its name for the debugger (nameSpreads).
    par.getInductionVars()[0].setLoc(src->getArgument(0).getLoc());
    src->getArgument(0).replaceAllUsesWith(par.getInductionVars()[0]);
    dst->getOperations().splice(mlir::Block::iterator(dst->getTerminator()),
                                src->getOperations(), src->begin(),
                                std::prev(src->end()));
    f.erase();
  }
  eraseCollectiveDeclarations(module);
  return mlir::success();
}

LogicalResult lowerToCore(mlir::ModuleOp module) {
  mlir::MLIRContext *ctx = module.getContext();
  loadDialects(*ctx);

  // An array result becomes an output buffer its caller makes.
  if (mlir::failed(arrayResultsToBuffers(module)))
    return mlir::failure();
  // An array a loop carries does not share the storage its steps clear.
  giveCarriedArraysStorage(module);

  // A buffer whose elements are slices becomes a buffer of addresses and
  // one of lengths (ADR 0048, section 4).
  if (mlir::failed(splitSliceBuffers(module)))
    return mlir::failure();

  // Signedness is a property of pia types that iN loses, and the C entry
  // points need it, so record it on the signature first.
  module.walk([&](mlir::func::FuncOp f) {
    mlir::FunctionType ft = f.getFunctionType();
    for (unsigned i = 0; i < ft.getNumInputs(); ++i)
      if (auto t = mlir::dyn_cast<IntType>(ft.getInput(i)); t && t.isSigned())
        f.setArgAttr(i, kSigned, mlir::UnitAttr::get(ctx));
    for (unsigned i = 0; i < ft.getNumResults(); ++i)
      if (auto t = mlir::dyn_cast<IntType>(ft.getResult(i)); t && t.isSigned())
        f.setResultAttr(i, kSigned, mlir::UnitAttr::get(ctx));
  });

  CoreTypes types;
  // Recursive values' layouts (ADR 0047), from the datatypes, which make
  // no code themselves.
  types.addDatatypes(module);
  for (auto d : llvm::make_early_inc_range(module.getOps<DatatypeOp>()))
    d.erase();
  // The gathered slices of collectives (ADR 0086) are not C calls: each
  // becomes a call of a declaration with Pia types, which the phase split
  // replaces with a buffer of the spread's count.
  if (mlir::failed(declareGathers(module)))
    return mlir::failure();
  // Foreign functions (#55): each C symbol a `pia.foreign` calls gets a
  // private declaration with C types, marked `pia.c`. A Pia declaration
  // with the same name as its symbol is renamed out of the way.
  {
    llvm::SmallVector<ForeignOp> foreign;
    module.walk([&](ForeignOp op) { foreign.push_back(op); });
    if (llvm::any_of(foreign,
                     [](ForeignOp op) { return !stringLists(op).empty(); }))
      addStringHelpers(module);
    if (llvm::any_of(foreign,
                     [](ForeignOp op) { return op->hasAttr("pia.serial"); }))
      for (llvm::StringRef routine : {kSerialEnter, kSerialLeave}) {
        OpBuilder b(ctx);
        b.setInsertionPointToEnd(module.getBody());
        make<mlir::LLVM::LLVMFuncOp>(
            b, module.getLoc(), routine,
            mlir::LLVM::LLVMFunctionType::get(
                mlir::LLVM::LLVMVoidType::get(ctx), {}));
      }
    if (module.walk([](StateLockOp) { return mlir::WalkResult::interrupt(); })
            .wasInterrupted())
      for (llvm::StringRef routine : {kStateTake, kStateGive}) {
        OpBuilder b(ctx);
        b.setInsertionPointToEnd(module.getBody());
        make<mlir::LLVM::LLVMFuncOp>(
            b, module.getLoc(), routine,
            mlir::LLVM::LLVMFunctionType::get(
                mlir::LLVM::LLVMVoidType::get(ctx),
                {mlir::LLVM::LLVMPointerType::get(ctx)}));
      }
    // What the declarations of a C symbol say together. They agree on its
    // named parameters if it is variadic (ADR 0051), and on @deref.
    struct Symbol {
      ForeignOp first;
      std::optional<int64_t> named;
      bool deref;
      CSignature sig;
    };
    llvm::MapVector<mlir::StringAttr, Symbol> symbols;
    bool disagree = false;
    for (ForeignOp op : foreign) {
      llvm::StringRef sym = op.getSymbol();
      std::optional<int64_t> named;
      if (auto v = op->getAttrOfType<mlir::IntegerAttr>("pia.variadic"))
        named = v.getInt();
      bool deref = op->hasAttr("pia.deref");
      CSignature sig = signatureInC(op, types);
      auto [it, fresh] = symbols.try_emplace(op.getSymbolAttr(),
                                             Symbol{op, named, deref, sig});
      Symbol &all = it->second;
      if (!fresh) {
        if (all.named != named)
          return op.emitError()
                 << "the C symbol '" << sym
                 << "' is declared both with and without @variadic, or with "
                    "different numbers of named parameters";
        if (all.deref != deref)
          return op.emitError() << "the C symbol '" << sym
                                << "' is declared both with and without @deref";
        auto declares = [&](ForeignOp call) {
          llvm::StringRef name =
              call->getParentOfType<mlir::func::FuncOp>().getSymName();
          name.consume_front(kRenamed);
          return name;
        };
        std::string why =
            mergeInC(all.sig, sig, named, declares(all.first), declares(op));
        if (!why.empty()) {
          op.emitError() << "the C symbol '" << sym
                         << "' is declared twice, with types that C passes "
                            "differently: "
                         << why;
          disagree = true;
        }
        continue;
      }
      if (auto own = module.lookupSymbol<mlir::func::FuncOp>(sym);
          own && !own->hasAttr("pia.c")) {
        if (!own->hasAttr("pia.extern"))
          return own.emitError() << "the C symbol '" << sym
                                 << "' is also the name of a Pia function";
        std::string renamed = cat(kRenamed.str(), sym.str());
        if (mlir::failed(mlir::SymbolTable::replaceAllSymbolUses(
                own, mlir::StringAttr::get(ctx, renamed), module)))
          return mlir::failure();
        own.setSymName(renamed);
      }
    }
    if (disagree)
      return mlir::failure();
    // The types each symbol is declared with, of its named arguments.
    llvm::DenseMap<mlir::StringAttr, mlir::FunctionType> declared;
    for (auto &[name, all] : symbols) {
      OpBuilder b(ctx);
      b.setInsertionPointToEnd(module.getBody());
      llvm::SmallVector<CValue> &args = all.sig.args;
      std::optional<CValue> &result = all.sig.result;
      if (all.named)
        args.resize(*all.named);
      llvm::SmallVector<Type> in, out;
      for (CValue &a : args) {
        // Each call extends the argument its own way, to an int.
        if (a.mixed)
          a = {b.getI32Type(), std::nullopt};
        in.push_back(a.type);
      }
      if (result) {
        if (result->mixed)
          result->ext.reset();
        out.push_back(result->type);
      }
      auto type = b.getFunctionType(in, out);
      declared[name] = type;
      auto finish = [&](auto decl) {
        decl->setAttr("pia.c", b.getUnitAttr());
        for (auto [i, a] : llvm::enumerate(args))
          if (a.ext)
            decl.setArgAttr(i, *a.ext, b.getUnitAttr());
        if (result && result->ext)
          decl.setResultAttr(0, *result->ext, b.getUnitAttr());
      };
      Location loc = all.first.getLoc();
      // A C variadic function is an llvm.func with `...`, because
      // func.func cannot say so, and the calling convention differs:
      // Apple arm64 passes the variadic arguments on the stack, and
      // x86_64 System V counts vector registers in %al.
      // A @deref function is an llvm.func too, since its call loads the
      // result through the pointer.
      if (all.named || all.deref) {
        finish(make<mlir::LLVM::LLVMFuncOp>(
            b, loc, name.getValue(),
            mlir::LLVM::LLVMFunctionType::get(
                out.empty() ? Type(mlir::LLVM::LLVMVoidType::get(ctx))
                            : out.front(),
                in, /*isVarArg=*/all.named.has_value())));
        continue;
      }
      auto decl = make<mlir::func::FuncOp>(b, loc, name.getValue(), type);
      decl.setPrivate();
      finish(decl);
    }
    for (ForeignOp op : foreign) {
      mlir::FunctionType type = declared[op.getSymbolAttr()];
      CSignature sig = signatureInC(op, types);
      llvm::SmallVector<Type> in, out;
      for (const CValue &a :
           llvm::ArrayRef(sig.args).take_front(type.getNumInputs()))
        in.push_back(a.type);
      if (sig.result)
        out.push_back(sig.result->type);
      if (mlir::FunctionType::get(ctx, in, out) != type)
        op->setAttr(kDeclaredType, mlir::TypeAttr::get(type));
    }
    // What each C function is trusted to use of the stack (ADR 0119): the
    // most any declaration of it says.
    for (ForeignOp op : foreign)
      if (auto n = op->getAttrOfType<mlir::IntegerAttr>("pia.stack_extern")) {
        mlir::Operation *decl = module.lookupSymbol(op.getSymbol());
        auto old = decl->getAttrOfType<mlir::IntegerAttr>("pia.stack_extern");
        if (!old || old.getInt() < n.getInt())
          decl->setAttr("pia.stack_extern", n);
      }
    // The trust marks are for the verifier and --trust-report only.
    module.walk([](mlir::Operation *op) {
      op->removeAttr("pia.extern");
      op->removeAttr("pia.unsafe");
      op->removeAttr("pia.trusted_references");
    });
  }
  mlir::ConversionTarget target(*ctx);
  target.addLegalDialect<mlir::arith::ArithDialect, mlir::cf::ControlFlowDialect,
                         mlir::index::IndexDialect, mlir::LLVM::LLVMDialect,
                         mlir::memref::MemRefDialect>();
  target.addIllegalDialect<PiaDialect, contract::ContractDialect>();
  // It stays, for DebugInfo.cpp, once its value is lowered.
  target.addDynamicallyLegalOp<DebugLocalOp>(
      [&](DebugLocalOp op) { return types.isLegal(op.getOperation()); });
  // ViewLowering's descriptor-to-memref cast, which the LLVM lowering's
  // reconcile-unrealized-casts removes.
  target.addLegalOp<mlir::UnrealizedConversionCastOp>();
  target.addDynamicallyLegalOp<mlir::func::FuncOp>([&](mlir::func::FuncOp f) {
    return types.isSignatureLegal(f.getFunctionType()) &&
           types.isLegal(&f.getBody());
  });
  target.addDynamicallyLegalOp<mlir::func::CallOp, mlir::func::ReturnOp,
                               mlir::func::ConstantOp,
                               mlir::func::CallIndirectOp>(
      [&](mlir::Operation *op) { return types.isLegal(op); });

  mlir::RewritePatternSet patterns(ctx);
  patterns.add<
      ConstantLowering, ArithLowering<AddOp, Arith::Add>,
      ArithLowering<SubOp, Arith::Sub>, ArithLowering<MulOp, Arith::Mul>,
      ArithLowering<DivOp, Arith::Div>, ArithLowering<RemOp, Arith::Rem>,
      ArithLowering<BAndOp, Arith::BAnd>, ArithLowering<BOrOp, Arith::BOr>,
      ArithLowering<BXorOp, Arith::BXor>, ArithLowering<ShlOp, Arith::Shl>,
      ArithLowering<ShrOp, Arith::Shr>, BitLowering<ClzOp>, BitLowering<CtzOp>,
      BitLowering<PopcountOp>, BitLowering<BSwapOp>, RotateLowering<RotlOp>,
      RotateLowering<RotrOp>, ConvertLowering, CmpLowering, ToIndexLowering,
      FromIndexLowering, LenLowering, LoadLowering, StoreLowering,
      SliceLowering, EmptyLowering, ErasedLowering, DebugLocalLowering,
      WidenLowering, NarrowLowering, SnapshotLowering, RegionLowering,
      CopyLowering, ViewLowering, LoanLowering, AtAddressLowering,
      AddressLowering, AbortLowering, ConstArrayLowering, StateLowering,
      EmbedLowering, ForeignLowering, RecMakeLowering, RecTagLowering,
      RecPayloadLowering, FunctionConstantLowering, CallIndirectLowering,
      ClosureEnvLowering, ClosureUnpackLowering, ClosureStoreLowering,
      ReferenceEnvLowering, StackDepthLowering, EnvReferenceLowering,
      ToOneAddressLowering, FromOneAddressLowering, BoxPackLowering,
      BoxCallLowering, BoxDropLowering, BoxHoldsLowering, BoxUnpackLowering,
      BoxEmptyLowering, BoxGiveLowering>(types, ctx);
  // Floats and integers (M11).
  patterns.add<IntToFloatLowering, FloatToIntLowering,
               BitcastLowering<ToBitsOp>, BitcastLowering<FromBitsOp>>(types,
                                                                       ctx);
  // A secret read in code (ADR 0104).
  addMarkedPatterns(types, patterns);
  // A buffer shared for a call (ADR 0120).
  patterns.add<ShareLowering>(types, ctx);
  // Atomics (ADR 0052).
  patterns.add<AtomicNewLowering, AtomicAtLowering, AtomicLoadLowering,
               AtomicStoreLowering, AtomicCasLowering, AtomicRmwLowering,
               FenceLowering, StateLockLowering, CellsLowering>(types, ctx);
  mlir::populateFunctionOpInterfaceTypeConversionPattern<mlir::func::FuncOp>(
      patterns, types);
  mlir::populateCallOpTypeConversionPattern(patterns, types);
  mlir::populateReturnOpTypeConversionPattern(patterns, types);
  mlir::scf::populateSCFStructuralTypeConversionsAndLegality(types, patterns,
                                                             target);
  readRowsInPlace(module);
  addHeapLease(module);
  if (mlir::failed(
          mlir::applyPartialConversion(module, target, std::move(patterns))))
    return mlir::failure();
  if (mlir::failed(addBoxEntries(module)))
    return mlir::failure();
  // Spreads placed on the GPU become kernels and shim calls first; the
  // rest run on all cores (ADR 0068, step 3).
  if (mlir::failed(pia::gpu::lowerPlacedSpreads(module)))
    return mlir::failure();
  if (mlir::failed(lowerSpreads(module)))
    return mlir::failure();
  // Tidy the casts and constants the conversion leaves behind.
  mlir::PassManager pm(ctx);
  pm.addPass(mlir::createCanonicalizerPass());
  pm.addPass(mlir::createCSEPass());
  return pm.run(module);
}

}  // namespace pia::codegen
