// Codegen v0 (milestone M6). docs/codegen.md describes the lowering.

#include "codegen/Codegen.h"
#include "codegen/Affine.h"
#include "codegen/ArrayResults.h"
#include "codegen/Backedges.h"
#include "codegen/BoolBytes.h"
#include "codegen/ByReference.h"
#include "codegen/DebugInfo.h"
#include "codegen/Lowerings.h"
#include "codegen/Phases.h"
#include "codegen/Raise.h"
#include "codegen/RowReads.h"
#include "codegen/SliceBuffers.h"
#include "codegen/SlimSlices.h"
#include "codegen/StackCheck.h"
#include "codegen/TailReturns.h"
#include "codegen/Vectorize.h"
#include "gpu/Place.h"

#include "cert/Certificate.h"

#include <algorithm>
#include <array>
#include <cctype>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

#include "dialect/ContractDialect.h"
#include "dialect/PiaDialect.h"
#include "mlir/Conversion/ArithToLLVM/ArithToLLVM.h"
#include "mlir/Conversion/AsyncToLLVM/AsyncToLLVM.h"
#include "mlir/Conversion/ControlFlowToLLVM/ControlFlowToLLVM.h"
#include "mlir/Conversion/FuncToLLVM/ConvertFuncToLLVMPass.h"
#include "mlir/Conversion/IndexToLLVM/IndexToLLVM.h"
#include "mlir/Conversion/MathToLLVM/MathToLLVM.h"
#include "mlir/Conversion/MemRefToLLVM/MemRefToLLVM.h"
#include "mlir/Conversion/ReconcileUnrealizedCasts/ReconcileUnrealizedCasts.h"
#include "mlir/Conversion/SCFToControlFlow/SCFToControlFlow.h"
#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/Async/IR/Async.h"
#include "mlir/Dialect/Async/Passes.h"
#include "mlir/Dialect/ControlFlow/IR/ControlFlow.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/Func/Transforms/FuncConversions.h"
#include "mlir/Dialect/Index/IR/IndexDialect.h"
#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/Dialect/MemRef/IR/MemRef.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/Dialect/SCF/Transforms/Patterns.h"
#include "mlir/Dialect/SCF/Utils/Utils.h"
#include "mlir/ExecutionEngine/OptUtils.h"
#include "mlir/IR/AttrTypeSubElements.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/BuiltinTypes.h"
#include "mlir/IR/IRMapping.h"
#include "mlir/IR/SymbolTable.h"
#include "mlir/Interfaces/SideEffectInterfaces.h"
#include "mlir/Pass/Pass.h"
#include "mlir/Pass/PassManager.h"
#include "mlir/Target/LLVMIR/Dialect/Builtin/BuiltinToLLVMIRTranslation.h"
#include "mlir/Target/LLVMIR/Dialect/LLVMIR/LLVMToLLVMIRTranslation.h"
#include "mlir/Target/LLVMIR/Export.h"
#include "mlir/Transforms/DialectConversion.h"
#include "mlir/Transforms/Passes.h"
#include "mlir/Transforms/RegionUtils.h"
#include "support/Cat.h"
#include "transforms/ScalarizeRecords.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Bitcode/BitcodeReader.h"
#include "llvm/Bitcode/BitcodeWriter.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/GlobalVariable.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Intrinsics.h"
#include "llvm/IR/LegacyPassManager.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Operator.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Linker/Linker.h"
#include "llvm/MC/MCSubtargetInfo.h"
#include "llvm/MC/TargetRegistry.h"
#include "llvm/Passes/OptimizationLevel.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/SHA256.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/TargetSelect.h"
#include "llvm/Support/raw_ostream.h"
#include "llvm/Target/TargetMachine.h"
#include "llvm/Target/TargetOptions.h"
#include "llvm/TargetParser/Host.h"
#include "llvm/TargetParser/SubtargetFeature.h"
#include "llvm/TargetParser/Triple.h"
#include "llvm/Transforms/IPO/ThinLTOBitcodeWriter.h"
#include "llvm/Transforms/Utils/Cloning.h"
#include "llvm/Transforms/Utils/Local.h"
#include "llvm/Transforms/Utils/ModuleUtils.h"

namespace pia::codegen {

// The symbol prefix of a generic type's static's instance (ADR 0120,
// section 2), which IRGen names `__pia_static_<module>$<family>_<args>_`.
constexpr llvm::StringLiteral kStaticPrefix("__pia_static_");

using llvm::APInt;
using mlir::Location;
using mlir::LogicalResult;
using mlir::OpBuilder;
using mlir::Type;
using mlir::Value;

namespace {

template <typename OpTy, typename... Args>
OpTy make(OpBuilder &b, Location loc, Args &&...args) {
#if LLVM_VERSION_MAJOR >= 21
  return OpTy::create(b, loc, std::forward<Args>(args)...);
#else
  return b.create<OpTy>(loc, std::forward<Args>(args)...);
#endif
}

//===----------------------------------------------------------------------===//
// Ranges and machine representations
//===----------------------------------------------------------------------===//

// Exact ranges are computed at a width no product of two Pia values can
// leave: both factors lie in [-2^63, 2^64 - 1].
constexpr unsigned kExact = 256;

struct Range {
  APInt lo, hi;  // kExact bits, signed
};

Range rangeOf(IntType t) {
  return {t.getLo().sextOrTrunc(kExact), t.getHi().sextOrTrunc(kExact)};
}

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

// int, real and a theory's sort: values only the verifier computes with.
bool isSpecOnly(Type t) {
  return mlir::isa<UnboundedIntType, RealType, SortType>(t);
}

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

class CoreTypes : public mlir::TypeConverter {
 public:
  // A recursive value (ADR 0047, step 3) is laid out as its variant is
  // (ADR 0030): a struct of its tag and every constructor's payload
  // fields, in order. A buffer in a payload, such as a box's slot, is its
  // memref descriptor, so a recursive occurrence is a pointer into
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
          if (f && mlir::isa<mlir::MemRefType>(f)) f = descriptorType(ctx);
          if (!f) f = mlir::IntegerType::get(ctx, 1);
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
        for (llvm::StringRef a :
             {"pia.stack_limit", "pia.stack_where", "pia.stack_source"})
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

// A fact `resolveFacts` kept (ADR 0098): codegen may tell LLVM what it
// says. Nothing else decides whether a goal was proved.
constexpr llvm::StringLiteral kFact = "pia.fact";
// A load's or store's alias scopes from a `disjoint` fact (#807), which
// resolveFacts sets and the lowering carries to LLVM in the location
// (settleAliases).
constexpr llvm::StringLiteral kAliasScopes = "pia.alias_scopes";
constexpr llvm::StringLiteral kNoAliasScopes = "pia.noalias_scopes";
// A load's or store's access groups, one for each loop around it whose
// `independent` fact was kept (#806), carried the same way.
constexpr llvm::StringLiteral kAccessGroups = "pia.access_groups";
// On a function, the fewest elements each argument's `requires` asks its
// buffer to have (#679), 0 for none.
constexpr llvm::StringLiteral kMinLength = "pia.min_len";
// The range of a range type's element, on a load of one (#680).
constexpr llvm::StringLiteral kRange = "pia.range";

// The LLVM function attribute that says the proof shows a function's own
// loops and recursion end (markEnds); markEffects reads it.
constexpr llvm::StringLiteral kEnds = "pia-ends";
// The LLVM function attribute that marks an `@abi(c)` function's C entry
// point (buildEntry), whose call to the function inlineCEntries inlines.
constexpr llvm::StringLiteral kCEntry = "pia-c-entry";
// The global that holds a module's certificate (addWitnesses).
constexpr llvm::StringLiteral kCertGlobal = "pia$cert";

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
    // An integer, or an index: half of a slice (splitSliceBuffers).
    Type elem = type.getElementType();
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
    Value storage = make<mlir::memref::AllocaOp>(rw, op.getLoc(), none);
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
      Value cell = make<mlir::memref::AllocaOp>(rw, op.getLoc(), one);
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
      storage = make<mlir::memref::AllocaOp>(rw, loc, type);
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
      Value storage = make<mlir::memref::AllocaOp>(rw, loc, none);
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
    bool outline = size > room;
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
    if (layout.size <= (words.getInt() - kBoxObjectWord) * 8) {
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
    // A call whose type the verifier proved (`holds_t`, ADR 0046's
    // 2026-11-30 amendment) is to that type's entry by name: the box's
    // descriptor is not read.
    if (auto direct = op->getAttrOfType<mlir::StringAttr>("pia.direct")) {
      llvm::SmallVector<Value> operands{bytesAfter(rw, loc, slot, kBoxObject)};
      for (Value a : args.drop_front(words))
        operands.push_back(a);
      auto call = make<mlir::func::CallOp>(rw, loc, direct.getValue(), results,
                                           operands);
      finish(call.getResults());
      return mlir::success();
    }
    Value desc = make<mlir::LLVM::LoadOp>(rw, loc, ptr, slot);
    // The size, the alignment and the drop come first.
    Value fn = make<mlir::LLVM::LoadOp>(
        rw, loc, ptr,
        bytesAfter(rw, loc, desc,
                   8 * (3 + static_cast<int64_t>(op.getEntry()))));
    llvm::SmallVector<Type> params{ptr};
    llvm::SmallVector<Value> operands{fn,
                                      bytesAfter(rw, loc, slot, kBoxObject)};
    for (Value a : args.drop_front(words)) {
      if (!boxFieldBytes(a.getType()))
        return op.emitError() << "a call through a box passes integers, "
                                 "floats and bools for now, not "
                              << a.getType();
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
    bool outline = layout.size > (words - kBoxObjectWord) * 8;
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
    // `cast b` to bools or ranged integers: the bytes may hold any bit
    // pattern, so each element is set to the type's default first.
    if (auto fill = op->getAttrOfType<mlir::IntegerAttr>("pia.fill")) {
      Location loc = op.getLoc();
      // A buffer of slices' addresses and lengths are indices.
      Type et = type.getElementType();
      Value value;
      auto row = mlir::dyn_cast<mlir::LLVM::LLVMStructType>(et);
      if (row && fill.getInt() == 0 && !op->hasAttr("pia.fill_fields") &&
          row.getBody().size() == 1 &&
          mlir::isa<mlir::LLVM::LLVMArrayType>(row.getBody().front())) {
        // A buffer of fixed arrays, a field of records cast from bytes
        // (#1325): each row starts zeroed.
        value = make<mlir::LLVM::ZeroOp>(rw, loc, row);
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
    rw.replaceOp(op, firstAddress(rw, loc, src));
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
          results.push_back(make<mlir::memref::AllocaOp>(rw, loc, m));
          continue;
        }
        auto none = mlir::MemRefType::get({0}, m.getElementType());
        Value storage = make<mlir::memref::AllocaOp>(rw, loc, none);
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
constexpr llvm::StringLiteral kStringsSize = "__pia_strings_size";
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
        v = make<mlir::UnrealizedConversionCastOp>(rw, loc, ptr, v)
                .getResult(0);
    // The op's results: C's own, then what it left in each slot.
    auto finish = [&](mlir::ValueRange own) {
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
    if (op->hasAttr("pia.variadic") || op->hasAttr("pia.deref")) {
      auto module = op->getParentOfType<mlir::ModuleOp>();
      auto callee = module.lookupSymbol<mlir::LLVM::LLVMFuncOp>(op.getSymbol());
      if (!callee)
        return rw.notifyMatchFailure(op, "no llvm.func declaration");
      auto call = make<mlir::LLVM::CallOp>(rw, loc, callee, args);
      if (!op->hasAttr("pia.deref"))
        return finish(call->getResults());
      // C returned a pointer to the result: read it here, so that the
      // pointer never reaches Pia (ADR 0057, section 5).
      Type result = getTypeConverter()->convertType(op.getResult(0).getType());
      auto load = make<mlir::LLVM::LoadOp>(rw, loc, result, call.getResult());
      return finish(load.getResult());
    }
    // A function reference is a pointer in the declaration, so that one
    // symbol may be called at several function types (`dlsym` is).
    llvm::SmallVector<Type> wanted, results;
    for (Type t : llvm::drop_end(op.getResultTypes(), slots.size())) {
      Type c = getTypeConverter()->convertType(t);
      wanted.push_back(c);
      results.push_back(c && mlir::isa<mlir::FunctionType>(c) ? Type(ptr) : c);
    }
    auto call =
        make<mlir::func::CallOp>(rw, loc, op.getSymbol(), results, args);
    llvm::SmallVector<Value> values;
    for (auto [v, t] : llvm::zip_equal(call.getResults(), wanted))
      values.push_back(
          v.getType() == t
              ? Value(v)
              : make<mlir::UnrealizedConversionCastOp>(rw, loc, t, v)
                    .getResult(0));
    return finish(values);
  }
};

//===----------------------------------------------------------------------===//
// Recursive values (ADR 0047, step 3)
//===----------------------------------------------------------------------===//

// A memref as its descriptor, a field of a recursive value, and back.
Value toDescriptor(mlir::ConversionPatternRewriter &rw, Location loc, Value v) {
  if (!mlir::isa<mlir::MemRefType>(v.getType())) return v;
  return make<mlir::UnrealizedConversionCastOp>(
             rw, loc, mlir::TypeRange{descriptorType(rw.getContext())},
             mlir::ValueRange{v})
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
    for (Value p : adaptor.getPayload())
      v = make<mlir::LLVM::InsertValueOp>(
          rw, loc, v, toDescriptor(rw, loc, p),
          llvm::ArrayRef<int64_t>{static_cast<int64_t>(at++)});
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
      if (mlir::isa<mlir::MemRefType>(t))
        f = make<mlir::UnrealizedConversionCastOp>(rw, loc, mlir::TypeRange{t},
                                                   mlir::ValueRange{f})
                .getResult(0);
      out.push_back(f);
    }
    rw.replaceOp(op, out);
    return mlir::success();
  }
};

struct StoreLowering : mlir::OpConversionPattern<StoreOp> {
  using OpConversionPattern::OpConversionPattern;
  LogicalResult matchAndRewrite(
      StoreOp op, OpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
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

constexpr llvm::StringLiteral kTsoAttr = "pia.tso";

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
// The placeholder for `@ordered`'s fake dependency (AtomicLoadLowering).
constexpr llvm::StringLiteral kOrderedAsm = "pia.ordered";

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
      storage = make<mlir::memref::AllocaOp>(rw, loc, type);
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

constexpr llvm::StringLiteral kSigned = "pia.signed";
constexpr llvm::StringLiteral kErased = "pia.erased";
constexpr llvm::StringLiteral kInternalPrefix = "__pia_";

bool isContractStatement(mlir::Operation *op) {
  return mlir::isa<contract::RequiresOp, contract::EnsuresOp, contract::CheckOp,
                   contract::InvariantOp, contract::DecreasesOp,
                   contract::AssertOp, contract::AssumeOp,
                   contract::ObligationOp, contract::HavocOthersOp,
                   contract::ReadsOp, contract::RevealOp>(op);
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
                  mlir::scf::SCFDialect, mlir::async::AsyncDialect>();
  if (!mlir::isa<mlir::MemRefElementTypeInterface>(
          mlir::LLVM::LLVMStructType::getLiteral(&ctx, {})))
    mlir::LLVM::LLVMStructType::attachInterface<StructElement>(ctx);
  mlir::registerBuiltinDialectTranslation(ctx);
  mlir::registerLLVMDialectTranslation(ctx);
}

namespace {
std::string cName(llvm::StringRef name);

} // namespace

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

// Spec state (ADR 0058): the storage of each `let spec` local and each
// spec parameter, both marked `pia.spec_state`. IRGen lets code write spec
// state but read it only in contracts, which are gone by now, and in other
// spec writes. So every op that uses spec state, and every op that uses
// one of those, only computes spec state: all of it goes. A call passes
// spec state only for a spec parameter, and those parameters go too, with
// the arguments every call passes for them.
void eraseSpecState(mlir::ModuleOp module) {
  // A spec function, lemma or axiom goes whole later, and its body may
  // return a spec field it was passed, as `view m = m.abs` does: its
  // parameters stay until then, or the return would keep a use of an
  // erased argument (#1479).
  auto specArgs = [](mlir::func::FuncOp f) {
    llvm::BitVector out(f.getNumArguments());
    if (f->hasAttr(PiaDialect::getLemmaAttrName()) ||
        f->hasAttr(PiaDialect::getSpecAttrName()) ||
        f->hasAttr(PiaDialect::getAxiomAttrName()))
      return out;
    for (unsigned i = 0; i < f.getNumArguments(); ++i)
      if (f.getArgAttr(i, PiaDialect::getSpecStateAttrName()))
        out.set(i);
    return out;
  };
  auto specResult = [](mlir::func::FuncOp f, unsigned i) {
    return f && static_cast<bool>(
                    f.getResultAttr(i, PiaDialect::getSpecStateAttrName()));
  };
  // A call to a spec function, lemma or axiom only computes spec state.
  auto specOnlyCallee = [&](mlir::func::CallOp call) {
    auto f = module.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
    return f && (f->hasAttr(PiaDialect::getLemmaAttrName()) ||
                 f->hasAttr(PiaDialect::getSpecAttrName()) ||
                 f->hasAttr(PiaDialect::getAxiomAttrName()));
  };
  llvm::SetVector<mlir::Operation *> doomed;
  llvm::SmallVector<Value> work;
  llvm::DenseSet<Value> seen;
  auto push = [&](Value v) {
    if (seen.insert(v).second)
      work.push_back(v);
  };
  module.walk([&](mlir::Operation *op) {
    if (op->hasAttr(PiaDialect::getSpecStateAttrName())) {
      doomed.insert(op);
      for (Value r : op->getResults())
        push(r);
    }
    // A spec field's leaf in a callee's result (ADR 0058).
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op)) {
      auto f = module.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
      for (unsigned i = 0; i < call.getNumResults(); ++i)
        if (specResult(f, i))
          push(call.getResult(i));
    }
  });
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    if (f.isExternal())
      continue;
    llvm::BitVector spec = specArgs(f);
    for (unsigned i : spec.set_bits())
      push(f.getArgument(i));
  }
  // Spec state that a record held moves through structured control flow
  // once records are scalarized (ADR 0058): what a loop or branch carries
  // stays spec state, and the operand that carried it becomes pia.erased.
  llvm::SmallVector<std::pair<mlir::Operation *, unsigned>> erasedOperands;
  while (!work.empty()) {
    Value v = work.pop_back_val();
    for (mlir::OpOperand &use : v.getUses()) {
      mlir::Operation *user = use.getOwner();
      unsigned at = use.getOperandNumber();
      if (doomed.contains(user))
        continue;
      // A spec argument that a spec function computes, as in
      // `f (pick bj i)`: the call goes with the argument it feeds.
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(user)) {
        if (specOnlyCallee(call)) {
          doomed.insert(user);
          for (Value r : user->getResults())
            push(r);
        }
        continue; // otherwise dropped below
      }
      if (mlir::isa<mlir::func::ReturnOp>(user))
        continue; // dropped below, with the result

      if (auto yield = mlir::dyn_cast<mlir::scf::YieldOp>(user)) {
        erasedOperands.push_back({user, at});
        mlir::Operation *parent = yield->getParentOp();
        if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(parent)) {
          push(loop.getResult(at));
          push(loop.getRegionIterArgs()[at]);
        } else if (mlir::isa<mlir::scf::IfOp, mlir::scf::IndexSwitchOp>(
                       parent)) {
          push(parent->getResult(at));
        } else if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(parent)) {
          push(loop.getBeforeArguments()[at]);
        }
        continue;
      }
      if (auto cond = mlir::dyn_cast<mlir::scf::ConditionOp>(user)) {
        erasedOperands.push_back({user, at});
        if (at > 0) {
          auto loop = mlir::cast<mlir::scf::WhileOp>(cond->getParentOp());
          push(loop.getAfterArguments()[at - 1]);
          push(loop.getResult(at - 1));
        }
        continue;
      }
      if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(user)) {
        if (at >= loop.getNumControlOperands()) {
          unsigned k = at - loop.getNumControlOperands();
          erasedOperands.push_back({user, at});
          push(loop.getRegionIterArgs()[k]);
          push(loop.getResult(k));
        }
        continue;
      }
      if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(user)) {
        erasedOperands.push_back({user, at});
        push(loop.getBeforeArguments()[at]);
        continue;
      }
      // A branch on spec state, as in `f (if h then bj.[0] else 0)`: code
      // reads spec state only to compute spec state, so the whole branch
      // goes, and what it yields is spec state.
      if (mlir::isa<mlir::scf::IfOp, mlir::scf::IndexSwitchOp>(user) &&
          at == 0) {
        doomed.insert(user);
        for (Value r : user->getResults())
          push(r);
        continue;
      }
      if (user->getNumRegions() > 0)
        continue;
      doomed.insert(user);
      for (Value r : user->getResults())
        push(r);
    }
  }
  // An op inside a doomed branch goes with the branch, not on its own.
  llvm::SmallVector<mlir::Operation *> nested;
  for (mlir::Operation *op : doomed)
    for (mlir::Operation *p = op->getParentOp(); p; p = p->getParentOp())
      if (doomed.contains(p)) {
        nested.push_back(op);
        break;
      }
  for (mlir::Operation *op : nested)
    doomed.remove(op);
  for (auto [op, at] : erasedOperands) {
    if (doomed.contains(op))
      continue;
    OpBuilder b(op);
    Value v = op->getOperand(at);
    op->setOperand(at, make<ErasedOp>(b, op->getLoc(), v.getType()));
  }
  // The results that are spec fields' leaves, which go below.
  llvm::DenseMap<mlir::Operation *, llvm::BitVector> specResults;
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    llvm::BitVector r(f.getNumResults());
    for (unsigned i = 0; i < f.getNumResults(); ++i)
      if (specResult(f, i))
        r.set(i);
    if (r.any())
      specResults[f] = r;
  }
  // Each call drops the arguments for its callee's spec parameters.
  module.walk([&](mlir::func::CallOp call) {
    auto f = module.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
    if (!f)
      return;
    llvm::BitVector spec = specArgs(f);
    if (spec.any())
      call->eraseOperands(spec);
  });
  for (mlir::Operation *op : doomed)
    op->dropAllUses();
  for (mlir::Operation *op : doomed)
    op->dropAllReferences();
  for (mlir::Operation *op : doomed)
    op->erase();
  // A spec result goes from the function, its returns and its calls,
  // whose uses of it went with the spec state above. The returns go
  // first: a function may return a spec result of a call it makes, and
  // that call is rebuilt below, so a return still using it would hold a
  // use of an erased op.
  for (auto &entry : specResults) {
    const llvm::BitVector &r = entry.second;
    mlir::cast<mlir::func::FuncOp>(entry.first)
        .walk([&](mlir::func::ReturnOp ret) { ret->eraseOperands(r); });
  }
  llvm::SmallVector<mlir::func::CallOp> calls;
  module.walk([&](mlir::func::CallOp call) { calls.push_back(call); });
  for (mlir::func::CallOp call : calls) {
    auto f = module.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
    auto r = f ? specResults.find(f) : specResults.end();
    if (r == specResults.end())
      continue;
    llvm::SmallVector<Type> kept;
    for (unsigned i = 0; i < call.getNumResults(); ++i)
      if (!r->second.test(i))
        kept.push_back(call.getResult(i).getType());
    OpBuilder b(call);
    auto fresh = make<mlir::func::CallOp>(b, call.getLoc(), call.getCallee(),
                                          kept, call.getOperands());
    unsigned k = 0;
    for (unsigned i = 0; i < call.getNumResults(); ++i)
      if (!r->second.test(i))
        call.getResult(i).replaceAllUsesWith(fresh.getResult(k++));
    call.erase();
  }
  for (auto &entry : specResults) {
    auto f = mlir::cast<mlir::func::FuncOp>(entry.first);
    const llvm::BitVector &r = entry.second;
    (void)f.eraseResults(r);
  }
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    llvm::BitVector spec = specArgs(f);
    if (spec.none())
      continue;
    // pia.length_of names an argument by position: the fields of a slice
    // of records share the first field's length. When that field is a
    // spec field, the first field kept carries the length instead.
    auto lengthOf = PiaDialect::getLengthOfAttrName();
    auto i64 = mlir::IntegerType::get(module.getContext(), 64);
    llvm::SmallVector<int> newIndex(f.getNumArguments(), -1);
    for (unsigned i = 0, k = 0; i < f.getNumArguments(); ++i)
      if (!spec.test(i))
        newIndex[i] = k++;
    llvm::DenseMap<unsigned, unsigned> carrier; // old carrier -> new one
    for (unsigned i = 0; i < f.getNumArguments(); ++i) {
      if (spec.test(i))
        continue;
      auto shared = f.getArgAttrOfType<mlir::IntegerAttr>(i, lengthOf);
      if (!shared)
        continue;
      unsigned c = shared.getInt();
      if (!spec.test(c)) {
        f.setArgAttr(i, lengthOf, mlir::IntegerAttr::get(i64, newIndex[c]));
        continue;
      }
      auto [it, fresh] = carrier.try_emplace(c, i);
      if (fresh)
        f.removeArgAttr(i, lengthOf);
      else
        f.setArgAttr(i, lengthOf,
                     mlir::IntegerAttr::get(i64, newIndex[it->second]));
    }
    if (f.isExternal()) {
      llvm::SmallVector<Type> inputs;
      llvm::SmallVector<mlir::DictionaryAttr> attrs;
      for (unsigned i = 0; i < f.getNumArguments(); ++i)
        if (!spec.test(i)) {
          inputs.push_back(f.getFunctionType().getInput(i));
          attrs.push_back(f.getArgAttrDict(i));
        }
      f.setType(mlir::FunctionType::get(module.getContext(), inputs,
                                        f.getFunctionType().getResults()));
      f.setAllArgAttrs(attrs);
      continue;
    }
    (void)f.eraseArguments(spec);
  }
}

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
  // a call that may write, which is one that takes a buffer (an `inout`
  // slice) or is inside a loop or branch being erased with it, unless it
  // calls a spec function. A loop whose results only a contract reads,
  // such as an insertion sort's inner loop, still moves elements.
  // A quantifier, `forall` or `exists`, never runs, so nothing in it can
  // write: a call of a concept's function, such as `same x z` under a
  // postcondition's `forall`, goes with it.
  // A branch IRGen made for a contract, such as a postcondition's
  // `match`, never runs either.
  auto contractOp = [](mlir::Operation *op) {
    return op->hasAttr("pia.in_contract") ||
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
        bool buffers = llvm::any_of(call.getOperandTypes(), [](Type t) {
          return mlir::isa<ArrayType, SliceType>(t);
        });
        if (!spec && (in != op || buffers))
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
  eraseSpecState(module);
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
  // function nowhere else, so what is left of such a call is 0, and LLVM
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
        call->getNumResults() > 0 &&
        llvm::all_of(call->getResultTypes(),
                     [](Type t) { return mlir::isa<IntType>(t); }))
      counted.push_back(call);
  });
  for (mlir::func::CallOp call : counted) {
    OpBuilder b(call);
    for (Value r : call->getResults())
      r.replaceAllUsesWith(make<ConstantOp>(
          b, call.getLoc(), r.getType(),
          b.getIntegerAttr(b.getIntegerType(128), llvm::APInt(128, 0))));
    call.erase();
  }
  for (auto f : llvm::make_early_inc_range(module.getOps<mlir::func::FuncOp>()))
    if (f->hasAttr(PiaDialect::getLemmaAttrName()) ||
        f->hasAttr(PiaDialect::getSpecAttrName()) ||
        f->hasAttr(PiaDialect::getAxiomAttrName()))
      f.erase();
  // What is left is the code the proofs were about.
  markStackSources(module);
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
    bool outline = g->hasAttr("pia.box_outline");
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
      for (Type a : ft.getInputs().drop_front(n).drop_back(arrays.size()))
        inputs.push_back(a);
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
      for (unsigned i = 1; i < body->getNumArguments(); ++i)
        callArgs.push_back(body->getArgument(i));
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

// Defines each box descriptor once its entries are LLVM functions: the
// object's size and alignment, its drop, and the entries.
static void defineBoxDescriptors(mlir::ModuleOp module) {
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
          "pia.box_align", "pia.box_drop", "pia.box_outline"})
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
// `scf.parallel`, which MLIR's async lowering runs on all cores.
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
    std::set<std::string> declared;
    // A symbol's named parameters if it is variadic (ADR 0051), and
    // whether it is @deref, so that every call of it agrees.
    std::map<std::string, std::pair<std::optional<int64_t>, bool>> shapeOf;
    for (ForeignOp op : foreign) {
      std::string sym = op.getSymbol().str();
      std::optional<int64_t> named;
      if (auto v = op->getAttrOfType<mlir::IntegerAttr>("pia.variadic"))
        named = v.getInt();
      bool deref = op->hasAttr("pia.deref");
      if (auto [it, fresh] = shapeOf.try_emplace(sym, named, deref);
          !fresh && it->second.first != named)
        return op.emitError()
               << "the C symbol '" << sym
               << "' is declared both with and without @variadic, or with "
                  "different numbers of named parameters";
      else if (!fresh && it->second.second != deref)
        return op.emitError() << "the C symbol '" << sym
                              << "' is declared both with and without @deref";
      if (auto own = module.lookupSymbol<mlir::func::FuncOp>(sym);
          own && !own->hasAttr("pia.c")) {
        if (!own->hasAttr("pia.extern"))
          return own.emitError() << "the C symbol '" << sym
                                 << "' is also the name of a Pia function";
        std::string renamed = cat("pia$ffi$", sym);
        if (mlir::failed(mlir::SymbolTable::replaceAllSymbolUses(
                own, mlir::StringAttr::get(ctx, renamed), module)))
          return mlir::failure();
        own.setSymName(renamed);
      }
      if (!declared.insert(sym).second) continue;
      auto ptr = mlir::LLVM::LLVMPointerType::get(ctx);
      auto cType = [&](Type t) -> Type {
        Type c = types.convertType(t);
        if (c && mlir::isa<mlir::MemRefType, mlir::FunctionType>(c))
          return ptr;
        return c;
      };
      // C extends small integers at the call (Apple arm64, and x86_64
      // System V as clang and GCC compile it).
      auto ext = [&](Type t) -> std::optional<llvm::StringRef> {
        auto i = mlir::dyn_cast<IntType>(t);
        unsigned width = i ? reprOf(i).width : 0;
        if (t.isInteger(1)) return mlir::LLVM::LLVMDialect::getZExtAttrName();
        if (!i || width >= 32) return std::nullopt;
        return i.isSigned() ? mlir::LLVM::LLVMDialect::getSExtAttrName()
                            : mlir::LLVM::LLVMDialect::getZExtAttrName();
      };
      // C takes a list of strings as one pointer, not Pia's two buffers.
      llvm::SmallVector<Value> passed;
      for (auto [i, a] : llvm::enumerate(op.getArgs()))
        if (!llvm::is_contained(stringLists(op), int64_t(i) - 1))
          passed.push_back(a);
      llvm::SmallVector<Type> args, results;
      for (Value a : passed)
        args.push_back(cType(a.getType()));
      // C takes an `inout` scalar by address and returns nothing for it.
      llvm::ArrayRef<int64_t> inout = inoutArgs(op);
      for (int64_t i : inout)
        args[i] = ptr;
      auto own = llvm::drop_end(op.getResultTypes(), inout.size());
      for (Type t : own)
        results.push_back(cType(t));
      auto extArg = [&](size_t i) -> std::optional<llvm::StringRef> {
        if (llvm::is_contained(inout, static_cast<int64_t>(i)))
          return std::nullopt;
        return ext(passed[i].getType());
      };
      OpBuilder b(ctx);
      b.setInsertionPointToEnd(module.getBody());
      // A C variadic function is an llvm.func with `...`, because
      // func.func cannot say so, and the calling convention differs:
      // Apple arm64 passes the variadic arguments on the stack, and
      // x86_64 System V counts vector registers in %al.
      // A @deref function returns a pointer in C, so it is an llvm.func
      // too, and its call loads the result through it.
      if (named || deref) {
        if (named)
          args.resize(*named);
        Type result = results.empty() ? Type(mlir::LLVM::LLVMVoidType::get(ctx))
                                      : results.front();
        if (deref)
          result = ptr;
        auto decl = make<mlir::LLVM::LLVMFuncOp>(
            b, op.getLoc(), sym,
            mlir::LLVM::LLVMFunctionType::get(result, args,
                                              /*isVarArg=*/named.has_value()));
        decl->setAttr("pia.c", b.getUnitAttr());
        for (size_t i = 0; i < passed.size(); ++i)
          if (!named || static_cast<int64_t>(i) < *named)
            if (auto e = extArg(i))
              decl.setArgAttr(i, *e, b.getUnitAttr());
        if (!deref)
          for (Type t : own)
            if (auto e = ext(t))
              decl.setResultAttr(0, *e, b.getUnitAttr());
        continue;
      }
      auto decl = make<mlir::func::FuncOp>(
          b, op.getLoc(), sym, b.getFunctionType(args, results));
      decl.setPrivate();
      decl->setAttr("pia.c", b.getUnitAttr());
      for (size_t i = 0; i < passed.size(); ++i)
        if (auto e = extArg(i))
          decl.setArgAttr(i, *e, b.getUnitAttr());
      for (auto [i, t] : llvm::enumerate(own))
        if (auto e = ext(t)) decl.setResultAttr(i, *e, b.getUnitAttr());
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
  // Atomics (ADR 0052).
  patterns.add<AtomicNewLowering, AtomicLoadLowering, AtomicStoreLowering,
               AtomicCasLowering, AtomicRmwLowering, FenceLowering>(types, ctx);
  mlir::populateFunctionOpInterfaceTypeConversionPattern<mlir::func::FuncOp>(
      patterns, types);
  mlir::populateCallOpTypeConversionPattern(patterns, types);
  mlir::populateReturnOpTypeConversionPattern(patterns, types);
  mlir::scf::populateSCFStructuralTypeConversionsAndLegality(types, patterns,
                                                             target);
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

namespace {

// A public function's C entry point, recorded before lowering.
struct Entry {
  std::string name;
  std::string cname;  // the entry point's symbol
  mlir::FunctionType type;  // core types
  std::vector<bool> argSigned;
  bool resultSigned = false;
  Location loc;
  // For each argument, the earlier argument whose length it shares (a
  // field buffer of a slice of records), or -1.
  std::vector<int> lengthOf = {};
  // The function itself, renamed: `__pia_f`, or a module's link symbol.
  std::string internal = {};
  // Whether `internal` stays external, for other modules to call.
  bool linked = false;
  // The spec-only arguments and results, which C does not see (ADR 0041).
  std::vector<bool> argErased = {}, resultErased = {};
  // No C entry point, as for a function that takes or returns a
  // recursive value by value; only its link symbol, if it has one.
  bool noC = false;
  // For each argument and result, the tag of the constructor that carries
  // a reference when it is the tag of an `option` of one, whose reference
  // is the next argument or result, or -1. C passes the pair as one
  // address, zero for the other constructor (ADR 0071).
  std::vector<int64_t> argOneAddress = {}, resultOneAddress = {};
  // For each argument, the fewest elements a `requires` says its buffer
  // has (#679), or 0.
  std::vector<int64_t> minLength = {};
  // Whether the function's interface is `@abi(c)`: C is its caller, so its
  // entry point gets the body (inlineCEntries).
  bool abiC = false;
  // Whether this is the program's `main`, which the operating system
  // starts through C's `int main(int argc, char **argv)` (buildMain).
  bool isMain = false;
};

// The C types of one core argument: a buffer is its data pointer, plus its
// length when that is not fixed by the type.
void cArgTypes(Type t, mlir::MLIRContext *ctx, llvm::SmallVectorImpl<Type> &out) {
  if (auto m = mlir::dyn_cast<mlir::MemRefType>(t)) {
    out.push_back(mlir::LLVM::LLVMPointerType::get(ctx));
    if (m.isDynamicDim(0)) out.push_back(mlir::IntegerType::get(ctx, 64));
    return;
  }
  if (mlir::isa<mlir::IndexType>(t)) {
    out.push_back(mlir::IntegerType::get(ctx, 64));
    return;
  }
  // A function reference is a C function pointer (ADR 0071).
  if (mlir::isa<mlir::FunctionType>(t)) {
    out.push_back(mlir::LLVM::LLVMPointerType::get(ctx));
    return;
  }
  out.push_back(t);
}

// Small integers are extended to 32 bits at the call boundary, as Apple's
// arm64 ABI requires, and as clang and GCC do for x86_64 System V.
std::optional<llvm::StringRef> extAttr(Type t, bool isSigned) {
  auto i = mlir::dyn_cast<mlir::IntegerType>(t);
  if (!i || i.getWidth() >= 32) return std::nullopt;
  if (i.getWidth() == 1 || !isSigned)
    return mlir::LLVM::LLVMDialect::getZExtAttrName();
  return mlir::LLVM::LLVMDialect::getSExtAttrName();
}

// The C name of a Pia function: each prime becomes `_prime`, so `step'`
// is `step_prime` (codegen.md, "C ABI").
std::string cName(llvm::StringRef name) {
  // An overload's symbol names its parameter types, `eq(u8, u8)`, and its
  // C entry point is `eq__u8_u8` (ADR 0034): `(` becomes `__`, and each
  // other run of characters C does not allow becomes one `_`.
  std::string out;
  bool gap = false, opened = false;
  for (char c : name) {
    if (c == '\'') {
      out += "_prime";
    } else if (c == '(') {
      out += "__";
      gap = false;
      opened = true;
    } else if (std::isalnum(static_cast<unsigned char>(c)) || c == '_') {
      if (gap) out += '_';
      gap = false;
      opened = false;
      out += c;
    } else if (!opened) {
      gap = true;
    }
  }
  return out;
}

// Marks `entry` as the C entry point of `e`. The mark names the function,
// so inlineCEntries inlines only it.
void markCEntry(mlir::LLVM::LLVMFuncOp entry, const Entry &e) {
  OpBuilder b(entry.getContext());
  entry.setPassthroughAttr(b.getArrayAttr({b.getArrayAttr(
      {b.getStringAttr(kCEntry), b.getStringAttr(e.internal)})}));
}

// Fills a new column of `count` lengths, one for each C string that `argv`
// points at, and returns it. The scan is written out rather than called,
// so it declares no `strlen` that the program's own extern of it could
// differ from; LLVM turns it into C's where the target has one.
Value stringLengths(OpBuilder &b, Location loc, Value argv, Value count) {
  Type i8 = b.getI8Type(), i64 = b.getI64Type();
  auto ptr = mlir::LLVM::LLVMPointerType::get(b.getContext());
  auto c64 = [&](int64_t v) -> Value {
    return make<mlir::LLVM::ConstantOp>(b, loc, i64, b.getI64IntegerAttr(v));
  };
  auto at = [&](Type element, Value base, Value index) -> Value {
    return make<mlir::LLVM::GEPOp>(b, loc, ptr, element, base,
                                   llvm::ArrayRef<mlir::LLVM::GEPArg>{index});
  };
  Value zero = c64(0), one = c64(1);
  Value lengths = make<mlir::LLVM::AllocaOp>(b, loc, ptr, i64, count, 8);

  // outer(i): while i < count, scan(j): while argv[i][j] is not zero, next.
  mlir::Block *before = b.getInsertionBlock();
  mlir::Region *body = before->getParent();
  auto block = [&](unsigned args) {
    return b.createBlock(body, body->end(), llvm::SmallVector<Type>(args, i64),
                         llvm::SmallVector<Location>(args, loc));
  };
  mlir::Block *outer = block(1), *string = block(0), *scan = block(1),
              *next = block(0), *stored = block(0), *done = block(0);
  Value i = outer->getArgument(0), j = scan->getArgument(0);

  b.setInsertionPointToEnd(before);
  make<mlir::LLVM::BrOp>(b, loc, mlir::ValueRange{zero}, outer);

  b.setInsertionPointToEnd(outer);
  Value more = make<mlir::LLVM::ICmpOp>(b, loc, mlir::LLVM::ICmpPredicate::slt,
                                        i, count);
  make<mlir::LLVM::CondBrOp>(b, loc, more, string, done);

  b.setInsertionPointToEnd(string);
  Value text = make<mlir::LLVM::LoadOp>(b, loc, ptr, at(ptr, argv, i));
  make<mlir::LLVM::BrOp>(b, loc, mlir::ValueRange{zero}, scan);

  b.setInsertionPointToEnd(scan);
  Value byte = make<mlir::LLVM::LoadOp>(b, loc, i8, at(i8, text, j));
  Value nul = make<mlir::LLVM::ConstantOp>(b, loc, i8, b.getI8IntegerAttr(0));
  Value ends = make<mlir::LLVM::ICmpOp>(b, loc, mlir::LLVM::ICmpPredicate::eq,
                                        byte, nul);
  make<mlir::LLVM::CondBrOp>(b, loc, ends, stored, next);

  b.setInsertionPointToEnd(next);
  Value further = make<mlir::LLVM::AddOp>(b, loc, j, one);
  make<mlir::LLVM::BrOp>(b, loc, mlir::ValueRange{further}, scan);

  b.setInsertionPointToEnd(stored);
  make<mlir::LLVM::StoreOp>(b, loc, j, at(i64, lengths, i));
  Value following = make<mlir::LLVM::AddOp>(b, loc, i, one);
  make<mlir::LLVM::BrOp>(b, loc, mlir::ValueRange{following}, outer);

  b.setInsertionPointToEnd(done);
  return lengths;
}

// How many addresses `list` holds before its null one, as C ends `envp`.
Value countStrings(OpBuilder &b, Location loc, Value list) {
  Type i64 = b.getI64Type();
  auto ptr = mlir::LLVM::LLVMPointerType::get(b.getContext());
  auto c64 = [&](int64_t v) -> Value {
    return make<mlir::LLVM::ConstantOp>(b, loc, i64, b.getI64IntegerAttr(v));
  };
  Value zero = c64(0), one = c64(1);
  mlir::Block *before = b.getInsertionBlock();
  mlir::Region *body = before->getParent();
  mlir::Block *scan = b.createBlock(body, body->end(), i64, loc);
  mlir::Block *next = b.createBlock(body, body->end());
  mlir::Block *done = b.createBlock(body, body->end());
  Value i = scan->getArgument(0);

  b.setInsertionPointToEnd(before);
  make<mlir::LLVM::BrOp>(b, loc, mlir::ValueRange{zero}, scan);

  b.setInsertionPointToEnd(scan);
  Value slot = make<mlir::LLVM::GEPOp>(b, loc, ptr, ptr, list,
                                       llvm::ArrayRef<mlir::LLVM::GEPArg>{i});
  Value text = make<mlir::LLVM::LoadOp>(b, loc, ptr, slot);
  Value ends =
      make<mlir::LLVM::ICmpOp>(b, loc, mlir::LLVM::ICmpPredicate::eq, text,
                               make<mlir::LLVM::ZeroOp>(b, loc, ptr));
  make<mlir::LLVM::CondBrOp>(b, loc, ends, done, next);

  b.setInsertionPointToEnd(next);
  Value further = make<mlir::LLVM::AddOp>(b, loc, i, one);
  make<mlir::LLVM::BrOp>(b, loc, mlir::ValueRange{further}, scan);

  b.setInsertionPointToEnd(done);
  return i;
}

// The program's entry point (#547), C's `int main(void)` or, when Pia's
// `main` takes the command line, `int main(int argc, char **argv)`, with
// `char **envp` after it for the environment, which Linux and macOS both
// pass. IRGen has checked that it takes at most two `[[u8]]`, each a column
// of addresses and a column of lengths (ADR 0048): `argv` is the first as
// it stands, and the second is made here. A `unit` result is exit status 0.
LogicalResult buildMain(mlir::ModuleOp module, const Entry &e) {
  mlir::MLIRContext *ctx = module.getContext();
  auto internal = module.lookupSymbol<mlir::LLVM::LLVMFuncOp>(e.internal);
  if (!internal)
    return mlir::emitError(e.loc) << "lost function " << e.name;
  unsigned inputs = e.type.getNumInputs(), results = e.type.getNumResults();
  if ((inputs != 0 && inputs != 2 && inputs != 4) || results > 1)
    return mlir::emitError(e.loc)
           << "'main' reached codegen with " << inputs << " arguments and "
           << results << " results, which no C 'main' has";

  OpBuilder b(ctx);
  b.setInsertionPointAfter(internal);
  Type i32 = b.getI32Type(), i64 = b.getI64Type();
  llvm::SmallVector<Type> params;
  if (inputs != 0)
    params = {i32, mlir::LLVM::LLVMPointerType::get(ctx)};
  if (inputs == 4)
    params.push_back(mlir::LLVM::LLVMPointerType::get(ctx));
  auto entry = make<mlir::LLVM::LLVMFuncOp>(
      b, e.loc, e.cname, mlir::LLVM::LLVMFunctionType::get(i32, params));
  mlir::Block *block = entry.addEntryBlock(b);
  b.setInsertionPointToStart(block);

  llvm::SmallVector<Value> operands;
  if (inputs != 0) {
    auto c64 = [&](int64_t v) -> Value {
      return make<mlir::LLVM::ConstantOp>(b, e.loc, i64,
                                          b.getI64IntegerAttr(v));
    };
    auto pass = [&](Value list, Value count) {
      Value lengths = stringLengths(b, e.loc, list, count);
      for (Value column : {list, lengths})
        operands.append({column, column, c64(0), count, c64(1)});
    };
    // C promises that argc is not negative.
    Value argc = make<mlir::LLVM::ZExtOp>(b, e.loc, i64, block->getArgument(0));
    pass(block->getArgument(1), argc);
    if (inputs == 4)
      pass(block->getArgument(2),
           countStrings(b, e.loc, block->getArgument(2)));
  }
  auto call = make<mlir::LLVM::CallOp>(b, e.loc, internal, operands);
  markCEntry(entry, e);

  Value status;
  if (results == 0) {
    status =
        make<mlir::LLVM::ConstantOp>(b, e.loc, i32, b.getI32IntegerAttr(0));
  } else {
    status = call.getResult();
    unsigned width = status.getType().getIntOrFloatBitWidth();
    if (width < 32 && e.resultSigned)
      status = make<mlir::LLVM::SExtOp>(b, e.loc, i32, status);
    else if (width < 32)
      status = make<mlir::LLVM::ZExtOp>(b, e.loc, i32, status);
  }
  make<mlir::LLVM::ReturnOp>(b, e.loc, status);
  return mlir::success();
}

LogicalResult buildEntry(mlir::ModuleOp module, const Entry &entryInfo) {
  mlir::MLIRContext *ctx = module.getContext();
  // A spec-only field's buffer is left out (ADR 0041), so when the fields
  // of a slice of records share its length, the first field kept takes the
  // length instead, and the rest share that one.
  Entry e = entryInfo;
  for (unsigned i = 0; i < e.lengthOf.size(); ++i) {
    if (!e.argErased[i]) continue;
    int taker = -1;
    for (unsigned j = i + 1; j < e.lengthOf.size(); ++j) {
      if (e.lengthOf[j] != int(i)) continue;
      if (taker < 0) {
        taker = int(j);
        e.lengthOf[j] = -1;
      } else {
        e.lengthOf[j] = taker;
      }
    }
  }
  auto internal = module.lookupSymbol<mlir::LLVM::LLVMFuncOp>(e.internal);
  if (!internal) return mlir::emitError(e.loc) << "lost function " << e.name;
  for (Type t : e.type.getResults())
    if (mlir::isa<mlir::MemRefType>(t))
      return mlir::emitError(e.loc)
             << "codegen v0 cannot return a buffer from '" << e.name << "'";

  // A field buffer that shares another's length takes only its pointer.
  llvm::SmallVector<Type> argTypes;
  auto ptrType = mlir::LLVM::LLVMPointerType::get(ctx);
  for (auto [i, t] : llvm::enumerate(e.type.getInputs())) {
    if (e.argErased[i]) continue;
    // An `option` of a reference is one address; its reference's leaf
    // adds nothing.
    if (e.argOneAddress[i] >= 0) {
      argTypes.push_back(ptrType);
      continue;
    }
    if (i > 0 && e.argOneAddress[i - 1] >= 0)
      continue;
    if (e.lengthOf[i] >= 0) {
      argTypes.push_back(mlir::LLVM::LLVMPointerType::get(ctx));
      continue;
    }
    cArgTypes(t, ctx, argTypes);
  }
  // A record result comes back through a pointer to a C struct of its
  // fields, which is the last argument.
  // Spec-only results are not returned.
  // An `option` of a reference is one result, its tag's, which C sees as
  // an address.
  llvm::SmallVector<unsigned> kept;
  auto pairedResult = [&](unsigned i) {
    return i > 0 && e.resultOneAddress[i - 1] >= 0;
  };
  for (unsigned i = 0; i < e.type.getNumResults(); ++i)
    if (!e.resultErased[i] && !pairedResult(i))
      kept.push_back(i);
  bool outStruct = kept.size() > 1;
  if (outStruct) argTypes.push_back(mlir::LLVM::LLVMPointerType::get(ctx));
  Type resultType = mlir::LLVM::LLVMVoidType::get(ctx);
  if (kept.size() == 1) {
    llvm::SmallVector<Type, 1> r;
    cArgTypes(e.type.getResult(kept[0]), ctx, r);
    resultType = e.resultOneAddress[kept[0]] >= 0 ? ptrType : r[0];
  }

  OpBuilder b(ctx);
  b.setInsertionPointAfter(internal);
  auto entry = make<mlir::LLVM::LLVMFuncOp>(
      b, e.loc, e.cname,
      mlir::LLVM::LLVMFunctionType::get(resultType, argTypes));
  mlir::Block *block = entry.addEntryBlock(b);
  b.setInsertionPointToStart(block);

  Type i64 = b.getI64Type();
  auto c64 = [&](int64_t v) -> Value {
    return make<mlir::LLVM::ConstantOp>(b, e.loc, i64, b.getI64IntegerAttr(v));
  };
  llvm::SmallVector<Value> operands;
  llvm::SmallVector<Value> sizes(e.type.getNumInputs());
  unsigned arg = 0;
  for (unsigned i = 0; i < e.type.getNumInputs(); ++i) {
    Type t = e.type.getInput(i);
    if (e.argErased[i]) {
      // A spec-only field's buffer (ADR 0041) is never read or written,
      // so it is an empty descriptor.
      if (mlir::isa<mlir::MemRefType>(t)) {
        Value null = make<mlir::LLVM::ZeroOp>(
            b, e.loc, mlir::LLVM::LLVMPointerType::get(ctx));
        operands.append({null, null, c64(0), c64(0), c64(1)});
        continue;
      }
      operands.push_back(make<mlir::LLVM::ConstantOp>(
          b, e.loc, t, b.getIntegerAttr(t, 0)));
      continue;
    }
    if (auto m = mlir::dyn_cast<mlir::MemRefType>(t)) {
      // The memref descriptor: allocated and aligned pointers, offset,
      // size and stride.
      // C passes as many elements as the type fixes, or as the
      // `requires` asks for at least (#679), so the pointer is that many
      // bytes that can be read, and not null.
      int64_t least = m.isDynamicDim(0) ? e.minLength[i] : m.getDimSize(0);
      unsigned bits = m.getElementType().isIntOrFloat()
                          ? m.getElementType().getIntOrFloatBitWidth()
                          : 0;
      if (least > 0 && bits % 8 == 0 && bits > 0)
        entry.setArgAttr(arg,
                         mlir::LLVM::LLVMDialect::getDereferenceableAttrName(),
                         b.getI64IntegerAttr(least * (bits / 8)));
      Value data = block->getArgument(arg++);
      Value size = e.lengthOf[i] >= 0 ? sizes[e.lengthOf[i]]
                   : m.isDynamicDim(0) ? block->getArgument(arg++)
                                       : c64(m.getDimSize(0));
      sizes[i] = size;
      operands.append({data, data, c64(0), size, c64(1)});
      continue;
    }
    if (int64_t some = e.argOneAddress[i]; some >= 0) {
      // Zero is the constructor without a payload, whose reference slot
      // no code reads, so the address goes in it either way.
      Value address = block->getArgument(arg++);
      Value null = make<mlir::LLVM::ZeroOp>(b, e.loc, ptrType);
      Value absent = make<mlir::LLVM::ICmpOp>(
          b, e.loc, mlir::LLVM::ICmpPredicate::eq, address, null);
      auto tagOf = [&](int64_t v) -> Value {
        return make<mlir::LLVM::ConstantOp>(b, e.loc, t,
                                            b.getIntegerAttr(t, v));
      };
      operands.push_back(make<mlir::LLVM::SelectOp>(
          b, e.loc, absent, tagOf(1 - some), tagOf(some)));
      operands.push_back(address);
      ++i;
      continue;
    }
    if (auto ext = extAttr(t, e.argSigned[i]))
      entry.setArgAttr(arg, *ext, b.getUnitAttr());
    operands.push_back(block->getArgument(arg++));
  }
  auto call = make<mlir::LLVM::CallOp>(b, e.loc, internal, operands);
  if (e.abiC)
    markCEntry(entry, e);
  // The result `i` as C sees it: an `option` of a reference is its
  // reference when the tag is the constructor's that carries it, and zero
  // otherwise.
  auto cResult = [&](unsigned i) -> Value {
    auto part = [&](unsigned j) -> Value {
      if (e.type.getNumResults() == 1)
        return call.getResult();
      return make<mlir::LLVM::ExtractValueOp>(
          b, e.loc, call.getResult(), llvm::ArrayRef<int64_t>{int64_t(j)});
    };
    Value v = part(i);
    int64_t some = e.resultOneAddress[i];
    if (some < 0)
      return v;
    Type tagType = e.type.getResult(i);
    Value present = make<mlir::LLVM::ICmpOp>(
        b, e.loc, mlir::LLVM::ICmpPredicate::eq, v,
        make<mlir::LLVM::ConstantOp>(b, e.loc, tagType,
                                     b.getIntegerAttr(tagType, some)));
    Value null = make<mlir::LLVM::ZeroOp>(b, e.loc, ptrType);
    return make<mlir::LLVM::SelectOp>(b, e.loc, present, part(i + 1), null);
  };
  if (outStruct) {
    // Each field at its C offset: aligned to its own size.
    Value out = block->getArgument(arg);
    unsigned offset = 0;
    for (unsigned i : kept) {
      Type t = e.type.getResult(i);
      llvm::SmallVector<Type, 1> c;
      cArgTypes(t, ctx, c);
      // An address is 64 bits on both targets (ADR 0049).
      unsigned width = e.resultOneAddress[i] >= 0 ||
                               mlir::isa<mlir::LLVM::LLVMPointerType>(c[0])
                           ? 64
                           : c[0].getIntOrFloatBitWidth();
      unsigned size = width <= 8 ? 1 : width / 8;
      offset = (offset + size - 1) / size * size;
      Value field = cResult(i);
      if (width == 1)
        field = make<mlir::LLVM::ZExtOp>(b, e.loc, b.getI8Type(), field);
      Value at = make<mlir::LLVM::GEPOp>(
          b, e.loc, mlir::LLVM::LLVMPointerType::get(ctx), b.getI8Type(), out,
          llvm::ArrayRef<mlir::LLVM::GEPArg>{int32_t(offset)});
      make<mlir::LLVM::StoreOp>(b, e.loc, field, at);
      offset += size;
    }
    make<mlir::LLVM::ReturnOp>(b, e.loc, mlir::ValueRange{});
  } else if (kept.size() == 1) {
    if (e.resultOneAddress[kept[0]] < 0)
      if (auto ext = extAttr(e.type.getResult(kept[0]), e.resultSigned))
        entry.setResultAttr(0, *ext, b.getUnitAttr());
    make<mlir::LLVM::ReturnOp>(b, e.loc, cResult(kept[0]));
  } else {
    make<mlir::LLVM::ReturnOp>(b, e.loc, mlir::ValueRange{});
  }
  return mlir::success();
}

}  // namespace

// The largest loop, in operations times iterations, that MLIR unrolls in
// full. Past it, LLVM's unroller, which knows the target, decides.
static constexpr int64_t kFullUnrollBudget = 64;

// Folds, propagates and hoists while the loops are still `scf.for`, before
// LLVM sees the module (Dean, 2026-11-30). LLVM's -O3 does much of this
// again, but here a loop's trip count and its bounds are still one op, so a
// constant trip count is known exactly and a short loop is unrolled whole;
// what folds then reaches LLVM already folded. Every pass here keeps IEEE
// semantics: a folded float operation is computed in APFloat with the
// operation's own rounding, so it gives the bits the machine would.
// SCCP looks into the functions a call reaches, so it is left out when a
// function may be redefined under its callers.
static LogicalResult optimiseBeforeLLVM(mlir::ModuleOp module,
                                        bool redefinable) {
  mlir::MLIRContext *ctx = module.getContext();
  mlir::PassManager first(ctx);
  first.addPass(mlir::createCanonicalizerPass());
  if (!redefinable)
    first.addPass(mlir::createSCCPPass());
  first.addPass(mlir::createCSEPass());
  first.addPass(mlir::createLoopInvariantCodeMotionPass());
  first.addPass(mlir::createControlFlowSinkPass());
  if (mlir::failed(first.run(module)))
    return mlir::failure();

  // Innermost loops first, so an outer loop's size counts its unrolled body.
  llvm::SmallVector<mlir::scf::ForOp> loops;
  module.walk<mlir::WalkOrder::PostOrder>(
      [&](mlir::scf::ForOp loop) { loops.push_back(loop); });
  for (mlir::scf::ForOp loop : loops) {
    std::optional<llvm::APInt> trips = loop.getStaticTripCount();
    if (!trips || trips->getActiveBits() > 32)
      continue;
    int64_t ops = 0;
    // What only the debugger reads does not count: -g changes no code.
    loop.getBody()->walk(
        [&](mlir::Operation *op) { ops += !mlir::isa<DebugLocalOp>(op); });
    if (trips->getZExtValue() * ops > kFullUnrollBudget)
      continue;
    // A loop that cannot be unrolled is left for LLVM, not an error.
    (void)mlir::loopUnrollFull(loop);
  }

  mlir::PassManager second(ctx);
  second.addPass(mlir::createCanonicalizerPass());
  second.addPass(mlir::createCSEPass());
  return second.run(module);
}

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
    auto take = [&](mlir::Operation *on) {
      if (auto t = on->getAttrOfType<mlir::ArrayAttr>("pia.trusted")) {
        items.append(t.begin(), t.end());
        return true;
      }
      return false;
    };
    if (op->hasAttr("pia.goal")) {
      if (!op->hasAttr("pia.proved"))
        return Class::Unproved;
      return take(op) ? Class::Trusted : Class::Proved;
    }
    auto fn = op->getParentOfType<mlir::func::FuncOp>();
    return fn && take(fn) ? Class::Trusted : Class::Proved;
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
    for (auto e : pairs.getAsRange<mlir::DictionaryAttr>()) {
      int64_t x = e.getAs<mlir::IntegerAttr>("a").getInt();
      int64_t y = e.getAs<mlir::IntegerAttr>("b").getInt();
      if (byTag.lookup(x).empty() || byTag.lookup(y).empty())
        continue;
      apart[x].insert(scopeOf(y));
      apart[y].insert(scopeOf(x));
      auto ids = e.getAs<mlir::ArrayAttr>("goals");
      record("disjoint", Class::Proved, {}, ids.getValue(),
             byTag[y].front()->getLoc(), fn, std::nullopt);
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
      Class c = Class::Proved;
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
      record("independent", c, {}, ids, l.getLoc(), fn, std::nullopt);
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
      if (keeps(c)) {
        mlir::OpBuilder at(op);
        op.getConditionMutable().assign(make<mlir::arith::ConstantOp>(
            at, op.getLoc(), at.getBoolAttr(arms[0] == 1)));
      }
      record("unreachable", c, items, ids, op.getLoc(), fn, std::nullopt);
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
      Class c = Class::Proved;
      if (callee->hasAttr("pia.extern")) {
        c = Class::Trusted;
        items.push_back(b.getStringAttr(cat("the contract of the extern '",
                                            callee.getSymName().str(), "'")));
      } else if (callee->hasAttr("pia.trusted_contract")) {
        c = Class::Trusted;
        items.push_back(
            b.getStringAttr(cat("the contract of '", callee.getSymName().str(),
                                "', trusted in its module")));
      }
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

// `noalias` on the pointers of each buffer argument IRGen marked
// `pia.apart` (#644): every call proved that it shares no storage with any
// buffer the callee may write, which is what LLVM's `noalias` promises, so
// loops over it need no runtime overlap checks. A memref of rank r is
// 3 + 2r arguments in LLVM's dialect, the allocated and aligned pointers
// first; anything else is one. A function whose arguments do not add up is
// left alone.
template <typename Apart>
static void markNoAlias(mlir::ModuleOp module,
                        const std::vector<std::pair<std::string, Apart>> &fns) {
  for (const auto &[name, a] : fns) {
    auto lf = module.lookupSymbol<mlir::LLVM::LLVMFuncOp>(name);
    if (!lf)
      continue;
    llvm::SmallVector<unsigned> start;
    unsigned at = 0;
    for (Type t : a.type.getInputs()) {
      start.push_back(at);
      auto m = mlir::dyn_cast<mlir::MemRefType>(t);
      at += m ? 3 + 2 * m.getRank() : 1;
    }
    if (at != lf.getNumArguments())
      continue;
    mlir::OpBuilder b(module.getContext());
    for (unsigned i : a.args)
      for (unsigned k : {start[i], start[i] + 1})
        if (mlir::isa<mlir::LLVM::LLVMPointerType>(lf.getArgumentTypes()[k]))
          lf.setArgAttr(k, mlir::LLVM::LLVMDialect::getNoAliasAttrName(),
                        b.getUnitAttr());
  }
}

// Gives each LLVM load and store the alias scopes withScopes put in its
// location (#807), and every op its own location back, inside any other
// location too, so debug info never sees them.
static void settleAliases(mlir::ModuleOp module) {
  auto scopesIn = [](Location loc) -> mlir::DictionaryAttr {
    auto fused = mlir::dyn_cast<mlir::FusedLoc>(loc);
    auto d =
        fused
            ? mlir::dyn_cast_or_null<mlir::DictionaryAttr>(fused.getMetadata())
            : nullptr;
    if (!d || fused.getLocations().size() != 1 ||
        !(d.get(kAliasScopes) || d.get(kAccessGroups)))
      return nullptr;
    return d;
  };
  bool any = false;
  module.walk([&](mlir::LLVM::AliasAnalysisOpInterface op) {
    mlir::DictionaryAttr d = scopesIn(op->getLoc());
    if (!d)
      return;
    any = true;
    if (auto scopes = d.getAs<mlir::ArrayAttr>(kAliasScopes)) {
      op.setAliasScopes(scopes);
      op.setNoAliasScopes(d.getAs<mlir::ArrayAttr>(kNoAliasScopes));
    }
  });
  module.walk([&](mlir::LLVM::AccessGroupOpInterface op) {
    if (mlir::DictionaryAttr d = scopesIn(op->getLoc()))
      if (auto groups = d.getAs<mlir::ArrayAttr>(kAccessGroups))
        op.setAccessGroups(groups);
  });
  module.walk(
      [&](mlir::Operation *op) { any = any || scopesIn(op->getLoc()); });
  if (!any)
    return;
  mlir::AttrTypeReplacer strip;
  strip.addReplacement(
      [&](mlir::FusedLoc loc) -> std::optional<mlir::Attribute> {
        if (scopesIn(loc))
          return mlir::LocationAttr(loc.getLocations().front());
        return std::nullopt;
      });
  strip.recursivelyReplaceElementsIn(module, /*replaceAttrs=*/true,
                                     /*replaceLocs=*/true);
}

// Gives each LLVM load the `range` LoadLowering put in its location, and
// the load its own location back.
static void settleRanges(mlir::ModuleOp module) {
  module.walk([](mlir::LLVM::LoadOp load) {
    auto fused = mlir::dyn_cast<mlir::FusedLoc>(load.getLoc());
    auto range = fused ? mlir::dyn_cast_or_null<mlir::LLVM::ConstantRangeAttr>(
                             fused.getMetadata())
                       : nullptr;
    if (!range || fused.getLocations().size() != 1)
      return;
    auto type = mlir::dyn_cast<mlir::IntegerType>(load.getType());
    if (type && type.getWidth() == range.getLower().getBitWidth())
      load.setRangeAttr(range);
    load->setLoc(fused.getLocations().front());
  });
  // A `range` whose width is not its value's, as when a conversion
  // changed how an argument is passed, is dropped: LLVM would reject it.
  auto name = mlir::LLVM::LLVMDialect::getRangeAttrName();
  auto fits = [](Type t, mlir::Attribute a) {
    auto range = mlir::dyn_cast_or_null<mlir::LLVM::ConstantRangeAttr>(a);
    auto type = mlir::dyn_cast<mlir::IntegerType>(t);
    return !a ||
           (range && type && type.getWidth() == range.getLower().getBitWidth());
  };
  for (auto f : module.getOps<mlir::LLVM::LLVMFuncOp>()) {
    for (unsigned i = 0; i < f.getNumArguments(); ++i)
      if (!fits(f.getArgumentTypes()[i], f.getArgAttr(i, name)))
        f.removeArgAttr(i, name);
    auto result = f.getFunctionType().getReturnType();
    if (f.getNumResults() == 1 && !fits(result, f.getResultAttr(0, name)))
      f.removeResultAttr(0, mlir::StringAttr::get(f.getContext(), name));
  }
}

// Drops every argument and result attribute of `f` but LLVM's own.
static void keepOnlyLLVMAttrs(mlir::func::FuncOp f) {
  auto only = [&](mlir::DictionaryAttr d) {
    llvm::SmallVector<mlir::NamedAttribute> kept;
    if (d)
      for (mlir::NamedAttribute a : d)
        if (a.getName().getValue().starts_with("llvm."))
          kept.push_back(a);
    return mlir::DictionaryAttr::get(f.getContext(), kept);
  };
  for (unsigned i = 0; i < f.getNumArguments(); ++i)
    f.setArgAttrs(i, only(f.getArgAttrDict(i)));
  for (unsigned i = 0; i < f.getNumResults(); ++i)
    f.setResultAttrs(i, only(f.getResultAttrDict(i)));
}

// Marks `pia-ends` each function in `ends`: its `ends` fact says the
// proof shows its own loops and recursion end (resolveFacts). What it calls
// is for markEffects, which follows calls across modules when a program is
// linked as one unit, so the mark is kept in bitcode.
static void markEnds(mlir::ModuleOp module, const llvm::StringSet<> &ends) {
  mlir::MLIRContext *ctx = module.getContext();
  auto mark = mlir::StringAttr::get(ctx, kEnds);
  for (auto f : module.getOps<mlir::LLVM::LLVMFuncOp>()) {
    if (f.isExternal() || !ends.contains(f.getSymName()))
      continue;
    llvm::SmallVector<mlir::Attribute> through;
    if (mlir::ArrayAttr old = f.getPassthroughAttr())
      through.append(old.begin(), old.end());
    through.push_back(mark);
    f.setPassthroughAttr(mlir::ArrayAttr::get(ctx, through));
  }
}

std::string hostCpu() {
  llvm::StringRef name = llvm::sys::getHostCPUName();
  if (name.empty() || name == "generic")
    return Options().cpu;
  return name.str();
}

std::string hostFeatures() {
  llvm::SubtargetFeatures features;
  for (const auto &f : llvm::sys::getHostCPUFeatures())
    features.AddFeature(f.getKey(), f.getValue());
  return features.getString();
}

// What MLIR's async lowering loses of a spread when it outlines the body
// into `parallel_compute_fn`: the function it is in, and for the debugger,
// the names of the index and of the values the body reads from that
// function, which become the outlined function's arguments.
struct SpreadNames {
  std::string in; // the enclosing function's symbol
  llvm::SmallVector<mlir::Location> ivs, captures;
};

constexpr llvm::StringLiteral kSpreadTag = "pia.spread";

// The position `tagSpreads` gave the spread a function was made from.
static std::optional<size_t> spreadTag(mlir::Location loc) {
  std::optional<size_t> found;
  loc->walk([&](mlir::Location l) {
    auto f = mlir::dyn_cast<mlir::FusedLoc>(l);
    auto d = f ? mlir::dyn_cast_or_null<mlir::DictionaryAttr>(f.getMetadata())
               : mlir::DictionaryAttr();
    if (auto n =
            d ? d.getAs<mlir::IntegerAttr>(kSpreadTag) : mlir::IntegerAttr()) {
      found = size_t(n.getInt());
      return mlir::WalkResult::interrupt();
    }
    return mlir::WalkResult::advance();
  });
  return found;
}

// Marks each spread's location with its position in `out`, which every
// function the async lowering makes from it inherits, and records its
// names.
static void tagSpreads(mlir::ModuleOp module, std::vector<SpreadNames> &out) {
  mlir::MLIRContext *ctx = module.getContext();
  module.walk([&](mlir::scf::ParallelOp par) {
    SpreadNames n;
    if (auto f = par->getParentOfType<mlir::func::FuncOp>())
      n.in = f.getSymName().str();
    for (mlir::Value iv : par.getInductionVars())
      n.ivs.push_back(iv.getLoc());
    llvm::SetVector<mlir::Value> captures;
    mlir::getUsedValuesDefinedAbove(par.getRegion(), par.getRegion(), captures);
    // The lowering clones the constants the body uses into it first, so
    // they are not arguments.
    for (mlir::Value c : captures)
      if (!mlir::matchPattern(c, mlir::m_Constant()))
        n.captures.push_back(c.getDefiningOp() ? c.getDefiningOp()->getLoc()
                                               : c.getLoc());
    auto tag = mlir::DictionaryAttr::get(
        ctx, {mlir::NamedAttribute(
                 mlir::StringAttr::get(ctx, kSpreadTag),
                 mlir::IntegerAttr::get(mlir::IntegerType::get(ctx, 64),
                                        int64_t(out.size())))});
    par->setLoc(mlir::FusedLoc::get(ctx, {par.getLoc()}, tag));
    out.push_back(std::move(n));
  });
}

// The op of an outlined spread's work loop that computes the spread's
// index, `lb + iv * step` folded as far as the constants allow, or null
// when the index is the loop's own (a range from 0 in steps of 1).
static mlir::Operation *indexOf(mlir::scf::ForOp loop) {
  mlir::Value iv = loop.getInductionVar();
  for (auto add : loop.getBody()->getOps<mlir::arith::AddIOp>())
    for (mlir::Value x : {add.getLhs(), add.getRhs()}) {
      auto mul = x.getDefiningOp<mlir::arith::MulIOp>();
      if (x == iv || (mul && (mul.getLhs() == iv || mul.getRhs() == iv)))
        return add;
    }
  return nullptr;
}

// Names the functions the async lowering made from each spread in `f`
// after it, as a debugger's backtrace or a profiler shows them:
// `f.spread` runs a block of the iterations, and `f.spread.dispatch` and
// `f.spread.task` hand blocks to the runtime's workers. The body gets back
// the names `tagSpreads` recorded: its captures are its arguments after
// the block, bounds and steps, and each index is computed in its work
// loop (indexOf).
static LogicalResult nameSpreads(mlir::ModuleOp module,
                                 llvm::ArrayRef<SpreadNames> spreads) {
  mlir::SymbolTable symbols(module);
  llvm::SmallVector<std::pair<mlir::func::FuncOp, std::string>> renames;
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    llvm::StringRef sym = f.getSymName();
    const char *role = sym.starts_with("parallel_compute_fn") ? ".spread"
                       : sym.starts_with("async_dispatch_fn")
                           ? ".spread.dispatch"
                       : sym.starts_with("async_execute_fn") ? ".spread.task"
                                                             : nullptr;
    std::optional<size_t> at = role ? spreadTag(f.getLoc()) : std::nullopt;
    if (!at || *at >= spreads.size() || spreads[*at].in.empty())
      continue;
    const SpreadNames &n = spreads[*at];
    renames.push_back({f, n.in + role});
    if (!sym.starts_with("parallel_compute_fn"))
      continue;
    size_t loops = n.ivs.size(), first = 2 + 4 * loops;
    if (f.getNumArguments() != first + n.captures.size())
      continue;
    for (auto [i, loc] : llvm::enumerate(n.captures))
      f.getArgument(first + i).setLoc(loc);
    size_t depth = 0;
    f.walk<mlir::WalkOrder::PreOrder>([&](mlir::scf::ForOp loop) {
      if (depth >= loops)
        return mlir::WalkResult::interrupt();
      if (mlir::Operation *at = indexOf(loop))
        at->setLoc(n.ivs[depth]);
      else
        loop.getInductionVar().setLoc(n.ivs[depth]);
      ++depth;
      return mlir::WalkResult::advance();
    });
  }
  for (auto &[f, name] : renames) {
    std::string unique = name;
    for (unsigned k = 1; symbols.lookup(unique); ++k)
      unique = cat(name, ".", k);
    if (mlir::failed(symbols.rename(
            f, mlir::StringAttr::get(module.getContext(), unique))))
      return mlir::failure();
  }
  return mlir::success();
}

std::string defaultCpu(const std::string &triple) {
  llvm::Triple t(triple);
  if (t.isAArch64())
    return t.isOSDarwin() ? kAppleSiliconCpu : "generic";
  if (t.getArch() == llvm::Triple::x86_64)
    return kLinuxX86Cpu;
  return "generic";
}

LogicalResult lowerToLLVM(mlir::ModuleOp module, bool exportsOnly,
                          unsigned optLevel, unsigned vectorBits,
                          unsigned maskedBits, bool debugInfo,
                          bool redefinable) {
  mlir::MLIRContext *ctx = module.getContext();
  loadDialects(*ctx);
  // A caller that did not apply the lowerings, such as the REPL's JIT,
  // compiles every body (ADR 0065).
  if (mlir::failed(applyLowerings(module, /*enabled=*/false)))
    return mlir::failure();
  markLoweringsThatMayNotEnd(module);
  lowerLibCalls(module);
  // A bool is a byte in memory (#1263), before anything vectorises a loop
  // over a buffer of them.
  if (mlir::failed(boolsAsBytes(module)))
    return mlir::failure();
  bool lowered = takeLoweredMark(module);
  // Loops that are elementwise maps become linalg ops (#676), which the
  // lowerings' vectoriser then takes, before the marks it reads are gone.
  if (optLevel > 0 && vectorBits > 0) {
    loadLoweringDialects(*ctx);
    if (raiseLoops(module) > 0)
      lowered = true;
    // Nests of loops that are affine take MLIR's affine path (#675).
    if (vectorizeAffine(module, vectorBits) > 0)
      lowered = true;
  }

  // Read before Pia's attributes are dropped below.
  ThreadedArgs threaded = collectThreaded(module);

  std::vector<Entry> entries;
  struct Apart {
    mlir::func::FuncOp f;
    mlir::FunctionType type;
    llvm::SmallVector<unsigned> args;
  };
  std::vector<Apart> apart;
  for (auto f : llvm::make_early_inc_range(module.getOps<mlir::func::FuncOp>())) {
    Entry e{f.getSymName().str(), cName(f.getSymName()), f.getFunctionType(),
            {}, false, f.getLoc()};
    e.internal = (kInternalPrefix + e.name).str();
    // The name the module's interfaces give it (#204): plain unless they
    // list several overloads of it.
    std::string linkName = f.getSymName().str();
    if (auto n = f->getAttrOfType<mlir::StringAttr>("pia.link_name")) {
      linkName = n.getValue().str();
      e.cname = cName(linkName);
      f->removeAttr("pia.link_name");
    }
    // An exported function's entry point is named by its module unless its
    // interface is `@abi(c)`, and its Pia calling convention stays
    // reachable, for importers, under its link symbol (ADR 0039).
    auto exported =
        f->getAttrOfType<mlir::StringAttr>(PiaDialect::getExportAttrName());
    bool abiC = f->hasAttr(PiaDialect::getAbiCAttrName());
    e.abiC = abiC;
    e.isMain = exportsOnly && abiC && e.name == "main";
    if (exported && !exported.getValue().empty()) {
      if (exportsOnly) {
        e.internal = linkSymbol(exported.getValue(), linkName);
        e.linked = true;
      }
      if (!f->hasAttr(PiaDialect::getAbiCAttrName())) {
        std::string path = exported.getValue().str();
        std::replace(path.begin(), path.end(), '.', '$');
        e.cname = cat("pia$", path, "$", e.cname);
      }
    }
    if (exported) f->removeAttr(PiaDialect::getExportAttrName());
    f->removeAttr(PiaDialect::getAbiCAttrName());
    f->removeAttr("pia.trusted_references");
    if (exportsOnly && !exported && f.isPublic() && !f.isExternal())
      f.setPrivate();
    for (unsigned i = 0; i < f.getNumArguments(); ++i) {
      e.argSigned.push_back(static_cast<bool>(f.getArgAttr(i, kSigned)));
      auto shared = f.getArgAttrOfType<mlir::IntegerAttr>(
          i, PiaDialect::getLengthOfAttrName());
      e.lengthOf.push_back(shared ? int(shared.getInt()) : -1);
      e.argErased.push_back(static_cast<bool>(f.getArgAttr(i, kErased)));
      auto one = f.getArgAttrOfType<mlir::IntegerAttr>(
          i, PiaDialect::getOneAddressAttrName());
      e.argOneAddress.push_back(one ? one.getInt() : -1);
      // Only while the arguments are still the ones resolveFacts saw:
      // splitting a slice of records into its fields renumbers them.
      auto least = f->getAttrOfType<mlir::DenseI64ArrayAttr>(kMinLength);
      e.minLength.push_back(least &&
                                    least.size() == int64_t(f.getNumArguments())
                                ? least.asArrayRef()[i]
                                : 0);
    }
    f->removeAttr(kMinLength);
    for (unsigned i = 0; i < f.getNumResults(); ++i) {
      e.resultErased.push_back(static_cast<bool>(f.getResultAttr(i, kErased)));
      auto one = f.getResultAttrOfType<mlir::IntegerAttr>(
          i, PiaDialect::getOneAddressAttrName());
      e.resultOneAddress.push_back(one ? one.getInt() : -1);
    }
    // The one result C sees, if there is one.
    llvm::SmallVector<unsigned> seen;
    for (unsigned i = 0; i < f.getNumResults(); ++i)
      if (!e.resultErased[i]) seen.push_back(i);
    e.resultSigned = seen.size() == 1 &&
                     static_cast<bool>(f.getResultAttr(seen[0], kSigned));
    // The buffers every call proved apart (#644), which become `noalias`
    // once the function is in LLVM's dialect.
    if (auto marks = f->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.apart")) {
      // The number of parameters IRGen saw, then the buffers' indices:
      // if the count changed, the indices may no longer name the buffers.
      llvm::ArrayRef<int64_t> m = marks.asArrayRef();
      llvm::SmallVector<unsigned> marked;
      if (!m.empty() && m[0] == int64_t(f.getNumArguments()))
        for (int64_t i : m.drop_front())
          if (mlir::isa<mlir::MemRefType>(f.getArgumentTypes()[i]))
            marked.push_back(unsigned(i));
      // Only once `resolveFacts` has checked that the overlap goals were
      // proved, which removes `pia.apart_name` (ADR 0098).
      if (!marked.empty() && !f.isExternal() && !f->hasAttr("pia.apart_name"))
        apart.push_back({f, f.getFunctionType(), std::move(marked)});
      f->removeAttr("pia.apart_name");
      f->removeAttr("pia.apart");
    }
    // Pia's own attributes have no meaning in LLVM IR. A C declaration's
    // are LLVM's: the extensions C expects (#55). So are the `range`s
    // resolveFacts kept (#680).
    if (f->hasAttr("pia.c")) {
      f->removeAttr("pia.c");
    } else {
      keepOnlyLLVMAttrs(f);
    }
    if (f.isExternal() || !f.isPublic()) continue;
    // A recursive value (ADR 0047) has no C type yet: a function that
    // takes or returns one by value has no entry point, and C passes a
    // buffer of them instead.
    auto byValue = [](Type t) { return mlir::isa<mlir::LLVM::LLVMStructType>(t); };
    if (llvm::any_of(f.getFunctionType().getInputs(), byValue) ||
        llvm::any_of(f.getFunctionType().getResults(), byValue)) {
      // A module's export keeps its link symbol, for importers.
      if (!e.linked) {
        f.setPrivate();
        continue;
      }
      e.noC = true;
    }
    // Where every function gets an entry, as in the REPL, one that returns
    // a buffer, such as a box's `take`, has no C type yet; Pia code still
    // calls it, by its internal name.
    // So does a module's export that returns one, such as Pia.Sys.Pages'
    // `map`, unless its interface is `@abi(c)`: importers call it by its
    // link symbol.
    if ((!exportsOnly || (e.linked && !abiC)) &&
        llvm::any_of(f.getFunctionType().getResults(),
                     llvm::IsaPred<mlir::MemRefType>))
      e.noC = true;
    if (mlir::failed(mlir::SymbolTable::replaceAllSymbolUses(
            f, mlir::StringAttr::get(ctx, e.internal), module)))
      return mlir::failure();
    f.setSymName(e.internal);
    f.setPrivate();
    entries.push_back(std::move(e));
  }

  // -O0 keeps the program as written, for debugging and for tests that
  // read the IR. The entries that call the exports are made below, so
  // until then a private export looks like one nobody calls: SCCP would
  // take its body for dead and leave its calls out when it decides that an
  // argument is always one constant (#1821).
  if (optLevel > 0) {
    llvm::SmallVector<mlir::func::FuncOp> exports;
    for (const Entry &e : entries)
      if (auto f = module.lookupSymbol<mlir::func::FuncOp>(e.internal))
        exports.push_back(f);
    for (mlir::func::FuncOp f : exports)
      f.setPublic();
    if (mlir::failed(optimiseBeforeLLVM(module, redefinable)))
      return mlir::failure();
    for (mlir::func::FuncOp f : exports)
      f.setPrivate();
  }
  // An export with more than a few words of inout records also gets a
  // by-reference entry, its link symbol and `$ref`, which importers call
  // instead (#1153): the by-value entry stays, for C, for function values
  // and for importers built without optimisation. It is made at every
  // optimisation level, so that any importer finds it.
  std::vector<std::string> refEntries;
  llvm::StringSet<> forced;
  for (const Entry &e : entries) {
    if (!e.linked)
      continue;
    auto f = module.lookupSymbol<mlir::func::FuncOp>(e.internal);
    if (!f || f.isExternal())
      continue;
    auto it = threaded.find(f.getOperation());
    if (it == threaded.end() ||
        !hasByReferenceEntry(f.getFunctionType(), it->second.args))
      continue;
    auto ref = f.clone();
    std::string name = e.internal + byReferenceSuffix().str();
    ref.setSymName(name);
    ref.setPrivate();
    module.insert(std::next(mlir::Block::iterator(f)), ref);
    // Copied first: adding a key can move the map's values, and an entry
    // whose list was lost would keep passing by value under the name that
    // importers call by reference (#1815).
    Threaded back = it->second;
    threaded[ref.getOperation()] = std::move(back);
    // The module's own calls, recursion in the clone included, go by
    // reference too; a use as a function value keeps the by-value entry.
    if (auto uses = mlir::SymbolTable::getSymbolUses(f, module))
      for (const mlir::SymbolTable::SymbolUse &use : *uses)
        if (auto call = mlir::dyn_cast<mlir::func::CallOp>(use.getUser()))
          call.setCallee(ref.getSymName());
    // The by-value entry calls the by-reference one.
    mlir::Block &body = f.getBody().front();
    while (!f.getBody().hasOneBlock())
      f.getBody().back().erase();
    body.clear();
    mlir::OpBuilder b = mlir::OpBuilder::atBlockEnd(&body);
    llvm::SmallVector<mlir::Value> args(body.getArguments().begin(),
                                        body.getArguments().end());
    auto call = make<mlir::func::CallOp>(b, f.getLoc(), ref.getSymName(),
                                         ref.getResultTypes(), args);
    make<mlir::func::ReturnOp>(b, f.getLoc(), call.getResults());
    refEntries.push_back(name);
    forced.insert(name);
  }

  // Large threaded values go by reference between the module's own
  // functions (#1021), and to another module's by-reference entries; C
  // still calls the entries by value. Without optimisation only the
  // by-reference entries are made.
  {
    llvm::StringSet<> fixed;
    for (const Entry &e : entries)
      fixed.insert(e.internal);
    if (optLevel == 0)
      for (auto f : module.getOps<mlir::func::FuncOp>())
        if (!forced.contains(f.getSymName()))
          fixed.insert(f.getSymName());
    auto moved = passByReference(module, threaded, fixed, forced);
    for (Apart &a : apart) {
      auto it = moved.find(a.f.getOperation());
      if (it == moved.end())
        continue;
      llvm::SmallVector<unsigned> args;
      for (unsigned i : a.args)
        if (it->second[i] >= 0)
          args.push_back(unsigned(it->second[i]));
      a.args = std::move(args);
      a.type = a.f.getFunctionType();
    }
  }

  mlir::PassManager pm(ctx);
  // A spread runs on MLIR's async runtime, a trusted v0 (ADR 0060): the
  // range is split into blocks, at least one iteration each, on as many
  // workers as the runtime has.
  bool parallel = false;
  module.walk([&](mlir::scf::ParallelOp) { parallel = true; });
  if (parallel) {
    mlir::AsyncParallelForPassOptions par;
    par.asyncDispatch = true;
    par.numWorkerThreads = -1;
    par.minTaskSize = 1;
    std::vector<SpreadNames> spreads;
    tagSpreads(module, spreads);
    mlir::PassManager outline(ctx);
    outline.addPass(mlir::createAsyncParallelForPass(par));
    outline.addPass(mlir::createAsyncToAsyncRuntimePass());
    if (mlir::failed(outline.run(module)) ||
        mlir::failed(nameSpreads(module, spreads)))
      return mlir::failure();
    pm.addPass(mlir::createAsyncRuntimeRefCountingPass());
    pm.addPass(mlir::createAsyncRuntimeRefCountingOptPass());
    pm.addPass(mlir::createConvertAsyncToLLVMPass());
  }
  // What a lowering's MLIR uses beyond the core dialects goes down to them
  // first (ADR 0065).
  if (lowered) {
    vectorizeLinalg(module, vectorBits, maskedBits);
    addLoweringPasses(pm);
  }
  pm.addPass(mlir::createSCFToControlFlowPass());
  pm.addPass(mlir::createConvertControlFlowToLLVMPass());
  // `math.sqrt` and the rest of `math` that library rules use (ADR 0078)
  // are LLVM intrinsics, one instruction each.
  pm.addPass(mlir::createConvertMathToLLVMPass());
  pm.addPass(mlir::createArithToLLVMConversionPass());
  pm.addPass(mlir::createConvertIndexToLLVMPass());
  pm.addPass(mlir::createFinalizeMemRefToLLVMConversionPass());
  pm.addPass(mlir::createConvertFuncToLLVMPass());
  pm.addPass(mlir::createReconcileUnrealizedCastsPass());
  std::vector<std::pair<std::string, Apart>> apartByName;
  for (Apart &a : apart)
    apartByName.push_back({a.f.getSymName().str(), std::move(a)});
  apart.clear();
  // The functions whose `ends` fact `resolveFacts` kept and whose body no
  // lowering may keep from ending, by the names they now have, with the C
  // entry point of each, which only calls it.
  llvm::StringSet<> ends;
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    bool mayNotEnd = static_cast<bool>(f->removeAttr(kMayNotEnd));
    if (f->removeAttr(kFact) && !mayNotEnd)
      ends.insert(f.getSymName());
  }
  for (const Entry &e : entries)
    if (ends.contains(e.internal))
      ends.insert(e.cname);
  // An export's by-value entry only calls its by-reference one, which has
  // the source's frame.
  std::vector<StackMark> stacks = takeStackMarks(module);
  PiaSignatures piaSigs = collectPiaSignatures(module);
  if (mlir::failed(pm.run(module))) return mlir::failure();
  // One global per instance of a generic type's static in the program,
  // however many objects define it (ADR 0120, section 2).
  for (auto g : module.getOps<mlir::LLVM::GlobalOp>())
    if (g.getSymName().starts_with(kStaticPrefix))
      g.setLinkage(mlir::LLVM::Linkage::WeakODR);
  settleAliases(module);
  settleRanges(module);
  markNoAlias(module, apartByName);
  defineBoxDescriptors(module);

  std::map<std::string, std::string> cNames;
  for (const Entry &e : entries) {
    auto [it, fresh] = cNames.emplace(e.cname, e.name);
    if (!fresh || (e.cname != e.name &&
                   module.lookupSymbol((kInternalPrefix + e.cname).str())))
      return mlir::emitError(e.loc)
             << "the C entry point of '" << e.name << "' would be named '"
             << e.cname << "', which another function already uses";
  }
  // A module's private functions are internal to its object file
  // (ADR 0039), so LLVM may inline them and drop the ones nothing calls.
  if (exportsOnly)
    for (auto f : module.getOps<mlir::LLVM::LLVMFuncOp>())
      if (!f.isExternal() && f.isPrivate()) {
        f.setLinkage(mlir::LLVM::Linkage::Internal);
        f.setSymVisibility(std::nullopt);
      }
  for (const Entry &e : entries) {
    if (!e.noC &&
        mlir::failed(e.isMain ? buildMain(module, e) : buildEntry(module, e)))
      return mlir::failure();
    auto internal = module.lookupSymbol<mlir::LLVM::LLVMFuncOp>(e.internal);
    if (e.linked) {
      internal.setLinkage(mlir::LLVM::Linkage::External);
      internal.setSymVisibility(std::nullopt);
      continue;
    }
    internal.setLinkage(mlir::LLVM::Linkage::Internal);
    internal.setSymVisibility(std::nullopt);
  }
  for (const std::string &name : refEntries)
    if (auto ref = module.lookupSymbol<mlir::LLVM::LLVMFuncOp>(name)) {
      ref.setLinkage(mlir::LLVM::Linkage::External);
      ref.setSymVisibility(std::nullopt);
    }
  // Each slice a Pia function takes or returns crosses the call as two
  // words (#1160), once the C entry points, which keep their own
  // conventions, are built.
  slimSlices(module, piaSigs);
  markEnds(module, ends);
  putStackMarks(module, stacks);
  // Last, once every function exists and has its final linkage.
  if (debugInfo)
    addDebugScopes(module, optLevel > 0);
  return mlir::success();
}

namespace {

// The features x86-64-v3 adds to x86-64-v2, which an x86_64 CPU must have.
constexpr const char *kX86V3Features =
    "+avx2,+bmi,+bmi2,+f16c,+fma,+lzcnt,+movbe";

std::unique_ptr<llvm::TargetMachine> targetMachine(const Options &options,
                                                   std::string &error) {
  static bool initialised = [] {
    llvm::InitializeAllTargetInfos();
    llvm::InitializeAllTargets();
    llvm::InitializeAllTargetMCs();
    llvm::InitializeAllAsmPrinters();
    // `@ordered` is inline assembly, which the integrated assembler parses,
    // as is `.debug_pia_facts` (DebugInfo.cpp), module assembly.
    llvm::InitializeAllAsmParsers();
    return true;
  }();
  (void)initialised;
  llvm::Triple triple(options.triple);
  const llvm::Target *target = llvm::TargetRegistry::lookupTarget(triple, error);
  if (!target) return nullptr;
  // -O3, the default, is the backend's aggressive level too: more
  // scheduling and register allocation effort for faster code (Dean,
  // 2026-11-30).
  llvm::CodeGenOptLevel level =
      options.optLevel == 0   ? llvm::CodeGenOptLevel::None
      : options.optLevel >= 3 ? llvm::CodeGenOptLevel::Aggressive
                              : llvm::CodeGenOptLevel::Default;
  // Floats are strict IEEE 754 by default (ADR 0004, ADR 0012). LLVM fuses
  // a multiply and an add into an FMA only when both carry the `contract`
  // fast-math flag, which IRGen never sets, and it never flushes
  // subnormals unless a function asks for it.
  // A CPU the backend does not know would only be a warning from LLVM,
  // which then builds for a target with no features: on AArch64 that has
  // no FP or SIMD, so every float operation becomes a soft-float call
  // (#882). Asking a subtarget with no CPU named does not warn.
  std::unique_ptr<llvm::MCSubtargetInfo> probe(
      target->createMCSubtargetInfo(triple, "", ""));
  if (probe && !probe->isCPUStringValid(options.cpu)) {
    error = cat("'", options.cpu, "' is not a CPU of ", options.triple,
                " (name one with --cpu, or leave --cpu out for the target's "
                "default, ",
                defaultCpu(options.triple), ")");
    return nullptr;
  }
  std::unique_ptr<llvm::TargetMachine> tm(target->createTargetMachine(
      triple, options.cpu, options.features, llvm::TargetOptions(),
      llvm::Reloc::PIC_, std::nullopt, level));
  if (!tm) {
    error = cat("cannot create a target machine for ", options.triple);
    return nullptr;
  }
  // x86-64-v3 is the oldest x86_64 CPU Pia supports (ADR 0049): the
  // vectoriser and the cost model assume AVX2, so code for an older CPU
  // would be slower than promised, or would not run on the machine it was
  // compiled for.
  if (triple.getArch() == llvm::Triple::x86_64 &&
      !tm->getMCSubtargetInfo().checkFeatures(kX86V3Features)) {
    error = cat("the x86_64 CPU '", options.cpu,
                "' is older than x86-64-v3, the oldest Pia supports (it needs "
                "AVX2, BMI1, BMI2, F16C, FMA, LZCNT and MOVBE)");
    return nullptr;
  }
  return tm;
}

}  // namespace

std::string witnessSymbol(const std::string &module, const std::string &iface,
                          llvm::StringRef text) {
  std::array<uint8_t, 32> hash = llvm::SHA256::hash(
      llvm::ArrayRef<uint8_t>(text.bytes_begin(), text.bytes_end()));
  // RFC 4648 base32 of the first 16 bytes, lowercase, without padding.
  static constexpr char kAlphabet[] = "abcdefghijklmnopqrstuvwxyz234567";
  std::string code;
  unsigned buffer = 0, bits = 0;
  for (size_t i = 0; i < 16; ++i) {
    buffer = (buffer << 8) | hash[i];
    bits += 8;
    for (; bits >= 5; bits -= 5)
      code += kAlphabet[(buffer >> (bits - 5)) & 31];
  }
  if (bits > 0)
    code += kAlphabet[(buffer << (5 - bits)) & 31];
  // Dots become '$', as in link symbols (`__pia$Image$Pixels$mix`).
  std::string path = module;
  std::replace(path.begin(), path.end(), '.', '$');
  return cat("pia$w$", path, "$", iface, "$", code);
}

namespace {

// Defines the witnesses the module provides and references the ones it
// requires. A reference is a pointer kept by llvm.used, so neither the
// optimiser nor the linker's dead stripping can drop it: the linker, or
// dyld for a shared library, must find the exact hash it names.
void addWitnesses(llvm::Module &m, const Options &options) {
  llvm::Type *byte = llvm::Type::getInt8Ty(m.getContext());
  std::vector<llvm::GlobalValue *> used;
  for (const std::string &name : options.providedWitnesses) {
    if (m.getNamedGlobal(name))
      continue;
    auto *w = new llvm::GlobalVariable(m, byte, /*isConstant=*/true,
                                       llvm::GlobalValue::ExternalLinkage,
                                       llvm::ConstantInt::get(byte, 0), name);
    used.push_back(w);
  }
  for (const std::string &name : options.requiredWitnesses) {
    llvm::GlobalVariable *w = m.getNamedGlobal(name);
    if (!w)
      w = new llvm::GlobalVariable(m, byte, /*isConstant=*/true,
                                   llvm::GlobalValue::ExternalLinkage, nullptr,
                                   name);
    auto *ref = new llvm::GlobalVariable(
        m, llvm::PointerType::getUnqual(m.getContext()), /*isConstant=*/true,
        llvm::GlobalValue::PrivateLinkage, w, cat("pia$uses$", name.substr(6)));
    used.push_back(ref);
  }
  // The certificate, read by `pia-cert` from the object, never by code.
  if (!options.certificate.empty()) {
    llvm::Constant *bytes = llvm::ConstantDataArray::getString(
        m.getContext(), options.certificate, /*AddNull=*/false);
    auto *cert = new llvm::GlobalVariable(
        m, bytes->getType(), /*isConstant=*/true,
        llvm::GlobalValue::PrivateLinkage, bytes, kCertGlobal);
    cert->setSection(cert::sectionFor(options.triple));
    cert->setAlignment(llvm::Align(4));
    used.push_back(cert);
  }
  if (!used.empty())
    llvm::appendToUsed(m, used);
}

// Populates embedded binary blobs (ADR 0070) directly as LLVM
// ConstantDataArrays, bypassing per-element MLIR attributes.
void addEmbeds(llvm::Module &m, const Options &options) {
  if (options.embeds.empty())
    return;
  llvm::LLVMContext &ctx = m.getContext();
  std::vector<llvm::GlobalValue *> used;
  for (const syntax::EmbeddedBlob &blob : options.embeds) {
    llvm::GlobalVariable *g = m.getNamedGlobal(blob.symbol);
    if (!g && !blob.isExternal && blob.section.empty())
      continue;
    llvm::Constant *data =
        llvm::ConstantDataArray::get(ctx, llvm::ArrayRef<uint8_t>(blob.bytes));
    auto linkage = blob.isExternal ? llvm::GlobalValue::ExternalLinkage
                                   : llvm::GlobalValue::PrivateLinkage;
    if (g) {
      g->setInitializer(data);
      g->setConstant(true);
      g->setLinkage(linkage);
    } else {
      g = new llvm::GlobalVariable(m, data->getType(), /*isConstant=*/true,
                                   linkage, data, blob.symbol);
    }
    g->setAlignment(llvm::Align(blob.align));
    if (!blob.section.empty()) {
      g->setSection(blob.section);
      used.push_back(g);
    }
    if (blob.emitLenSymbol) {
      std::string lenName = cat(blob.symbol, "_len");
      if (!m.getNamedGlobal(lenName)) {
        llvm::Type *i64 = llvm::Type::getInt64Ty(ctx);
        auto *lenVar = new llvm::GlobalVariable(
            m, i64, /*isConstant=*/true, llvm::GlobalValue::ExternalLinkage,
            llvm::ConstantInt::get(i64, blob.bytes.size()), lenName);
        lenVar->setAlignment(llvm::Align(8));
      }
    }
  }
  if (!used.empty())
    llvm::appendToUsed(m, used);
}

} // namespace

namespace {

bool isAtomicOp(mlir::Operation *op) {
  if (auto l = mlir::dyn_cast<mlir::LLVM::LoadOp>(op))
    return l.getOrdering() != mlir::LLVM::AtomicOrdering::not_atomic;
  if (auto s = mlir::dyn_cast<mlir::LLVM::StoreOp>(op))
    return s.getOrdering() != mlir::LLVM::AtomicOrdering::not_atomic;
  return mlir::isa<mlir::LLVM::AtomicRMWOp, mlir::LLVM::AtomicCmpXchgOp>(op);
}

bool isAtomic(const llvm::Instruction &i) {
  if (auto *l = llvm::dyn_cast<llvm::LoadInst>(&i))
    return l->isAtomic();
  if (auto *s = llvm::dyn_cast<llvm::StoreInst>(&i))
    return s->isAtomic();
  return llvm::isa<llvm::AtomicRMWInst, llvm::AtomicCmpXchgInst>(&i);
}

// The `pia.tso` tag of each atomic access in the LLVM dialect, in the
// order translation emits them: function by function, block by block.
// An access that does not rely on TSO has an empty tag.
std::vector<std::string> tsoSources(mlir::ModuleOp module) {
  std::vector<std::string> out;
  module.walk([&](mlir::LLVM::LLVMFuncOp f) {
    for (mlir::Block &b : f.getBody())
      for (mlir::Operation &op : b) {
        if (!isAtomicOp(&op))
          continue;
        auto tag = op.getAttrOfType<mlir::StringAttr>(kTsoAttr);
        out.push_back(tag ? tag.getValue().str() : "");
      }
  });
  return out;
}

// Carries the tags over to the LLVM instructions as `!pia.tso` metadata,
// which inlining and unrolling copy with them. `tagged` gets every source
// location tagged.
bool tagTsoAccesses(llvm::Module &m, const std::vector<std::string> &tso,
                    std::set<std::string> &tagged, std::string &error) {
  if (llvm::none_of(tso, [](const std::string &t) { return !t.empty(); }))
    return true;
  size_t next = 0;
  for (llvm::Function &f : m)
    for (llvm::Instruction &i : llvm::instructions(f)) {
      if (!isAtomic(i))
        continue;
      if (next == tso.size()) {
        error = "internal error: more atomic instructions than atomic ops";
        return false;
      }
      const std::string &tag = tso[next++];
      if (tag.empty())
        continue;
      i.setMetadata("pia.tso", llvm::MDNode::get(
                                   m.getContext(),
                                   llvm::MDString::get(m.getContext(), tag)));
      tagged.insert(tag);
    }
  if (next != tso.size()) {
    error = "internal error: fewer atomic instructions than atomic ops";
    return false;
  }
  return true;
}

// After optimisation, every access an item relying on TSO made must still
// be at least acquire or release, and every source location tagged before
// must still have one, so an access the optimiser weakened, merged or
// deleted is noticed. A copy made by inlining is checked like the
// original. The check may be stricter than the proof needs, never weaker.
bool checkTso(llvm::Module &m, const std::set<std::string> &tagged,
              std::string &error) {
  if (tagged.empty())
    return true;
  std::set<std::string> seen;
  for (llvm::Function &f : m)
    for (llvm::Instruction &i : llvm::instructions(f)) {
      llvm::MDNode *md = i.getMetadata("pia.tso");
      if (!md || md->getNumOperands() != 1)
        continue;
      auto *s = llvm::dyn_cast<llvm::MDString>(md->getOperand(0));
      if (!s)
        continue;
      std::string where = s->getString().str();
      llvm::AtomicOrdering o = llvm::AtomicOrdering::NotAtomic;
      if (auto *l = llvm::dyn_cast<llvm::LoadInst>(&i))
        o = l->getOrdering();
      else if (auto *st = llvm::dyn_cast<llvm::StoreInst>(&i))
        o = st->getOrdering();
      else if (auto *r = llvm::dyn_cast<llvm::AtomicRMWInst>(&i))
        o = r->getOrdering();
      else if (auto *c = llvm::dyn_cast<llvm::AtomicCmpXchgInst>(&i))
        o = c->getSuccessOrdering();
      bool strong = o == llvm::AtomicOrdering::Acquire ||
                    o == llvm::AtomicOrdering::Release ||
                    o == llvm::AtomicOrdering::AcquireRelease ||
                    o == llvm::AtomicOrdering::SequentiallyConsistent;
      if (!strong) {
        error =
            cat(where, ": error: the optimiser weakened an atomic access "
                       "that this @target(x86_64_linux) item's proof relies "
                       "on (ADR 0052, section 6)");
        return false;
      }
      seen.insert(where);
    }
  for (const std::string &where : tagged)
    if (!seen.count(where)) {
      error = cat(where, ": error: the optimiser removed or merged away an "
                         "atomic access that this @target(x86_64_linux) "
                         "item's proof relies on (ADR 0052, section 6)");
      return false;
    }
  return true;
}

// The source locations whose accesses carry `!pia.tso` in `m`, as a module
// read back from bitcode has them.
std::set<std::string> tsoTags(const llvm::Module &m) {
  std::set<std::string> tags;
  for (const llvm::Function &f : m)
    for (const llvm::Instruction &i : llvm::instructions(f))
      if (llvm::MDNode *md = i.getMetadata("pia.tso"))
        if (md->getNumOperands() == 1)
          if (auto *s = llvm::dyn_cast<llvm::MDString>(md->getOperand(0)))
            tags.insert(s->getString().str());
  return tags;
}

// `@ordered`'s placeholder as the target's instructions: on arm64 a
// branch on the loaded value to the next instruction, a control
// dependency that orders the load before later stores; on x86_64 nothing,
// since TSO keeps a load before every later access, and the memory clobber
// stops the compiler from reordering.
void lowerOrdered(llvm::Module &m) {
  llvm::Triple triple(m.getTargetTriple());
  bool arm = triple.isAArch64();
  for (llvm::Function &f : m)
    for (llvm::Instruction &i : llvm::instructions(f)) {
      auto *call = llvm::dyn_cast<llvm::CallInst>(&i);
      auto *asmv =
          call ? llvm::dyn_cast<llvm::InlineAsm>(call->getCalledOperand())
               : nullptr;
      if (!asmv || asmv->getAsmString() != kOrderedAsm)
        continue;
      call->setCalledOperand(llvm::InlineAsm::get(
          asmv->getFunctionType(), arm ? "cbz $0, 1f\n1:" : "",
          asmv->getConstraintString(), /*hasSideEffects=*/true));
    }
}

} // namespace
// What LLVM may assume about every function of a Pia module, before it
// optimises:
//
// - `mustprogress`, for a function marked `pia-ends`: its loops end.
// - `nounwind`. Pia has no exceptions, and its foreign functions are C
//   functions, which do not unwind either, as clang assumes when it
//   compiles C.
// - `willreturn`, for a function marked `pia-ends` whose calls all return:
//   each callee is marked `pia-ends` and returns by the same rule, or LLVM
//   knows it returns, as it knows an intrinsic such as `llvm.memcpy` does.
//   A call through a function reference, an extern, an `abort` (a trap),
//   inline assembly, or a compare-and-swap, whose retry loop ends only
//   when no other thread wins the race, keeps it off. LLVM may then delete
//   a call whose result is unused and hoist one out of a loop, which it
//   cannot for a function with a loop, since it cannot prove the loop ends.
//
// LLVM works out `memory`, `nofree` and the rest from each body itself.
// When a program is linked as one unit, every Pia callee is defined, so
// `willreturn` follows calls across modules (#683).
static void markEffects(llvm::Module &m) {
  llvm::SmallPtrSet<llvm::Function *, 32> ends;
  for (llvm::Function &f : m) {
    if (f.isIntrinsic())
      continue;
    f.setDoesNotThrow();
    if (f.isDeclaration() || !f.hasFnAttribute(kEnds))
      continue;
    // Every loop of the function ends, so each makes progress (#681), and
    // LLVM may delete one that has no effect, or rotate and widen it
    // without proving it ends first.
    f.addFnAttr(llvm::Attribute::MustProgress);
    ends.insert(&f);
  }
  auto returns = [&](llvm::Function &f) {
    for (llvm::Instruction &i : llvm::instructions(f)) {
      if (llvm::isa<llvm::AtomicCmpXchgInst>(i))
        return false;
      auto *call = llvm::dyn_cast<llvm::CallBase>(&i);
      if (!call)
        continue;
      llvm::Function *callee = call->getCalledFunction();
      if (call->isInlineAsm() || !callee)
        return false;
      if (!ends.contains(callee) && !callee->willReturn())
        return false;
    }
    return true;
  };
  // The largest set whose members return: remove each function that calls
  // one outside it until none does.
  for (bool changed = true; changed;) {
    changed = false;
    llvm::SmallVector<llvm::Function *> out;
    for (llvm::Function *f : ends)
      if (!returns(*f))
        out.push_back(f);
    for (llvm::Function *f : out)
      changed |= ends.erase(f);
  }
  for (llvm::Function *f : ends)
    f->setWillReturn();
}

// Each C entry point of an `@abi(c)` function (buildEntry marks them),
// with the name of the function it calls, which the optimiser may delete
// once it has inlined it. The mark has no meaning past piac, so it is
// removed.
using CEntry = std::pair<llvm::Function *, std::string>;
static std::vector<CEntry> takeCEntries(llvm::Module &m) {
  std::vector<CEntry> out;
  for (llvm::Function &f : m) {
    if (!f.hasFnAttribute(kCEntry))
      continue;
    std::string callee = f.getFnAttribute(kCEntry).getValueAsString().str();
    f.removeFnAttr(kCEntry);
    if (!f.isDeclaration())
      out.push_back({&f, std::move(callee)});
  }
  return out;
}

// How many integer and pointer arguments a call passes in registers on
// the module's target: x86-64 System V has six, AArch64 eight.
static unsigned intArgRegisters(const llvm::Module &m) {
  llvm::Triple triple(m.getTargetTriple());
  return triple.isAArch64() ? 8 : 6;
}

// Whether a call passes some of its integer or pointer arguments on the
// stack. Only then does the call cost more than a jump: with every argument
// in a register, LLVM makes the entry point a tail call, and inlining would
// only add a second copy of the body (compiler/nested_if doubled).
static bool spillsArguments(const llvm::CallBase &call, unsigned registers) {
  unsigned ints = 0;
  for (const llvm::Use &arg : call.args())
    if (!arg->getType()->isFloatingPointTy() && !arg->getType()->isVectorTy())
      ++ints;
  return ints > registers;
}

// A list of strings copied to the stack for C can be as long as its caller
// likes, so the functions that make one touch each page as the stack
// grows: a list too long for it faults at the guard page rather than
// writing past it. LLVM gives the mark to whatever inlines them.
static void probeStringLists(llvm::Module &m) {
  llvm::Function *size = m.getFunction(kStringsSize);
  if (!size)
    return;
  for (llvm::User *u : size->users())
    if (auto *call = llvm::dyn_cast<llvm::CallInst>(u))
      call->getFunction()->addFnAttr("probe-stack", "inline-asm");
}

// Inlines an `@abi(c)` function into its C entry point (#991), once the
// pipeline has optimised it. The entry point passes each buffer as two
// words (#1160), so with four buffers or more the call needs the stack; a
// module's export stays callable by its link symbol, and LLVM keeps it and
// judges a large body too costly to inline into its one C caller, so each call
// from C paid a call, a frame and the descriptors spilled to the stack. An
// `@abi(c)` interface says C is the caller, so the entry point gets the body,
// as a C compiler would compile it, at the cost of a second copy beside the
// link symbol's, and only where the call spills arguments (spillsArguments).
// Inlining before the pipeline instead, as `alwaysinline` does, would take the
// body before it is optimised: the `range` of each parameter would be lost, and
// a private function the body calls would have two callers, and stay a
// call in both.
static void inlineCEntries(llvm::Module &m, llvm::ArrayRef<CEntry> entries) {
  unsigned registers = intArgRegisters(m);
  for (const auto &[entry, name] : entries) {
    // None when LLVM inlined it already, as it does a private function.
    llvm::Function *body = m.getFunction(name);
    if (!body || body->isDeclaration())
      continue;
    llvm::SmallVector<llvm::CallBase *> calls;
    for (llvm::Instruction &i : llvm::instructions(*entry))
      if (auto *call = llvm::dyn_cast<llvm::CallBase>(&i))
        if (call->getCalledFunction() == body &&
            spillsArguments(*call, registers))
          calls.push_back(call);
    for (llvm::CallBase *call : calls) {
      llvm::InlineFunctionInfo info;
      (void)llvm::InlineFunction(*call, info);
    }
  }
}

// Whether `i` carries an `@fp` licence (ADR 0012): `reassoc` or
// `contract`, from `@fp(...)` or a licensed type such as `fast f32`.
static bool licensedFloatOp(const llvm::Instruction &i) {
  auto *fp = llvm::dyn_cast<llvm::FPMathOperator>(&i);
  return fp && (fp->hasAllowReassoc() || fp->hasAllowContract());
}

// Puts each float in `v` through `llvm.arithmetic.fence` right after
// `at`, for every use of it but the fence's own. An aggregate, such as a
// record returned by value, has each float that is read out of it fenced.
static void fenceFloats(llvm::Value *v, llvm::Instruction *at,
                        llvm::DebugLoc loc) {
  if (v->use_empty())
    return;
  llvm::Type *t = v->getType();
  if (t->isAggregateType()) {
    llvm::SmallVector<llvm::ExtractValueInst *> reads;
    for (llvm::User *u : v->users())
      if (auto *x = llvm::dyn_cast<llvm::ExtractValueInst>(u))
        reads.push_back(x);
    for (llvm::ExtractValueInst *x : reads)
      fenceFloats(x, x, x->getDebugLoc());
    return;
  }
  if (!t->isFPOrFPVectorTy())
    return;
  llvm::IRBuilder<> b(at->getNextNode());
  b.SetCurrentDebugLocation(loc);
  llvm::Value *fence =
      b.CreateUnaryIntrinsic(llvm::Intrinsic::arithmetic_fence, v);
  v->replaceUsesWithIf(fence,
                       [&](llvm::Use &u) { return u.getUser() != fence; });
}

// Keeps an `@fp` licence inside the function that has it (#627). The
// verifier bounds a licensed operation's error from its operands as
// values: a call's result or a parameter is a leaf, a float already
// rounded. Once LLVM inlines a call, that leaf may be the callee's own
// licensed operation, which LLVM would then fuse or reassociate with the
// caller's, as in `q = prod a b; r = q + c` becoming `fma(a, b, c)` while
// `q` is rounded apart. The proofs hold only for the code they saw, so
// every float crossing a call into or out of a licensed function goes
// through an arithmetic fence, which LLVM never optimises across:
// - in a licensed function, each parameter and each call's result;
// - so in any function, nothing from a licensed callee meets a licensed
//   operation of its caller, and nothing from the caller meets the
//   callee's, however deep the inlining.
// A strict operation never fuses or reassociates, so a function with no
// licensed operation needs no fence, and an unlicensed program has none.
static void fenceLicensedCalls(llvm::Module &m) {
  for (llvm::Function &f : m) {
    if (f.isDeclaration() ||
        llvm::none_of(llvm::instructions(f), licensedFloatOp))
      continue;
    llvm::SmallVector<llvm::CallInst *> calls;
    for (llvm::Instruction &i : llvm::instructions(f))
      if (auto *call = llvm::dyn_cast<llvm::CallInst>(&i))
        if (!call->getCalledFunction() ||
            !call->getCalledFunction()->isIntrinsic())
          calls.push_back(call);
    for (llvm::CallInst *call : calls)
      fenceFloats(call, call, call->getDebugLoc());
    llvm::Instruction *entry = &*f.getEntryBlock().getFirstInsertionPt();
    for (llvm::Argument &arg : f.args()) {
      if (arg.getType()->isAggregateType()) {
        fenceFloats(&arg, entry, entry->getDebugLoc());
        continue;
      }
      if (!arg.getType()->isFPOrFPVectorTy() || arg.use_empty())
        continue;
      llvm::IRBuilder<> b(entry);
      b.SetCurrentDebugLocation(entry->getDebugLoc());
      llvm::Value *fence =
          b.CreateUnaryIntrinsic(llvm::Intrinsic::arithmetic_fence, &arg);
      arg.replaceUsesWithIf(fence,
                            [&](llvm::Use &u) { return u.getUser() != fence; });
    }
  }
}

// LLVM's per-module pipeline at `optLevel`, with every loop and SLP
// transform on. `inlineThreshold`, when positive, replaces the level's
// inlining threshold.
static void runPipeline(llvm::Module &m, llvm::TargetMachine *tm,
                        unsigned optLevel, int inlineThreshold) {
  llvm::OptimizationLevel level = optLevel == 0   ? llvm::OptimizationLevel::O0
                                  : optLevel == 1 ? llvm::OptimizationLevel::O1
                                  : optLevel == 2 ? llvm::OptimizationLevel::O2
                                                  : llvm::OptimizationLevel::O3;
  llvm::PipelineTuningOptions tuning;
  tuning.LoopUnrolling = true;
  tuning.LoopInterleaving = true;
  tuning.LoopVectorization = true;
  tuning.SLPVectorization = true;
  if (inlineThreshold > 0)
    tuning.InlinerThreshold = inlineThreshold;
  llvm::LoopAnalysisManager lam;
  llvm::FunctionAnalysisManager fam;
  llvm::CGSCCAnalysisManager cgam;
  llvm::ModuleAnalysisManager mam;
  llvm::PassBuilder pb(m.getContext(), tm, tuning);
  pb.registerModuleAnalyses(mam);
  pb.registerCGSCCAnalyses(cgam);
  pb.registerFunctionAnalyses(fam);
  pb.registerLoopAnalyses(lam);
  pb.crossRegisterProxies(lam, fam, cgam, mam);
  llvm::ModulePassManager mpm = pb.buildPerModuleDefaultPipeline(level);
  // A self call whose result's fields meet in a shared return block
  // becomes a loop (#1082).
  // Rows copied onto the stack are read in place, once inlining has put
  // each read in the arm that makes it (#1583).
  if (optLevel > 0)
    mpm.addPass(llvm::createModuleToFunctionPassAdaptor(rowReadPasses()));
  if (optLevel > 0)
    mpm.addPass(llvm::createModuleToFunctionPassAdaptor(selfTailCallPasses()));
  // Last, so no later fold puts a loop's step back on its compare (#1091).
  if (optLevel > 0)
    mpm.addPass(llvm::createModuleToFunctionPassAdaptor(StepOnBackedgesPass()));
  mpm.run(m, mam);
}

// The inlining threshold for a program optimised as one unit: four times
// -O3's 250. Kernels such as exp are small enough to inline into the loop
// that calls them, where they vectorise, and a program is linked once, so
// the larger code is paid once.
static constexpr int kUnitInlineThreshold = 1000;

// Unwind rules in an assembly block, as Pia.Coro.Switch writes to end a
// backtrace where a stack starts (ADR 0119, section 5), are legal only in a
// function that has an unwind table, so a module with such a block has one
// for every function: the block may be inlined into any.
static void keepUnwindRules(llvm::Module &m) {
  bool any = false;
  for (const llvm::Function &f : m)
    for (const llvm::Instruction &i : llvm::instructions(f))
      if (auto *call = llvm::dyn_cast<llvm::CallBase>(&i))
        if (auto *block =
                llvm::dyn_cast<llvm::InlineAsm>(call->getCalledOperand()))
          any |= llvm::StringRef(block->getAsmString()).contains(".cfi_");
  if (!any)
    return;
  for (llvm::Function &f : m)
    if (!f.isDeclaration() && !f.hasUWTable())
      f.setUWTableKind(llvm::UWTableKind::Async);
}

std::unique_ptr<llvm::Module> translate(mlir::ModuleOp module,
                                        llvm::LLVMContext &llvmCtx,
                                        const Options &options,
                                        std::string &error, bool optimise) {
  std::unique_ptr<llvm::TargetMachine> tm = targetMachine(options, error);
  if (!tm) return nullptr;
  // The facts' list is for debug info (ADR 0098, section 6), which
  // finishDebugInfo completes; LLVM IR has no meaning for it. Reading it
  // copies every fact, so only a build with -g does.
  std::vector<Fact> facts;
  if (options.debugInfo)
    facts = readFacts(module);
  module->removeAttr("pia.resolved_facts");
  std::vector<std::string> tso = tsoSources(module);
  std::unique_ptr<llvm::Module> m = mlir::translateModuleToLLVMIR(module, llvmCtx);
  if (!m) {
    error = "translation to LLVM IR failed";
    return nullptr;
  }
  std::set<std::string> tagged;
  if (!tagTsoAccesses(*m, tso, tagged, error))
    return nullptr;
  // Kernels placed on the GPU are built in the background from the
  // moment the program loads (ADR 0068, section 9). The constructor is
  // internal, so each object keeps its own.
  if (llvm::Function *warm = m->getFunction(pia::gpu::kWarmSymbol)) {
    warm->setLinkage(llvm::GlobalValue::InternalLinkage);
    llvm::appendToGlobalCtors(*m, warm, /*Priority=*/65535);
  }
  m->setTargetTriple(tm->getTargetTriple());
  m->setDataLayout(tm->createDataLayout());
  lowerOrdered(*m);
  probeStringLists(*m);
  markEffects(*m);
  markIndirectCalls(*m);
  nameStackDepths(*m);
  std::vector<CEntry> cEntries = takeCEntries(*m);
  finishDebugInfo(*m, tm->getTargetTriple(), facts);
  fenceLicensedCalls(*m);
  if (optimise) {
    runPipeline(*m, tm.get(), options.optLevel, /*inlineThreshold=*/0);
    // -O0 keeps the call, for the debugger.
    if (options.optLevel > 0)
      inlineCEntries(*m, cEntries);
    if (!checkTso(*m, tagged, error))
      return nullptr;
  }
  keepUnwindRules(*m);
  addWitnesses(*m, options);
  addEmbeds(*m, options);
  return m;
}

bool writeBitcode(const llvm::Module &module, const std::string &path,
                  std::string &error) {
  std::error_code ec;
  llvm::raw_fd_ostream out(path, ec, llvm::sys::fs::OF_None);
  if (ec) {
    error = cat("cannot write ", path, ": ", ec.message());
    return false;
  }
  llvm::WriteBitcodeToFile(module, out);
  return true;
}

bool printIR(const llvm::Module &module, llvm::raw_ostream &out,
             std::string &error) {
  llvm::SmallVector<char, 0> bitcode;
  llvm::BitcodeWriter writer(bitcode);
  writer.writeModule(module);
  writer.writeSymtab();
  writer.writeStrtab();
  llvm::LLVMContext ctx;
  llvm::Expected<std::unique_ptr<llvm::Module>> copy = llvm::parseBitcodeFile(
      llvm::MemoryBufferRef(llvm::StringRef(bitcode.data(), bitcode.size()),
                            module.getModuleIdentifier()),
      ctx);
  if (!copy) {
    error = llvm::toString(copy.takeError());
    return false;
  }
  (*copy)->print(out, nullptr);
  return true;
}

bool writeThinLTOBitcode(llvm::Module &module, const Options &options,
                         llvm::raw_ostream &out, std::string &error) {
  // The linker's ThinLTO optimises this module again where piac cannot
  // check the accesses a TSO proof relies on (ADR 0052, section 6), so
  // such a module goes through `piac --link`, which checks them.
  if (std::set<std::string> tags = tsoTags(module); !tags.empty()) {
    error =
        cat(*tags.begin(),
            ": error: this @target(x86_64_linux) item's proof relies on TSO, "
            "which piac cannot check after a ThinLTO link; link it with "
            "`piac --link` (ADR 0052, section 6)");
    return false;
  }
  if (hasStackBounds(module)) {
    error = "a stack bound is checked against the frames piac lays out, and "
            "a ThinLTO link lays them out again; link the module with `piac "
            "--link`, which checks them (ADR 0119, section 3)";
    return false;
  }
  keepUnwindRules(module);
  std::unique_ptr<llvm::TargetMachine> tm = targetMachine(options, error);
  if (!tm)
    return false;
  // What clang does for `-flto=thin -c`: the pre-link half of the
  // pipeline at the module's level, which simplifies but leaves inlining
  // across modules and vectorising to the link, then the bitcode with its
  // summary, which the linker's ThinLTO reads to import across objects.
  llvm::OptimizationLevel level =
      options.optLevel == 0   ? llvm::OptimizationLevel::O0
      : options.optLevel == 1 ? llvm::OptimizationLevel::O1
      : options.optLevel == 2 ? llvm::OptimizationLevel::O2
                              : llvm::OptimizationLevel::O3;
  llvm::PipelineTuningOptions tuning;
  tuning.LoopUnrolling = true;
  tuning.LoopInterleaving = true;
  tuning.LoopVectorization = true;
  tuning.SLPVectorization = true;
  llvm::LoopAnalysisManager lam;
  llvm::FunctionAnalysisManager fam;
  llvm::CGSCCAnalysisManager cgam;
  llvm::ModuleAnalysisManager mam;
  llvm::PassBuilder pb(module.getContext(), tm.get(), tuning);
  pb.registerModuleAnalyses(mam);
  pb.registerCGSCCAnalyses(cgam);
  pb.registerFunctionAnalyses(fam);
  pb.registerLoopAnalyses(lam);
  pb.crossRegisterProxies(lam, fam, cgam, mam);
  llvm::ModulePassManager mpm =
      level == llvm::OptimizationLevel::O0
          ? pb.buildO0DefaultPipeline(level,
                                      llvm::ThinOrFullLTOPhase::ThinLTOPreLink)
          : pb.buildThinLTOPreLinkDefaultPipeline(level);
  if (level != llvm::OptimizationLevel::O0) {
    mpm.addPass(llvm::createModuleToFunctionPassAdaptor(rowReadPasses()));
    mpm.addPass(llvm::createModuleToFunctionPassAdaptor(selfTailCallPasses()));
    mpm.addPass(llvm::createModuleToFunctionPassAdaptor(StepOnBackedgesPass()));
  }
  mpm.addPass(llvm::ThinLTOBitcodeWriterPass(out, /*ThinLinkOS=*/nullptr));
  mpm.run(module, mam);
  return true;
}

// Whether `cond`, an `llvm.assume`'s condition, bounds a value above by a
// constant, such as `len x <= 65536`, or says a remainder is zero, such as
// `n % 4 = 0`: what keeps index arithmetic from wrapping, and a trip
// count's divisor (#682).
static bool boundsOrDivides(llvm::Value *cond) {
  auto *cmp = llvm::dyn_cast<llvm::ICmpInst>(cond);
  if (!cmp)
    return false;
  llvm::Value *a = cmp->getOperand(0), *b = cmp->getOperand(1);
  if (cmp->isEquality()) {
    auto rem = [](llvm::Value *v) {
      auto *op = llvm::dyn_cast<llvm::BinaryOperator>(v);
      return op && (op->getOpcode() == llvm::Instruction::URem ||
                    op->getOpcode() == llvm::Instruction::SRem);
    };
    return cmp->getPredicate() == llvm::CmpInst::ICMP_EQ && (rem(a) || rem(b));
  }
  llvm::CmpInst::Predicate p = cmp->getPredicate();
  if (llvm::isa<llvm::Constant>(a))
    p = llvm::CmpInst::getSwappedPredicate(p);
  else if (!llvm::isa<llvm::Constant>(b))
    return false;
  return llvm::ICmpInst::isLT(p) || llvm::ICmpInst::isLE(p);
}

// Drops the assumes of a program's modules that do not bound or divide
// (boundsOrDivides) before the unit is optimised as one: equalities and
// orders of two values, such as a kernel's `len y = len x`, and lower
// bounds. Inlined from every kernel into its caller, they let GVN and LICM
// merge and hoist values across the whole of it, and those values stay
// live through the hot loops, which spill: Llama's forward pass, with every
// kernel inlined, kept matvec's row loop bounds in stack slots (#682). A
// module compiled alone keeps them, since there they reach one kernel.
static void keepBoundingAssumes(llvm::Module &module) {
  llvm::SmallVector<llvm::AssumeInst *> drop;
  for (llvm::Function &f : module)
    for (llvm::Instruction &i : llvm::instructions(f))
      if (auto *a = llvm::dyn_cast<llvm::AssumeInst>(&i))
        if (!boundsOrDivides(a->getArgOperand(0)))
          drop.push_back(a);
  for (llvm::AssumeInst *a : drop) {
    llvm::Value *cond = a->getArgOperand(0);
    a->eraseFromParent();
    llvm::RecursivelyDeleteTriviallyDeadInstructions(cond);
  }
}

// The text of the certificate a module's bitcode carries, empty when it has
// none.
static llvm::StringRef certificateText(const llvm::Module &m) {
  const llvm::GlobalVariable *g =
      m.getGlobalVariable(kCertGlobal, /*AllowInternal=*/true);
  auto *bytes =
      g && g->hasInitializer()
          ? llvm::dyn_cast<llvm::ConstantDataArray>(g->getInitializer())
          : nullptr;
  return bytes && bytes->isString() ? bytes->getAsString() : llvm::StringRef();
}

bool markBitcodeChecked(const std::string &from, const std::string &to,
                        const std::string &manifest, std::string &error) {
  llvm::LLVMContext llvmCtx;
  llvm::SMDiagnostic diag;
  std::unique_ptr<llvm::Module> m = llvm::parseIRFile(from, diag, llvmCtx);
  if (!m) {
    error = cat(from, ": ", diag.getMessage().str());
    return false;
  }
  std::string text = certificateText(*m).str();
  std::string pending = cert::manifestLine(manifest, /*checked=*/false);
  size_t at = text.find(pending);
  if (at == std::string::npos) {
    error = cat(from,
                ": was not compiled with the object: its certificate "
                "does not name the manifest ",
                manifest, " as pending");
    return false;
  }
  text.replace(at, pending.size(),
               cert::manifestLine(manifest, /*checked=*/true));
  // The two lines are the same length, so the global keeps its type.
  m->getGlobalVariable(kCertGlobal, /*AllowInternal=*/true)
      ->setInitializer(llvm::ConstantDataArray::getString(llvmCtx, text,
                                                          /*AddNull=*/false));
  return writeBitcode(*m, to, error);
}

std::unique_ptr<llvm::Module> linkBitcode(const std::vector<std::string> &paths,
                                          llvm::LLVMContext &llvmCtx,
                                          const Options &options,
                                          std::string &error) {
  std::unique_ptr<llvm::TargetMachine> tm = targetMachine(options, error);
  if (!tm)
    return nullptr;
  auto unit = std::make_unique<llvm::Module>("pia-link", llvmCtx);
  unit->setTargetTriple(tm->getTargetTriple());
  unit->setDataLayout(tm->createDataLayout());
  llvm::Linker linker(*unit);
  for (const std::string &path : paths) {
    llvm::SMDiagnostic diag;
    std::unique_ptr<llvm::Module> m = llvm::parseIRFile(path, diag, llvmCtx);
    if (!m) {
      error = cat(path, ": ", diag.getMessage().str());
      return nullptr;
    }
    // Each module was written for the same target by the same piac.
    if (m->getTargetTriple() != unit->getTargetTriple()) {
      error = cat(path, " was compiled for ", m->getTargetTriple().str(),
                  ", not ", unit->getTargetTriple().str());
      return nullptr;
    }
    // Bitcode compiled before its goals were solved assumes them all, so
    // it is linked only once `--check-proofs` has marked it (#1690).
    if (llvm::StringRef text = certificateText(*m); !text.empty()) {
      std::optional<cert::Certificate> c =
          cert::decode(std::string_view(text.data(), text.size()), error);
      if (!c) {
        error = cat(path, ": ", error);
        return nullptr;
      }
      if (!c->manifest.empty() && !c->manifestChecked) {
        error = cat(path, ": ",
                    c->module.empty() ? "the program"
                                      : cat("module '", c->module, "'"),
                    " was compiled before its goals were proved, and no proof "
                    "of them was checked; run piac --check-proofs with "
                    "--bitcode-from= and --bitcode=, and link what it writes");
        return nullptr;
      }
    }
    if (linker.linkInModule(std::move(m))) {
      error = cat("cannot link ", path);
      return nullptr;
    }
  }
  // Every caller of a Pia link symbol is in the unit, so LLVM may inline
  // it, specialise it or drop it once inlined everywhere.
  if (!options.keepLinkSymbols)
    for (llvm::GlobalValue &g : unit->global_values())
      if (!g.isDeclaration() && g.getName().starts_with("__pia$"))
        g.setLinkage(llvm::GlobalValue::InternalLinkage);
  markEffects(*unit);
  keepBoundingAssumes(*unit);
  // Each module's TSO accesses are checked again after the unit's
  // optimiser, which inlines them across modules (ADR 0052, section 6).
  std::set<std::string> tagged = tsoTags(*unit);
  runPipeline(*unit, tm.get(), options.optLevel, kUnitInlineThreshold);
  if (!checkTso(*unit, tagged, error))
    return nullptr;
  return unit;
}

// Drops every `llvm.assume`, and what computed only its condition, once
// the optimiser is done with them (#682). Instruction selection ignores
// them, but loop strength reduction, which runs before it, counts the
// compare an assume reads as a use of the loop's induction variable: an
// assume from a callee's `requires`, inlined into a loop, makes it keep a
// second form of the variable live, and on x86-64 the loop spills
// (Llama's forward pass, +0.6% instructions).
static void dropAssumes(llvm::Module &module) {
  llvm::SmallVector<llvm::AssumeInst *> assumes;
  for (llvm::Function &f : module)
    for (llvm::Instruction &i : llvm::instructions(f))
      if (auto *a = llvm::dyn_cast<llvm::AssumeInst>(&i))
        assumes.push_back(a);
  for (llvm::AssumeInst *a : assumes) {
    llvm::Value *cond = a->getArgOperand(0);
    a->eraseFromParent();
    llvm::RecursivelyDeleteTriviallyDeadInstructions(cond);
  }
}

bool emitObject(llvm::Module &module, const Options &options,
                llvm::raw_pwrite_stream &os, std::string &error,
                bool assembly) {
  std::unique_ptr<llvm::TargetMachine> tm = targetMachine(options, error);
  if (!tm) return false;
  dropAssumes(module);
  dropMisplacedValues(module);
  // A stack bound is checked against the frames as they are laid out (ADR
  // 0119, section 3).
  keepUnwindRules(module);
  if (hasStackBounds(module)) {
    bindSupportEagerly(module);
    return emitCheckingStacks(module, *tm, os, assembly, error);
  }
  if (hasDebugInfo(module))
    return emitWithDebugInfo(module, *tm, os, assembly, error);
  llvm::legacy::PassManager pm;
  if (tm->addPassesToEmitFile(pm, os, nullptr,
                              assembly ? llvm::CodeGenFileType::AssemblyFile
                                       : llvm::CodeGenFileType::ObjectFile)) {
    error = "the target cannot emit an object file";
    return false;
  }
  pm.run(module);
  return true;
}

}  // namespace pia::codegen
