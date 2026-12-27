// The core dialects to the llvm dialect: `lowerToLLVM`, with the functions C
// calls (docs/codegen.md, "C ABI") and the program's `main`.

#include "codegen/Affine.h"
#include "codegen/Backedges.h"
#include "codegen/BoolBytes.h"
#include "codegen/ByReference.h"
#include "codegen/Codegen.h"
#include "codegen/DebugInfo.h"
#include "codegen/Lowerings.h"
#include "codegen/Raise.h"
#include "codegen/RowReads.h"
#include "codegen/SlimSlices.h"
#include "codegen/StackCheck.h"
#include "codegen/Stages.h"
#include "codegen/TailReturns.h"
#include "codegen/ThreadSlots.h"
#include "codegen/Vectorize.h"
#include "transforms/PerThread.h"

#include <algorithm>
#include <cctype>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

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
#include "mlir/Dialect/Async/Passes.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/Dialect/SCF/Utils/Utils.h"
#include "mlir/IR/AttrTypeSubElements.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/BuiltinTypes.h"
#include "mlir/IR/SymbolTable.h"
#include "mlir/Pass/PassManager.h"
#include "mlir/Transforms/Passes.h"
#include "mlir/Transforms/RegionUtils.h"
#include "support/Cat.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/StringSet.h"

namespace pia::codegen {

using mlir::Location;
using mlir::LogicalResult;
using mlir::OpBuilder;
using mlir::Type;
using mlir::Value;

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
      if (gap)
        out += '_';
      gap = false;
      opened = false;
      out += c;
    } else if (!opened) {
      gap = true;
    }
  }
  return out;
}

namespace {

// A public function's C entry point, recorded before lowering.
//
// Each member a caller may leave out has an initializer, or
// -Wmissing-field-initializers reports it.
// NOLINTBEGIN(readability-redundant-member-init)
struct Entry {
  std::string name;
  std::string cname;       // the entry point's symbol
  mlir::FunctionType type; // core types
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
// NOLINTEND(readability-redundant-member-init)

// The C types of one core argument: a buffer is its data pointer, plus its
// length when that is not fixed by the type.
void cArgTypes(Type t, mlir::MLIRContext *ctx,
               llvm::SmallVectorImpl<Type> &out) {
  if (auto m = mlir::dyn_cast<mlir::MemRefType>(t)) {
    out.push_back(mlir::LLVM::LLVMPointerType::get(ctx));
    if (m.isDynamicDim(0))
      out.push_back(mlir::IntegerType::get(ctx, 64));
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
  if (!i || i.getWidth() >= 32)
    return std::nullopt;
  if (i.getWidth() == 1 || !isSigned)
    return mlir::LLVM::LLVMDialect::getZExtAttrName();
  return mlir::LLVM::LLVMDialect::getSExtAttrName();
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
    if (!e.argErased[i])
      continue;
    int taker = -1;
    for (unsigned j = i + 1; j < e.lengthOf.size(); ++j) {
      if (e.lengthOf[j] != int(i))
        continue;
      if (taker < 0) {
        taker = int(j);
        e.lengthOf[j] = -1;
      } else {
        e.lengthOf[j] = taker;
      }
    }
  }
  auto internal = module.lookupSymbol<mlir::LLVM::LLVMFuncOp>(e.internal);
  if (!internal)
    return mlir::emitError(e.loc) << "lost function " << e.name;
  for (Type t : e.type.getResults())
    if (mlir::isa<mlir::MemRefType>(t))
      return mlir::emitError(e.loc)
             << "codegen v0 cannot return a buffer from '" << e.name << "'";

  // A field buffer that shares another's length takes only its pointer.
  llvm::SmallVector<Type> argTypes;
  auto ptrType = mlir::LLVM::LLVMPointerType::get(ctx);
  for (auto [i, t] : llvm::enumerate(e.type.getInputs())) {
    if (e.argErased[i])
      continue;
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
  if (outStruct)
    argTypes.push_back(mlir::LLVM::LLVMPointerType::get(ctx));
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
      operands.push_back(
          make<mlir::LLVM::ConstantOp>(b, e.loc, t, b.getIntegerAttr(t, 0)));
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
      Value size = e.lengthOf[i] >= 0  ? sizes[e.lengthOf[i]]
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

} // namespace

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

// The bytes of a global's initial value, or an empty vector where they are
// all zero.
static std::vector<char> initialBytes(mlir::LLVM::GlobalOp g, uint64_t size) {
  std::vector<char> bytes(size, 0);
  auto put = [&](uint64_t at, const llvm::APInt &v) {
    for (unsigned b = 0; b * 8 < v.getBitWidth() && at + b < size; ++b)
      bytes[at + b] = static_cast<char>(v.extractBitsAsZExtValue(
          std::min(8U, v.getBitWidth() - b * 8), b * 8));
  };
  mlir::Attribute value = g.getValueAttr();
  auto one = [&](uint64_t at, mlir::Attribute a) {
    if (auto n = mlir::dyn_cast<mlir::IntegerAttr>(a))
      put(at, n.getValue());
    else if (auto f = mlir::dyn_cast<mlir::FloatAttr>(a))
      put(at, f.getValue().bitcastToAPInt());
  };
  if (auto d = mlir::dyn_cast_or_null<mlir::DenseElementsAttr>(value)) {
    uint64_t step = size / std::max<int64_t>(d.getNumElements(), 1), at = 0;
    for (mlir::Attribute a : d.getValues<mlir::Attribute>()) {
      one(at, a);
      at += step;
    }
  } else if (value) {
    one(0, value);
  }
  if (llvm::all_of(bytes, [](char c) { return c == 0; }))
    bytes.clear();
  return bytes;
}

// Gives each thread its own copy of the states marked `@per_thread`
// (transforms/PerThread.h). A state is a table with an entry for each thread
// that can run at once, and a thread uses the entry whose number is in its
// word `__pia_thread_slot` (Pia.Sys.Thread sets it). A thread that starts
// takes a number that no other has, and with it what the last thread of that
// number left in every table. An entry has 128 bytes or a multiple of them,
// so no two threads write one cache line, or two that are fetched together.
static void giveEachThread(mlir::ModuleOp module) {
  auto own = module->getAttrOfType<mlir::ArrayAttr>("pia.per_thread");
  if (!own)
    return;
  constexpr uint64_t kApart = 128;
  mlir::MLIRContext *ctx = module.getContext();
  mlir::DataLayout layout(module);
  mlir::OpBuilder b(ctx);
  mlir::Type word = b.getI64Type(), byte = b.getI8Type();
  // Pia.Mem.Heap declares it too, to know which thread's heaps it is given.
  auto mine = module.lookupSymbol<mlir::LLVM::LLVMFuncOp>(kMyThreadSlot);
  if (!mine) {
    b.setInsertionPointToStart(module.getBody());
    mine = mlir::LLVM::LLVMFuncOp::create(
        b, module.getLoc(), kMyThreadSlot,
        mlir::LLVM::LLVMFunctionType::get(word, {}));
  }
  mine.setNoUnwind(true);
  mine.setWillReturn(true);
  // It reads memory that no Pia code writes. So a call whose slot nobody uses
  // goes, and two are one unless code between them may move to another
  // thread: only a coroutine's switch does, which is assembly that may write
  // anything.
  using mlir::LLVM::ModRefInfo;
  constexpr ModRefInfo no = ModRefInfo::NoModRef;
  mine.setMemoryEffectsAttr(mlir::LLVM::MemoryEffectsAttr::get(
      ctx, /*other=*/no, /*argMem=*/no,
      /*inaccessibleMem=*/ModRefInfo::Ref, /*errnoMem=*/no,
      /*targetMem0=*/no, /*targetMem1=*/no));
  // A record's fields may be a global each, named after it.
  llvm::StringMap<uint64_t> strides;
  for (auto g : module.getOps<mlir::LLVM::GlobalOp>())
    for (auto symbol : own.getAsRange<mlir::StringAttr>()) {
      llvm::StringRef rest = g.getSymName();
      if (strides.contains(g.getSymName()) ||
          !rest.consume_front(symbol.getValue()) ||
          (!rest.empty() && rest.front() != '$' && rest.front() != '.'))
        continue;
      uint64_t size = layout.getTypeSize(g.getGlobalType());
      uint64_t stride = llvm::alignTo(std::max<uint64_t>(size, 1), kApart);
      strides[g.getSymName()] = stride;
      std::vector<char> init = initialBytes(g, size);
      auto table =
          mlir::LLVM::LLVMArrayType::get(byte, stride * transforms::kThreads);
      g.setGlobalType(table);
      g.setAlignment(kApart);
      if (init.empty()) {
        g.removeValueAttr();
        if (g.getInitializerRegion().empty()) {
          mlir::Block *body = b.createBlock(&g.getInitializerRegion());
          b.setInsertionPointToStart(body);
          auto zero = mlir::LLVM::ZeroOp::create(b, g.getLoc(), table);
          mlir::LLVM::ReturnOp::create(b, g.getLoc(), zero.getResult());
        }
        continue;
      }
      init.resize(stride, 0);
      std::string all;
      for (unsigned t = 0; t < transforms::kThreads; ++t)
        all.append(init.data(), init.size());
      g.setValueAttr(b.getStringAttr(all));
    }
  module.walk([&](mlir::LLVM::AddressOfOp a) {
    auto stride = strides.find(a.getGlobalName());
    if (stride == strides.end())
      return;
    b.setInsertionPointAfter(a);
    mlir::Location loc = a.getLoc();
    auto number = mlir::LLVM::CallOp::create(b, loc, mine, mlir::ValueRange{});
    auto entry = mlir::LLVM::GEPOp::create(
        b, loc, a.getType(),
        mlir::LLVM::LLVMArrayType::get(byte, stride->second), a.getResult(),
        llvm::ArrayRef<mlir::LLVM::GEPArg>{number.getResult()},
        mlir::LLVM::GEPNoWrapFlags::inbounds);
    a.getResult().replaceAllUsesExcept(entry.getResult(), entry);
  });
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
  // settlePerThread reported why.
  if (module->hasAttr(transforms::kRefused))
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
  for (auto f :
       llvm::make_early_inc_range(module.getOps<mlir::func::FuncOp>())) {
    Entry e{f.getSymName().str(),
            cName(f.getSymName()),
            f.getFunctionType(),
            {},
            false,
            f.getLoc()};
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
    if (exported)
      f->removeAttr(PiaDialect::getExportAttrName());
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
      if (!e.resultErased[i])
        seen.push_back(i);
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
    if (f.isExternal() || !f.isPublic())
      continue;
    // A recursive value (ADR 0047) has no C type yet: a function that
    // takes or returns one by value has no entry point, and C passes a
    // buffer of them instead.
    auto byValue = [](Type t) {
      return mlir::isa<mlir::LLVM::LLVMStructType>(t);
    };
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
  apartByName.reserve(apart.size());
  for (Apart &a : apart)
    apartByName.emplace_back(a.f.getSymName().str(), std::move(a));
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
  if (mlir::failed(pm.run(module)))
    return mlir::failure();
  // One global per instance of a generic type's static in the program,
  // however many objects define it (ADR 0120, section 2).
  for (auto g : module.getOps<mlir::LLVM::GlobalOp>())
    if (g.getSymName().starts_with(kStaticPrefix))
      g.setLinkage(mlir::LLVM::Linkage::WeakODR);
  giveEachThread(module);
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

} // namespace pia::codegen
