#include "codegen/BoolBytes.h"

#include "dialect/PiaDialect.h"

#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/Async/IR/Async.h"
#include "mlir/Dialect/ControlFlow/IR/ControlFlow.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/MemRef/IR/MemRef.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/Dialect/Vector/IR/VectorOps.h"
#include "mlir/IR/AttrTypeSubElements.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/BuiltinAttributes.h"
#include "mlir/IR/BuiltinTypes.h"

namespace pia::codegen {
namespace {

using mlir::Type;
using mlir::Value;

bool isBool(Type t) { return t.isInteger(1); }

bool isBoolBuffer(Type t) {
  auto m = mlir::dyn_cast<mlir::MemRefType>(t);
  return m && isBool(m.getElementType());
}

// The same shape with bytes in place of bools: a vector of bools becomes a
// vector of bytes, and a bool a byte.
Type widened(Type t) {
  auto byte = mlir::IntegerType::get(t.getContext(), 8);
  if (auto s = mlir::dyn_cast<mlir::ShapedType>(t))
    return s.clone(byte);
  return byte;
}

// Whether `op` only passes a buffer of bools along, or reads or writes its
// elements in a way `boolsAsBytes` widens, so the buffer's type can change
// under it.
bool widenable(mlir::Operation *op) {
  if (mlir::isa<mlir::memref::AtomicRMWOp, mlir::memref::GenericAtomicRMWOp>(
          op))
    return false;
  if (mlir::isa<mlir::vector::LoadOp, mlir::vector::StoreOp,
                mlir::vector::TransferReadOp, mlir::vector::TransferWriteOp,
                mlir::arith::SelectOp, mlir::UnrealizedConversionCastOp,
                pia::DebugLocalOp>(op))
    return true;
  mlir::Dialect *d = op->getDialect();
  return d && mlir::isa<mlir::memref::MemRefDialect, mlir::func::FuncDialect,
                        mlir::scf::SCFDialect, mlir::cf::ControlFlowDialect,
                        mlir::async::AsyncDialect>(d);
}

// A bool read from a byte: any byte but zero is true, so bytes written by C
// or cast from other data read as C reads them.
Value fromByte(mlir::OpBuilder &b, mlir::Location loc, Value byte) {
  Value zero =
      mlir::arith::ConstantOp::create(b, loc, b.getZeroAttr(byte.getType()));
  return mlir::arith::CmpIOp::create(b, loc, mlir::arith::CmpIPredicate::ne,
                                     byte, zero);
}

Value toByte(mlir::OpBuilder &b, mlir::Location loc, Value v) {
  return mlir::arith::ExtUIOp::create(b, loc, widened(v.getType()), v);
}

// Gives the result of a read from a widened buffer its byte type, and its
// users the bool compared from it.
void widenRead(mlir::Operation *op) {
  Value r = op->getResult(0);
  r.setType(widened(r.getType()));
  mlir::OpBuilder b(op->getContext());
  b.setInsertionPointAfter(op);
  Value bit = fromByte(b, op->getLoc(), r);
  r.replaceAllUsesExcept(bit, bit.getDefiningOp());
}

// Zero-extends the value operand `index` of a write to a widened buffer.
void widenWrite(mlir::Operation *op, unsigned index) {
  mlir::OpBuilder b(op);
  op->setOperand(index, toByte(b, op->getLoc(), op->getOperand(index)));
}

} // namespace

mlir::LogicalResult boolsAsBytes(mlir::ModuleOp module) {
  // Every buffer of bools must reach only ops that are widened below.
  bool any = false;
  mlir::Operation *refused = nullptr;
  auto check = [&](Value v) {
    if (refused || !isBoolBuffer(v.getType()))
      return;
    any = true;
    for (mlir::Operation *user : v.getUsers())
      if (!widenable(user)) {
        refused = user;
        return;
      }
  };
  module.walk([&](mlir::Operation *op) {
    for (Value r : op->getResults())
      check(r);
    for (mlir::Region &region : op->getRegions())
      for (mlir::Block &block : region)
        for (Value a : block.getArguments())
          check(a);
    if (auto g = mlir::dyn_cast<mlir::memref::GlobalOp>(op))
      any = any || isBool(g.getType().getElementType());
  });
  if (refused)
    return refused->emitError()
           << "codegen keeps a buffer of bools as bytes (#1263), and '"
           << refused->getName() << "' reads or writes its elements in a way "
           << "it cannot widen";
  if (!any)
    return mlir::success();

  // A global's bools become bytes of 0 and 1.
  module.walk([](mlir::memref::GlobalOp g) {
    auto init = mlir::dyn_cast_or_null<mlir::DenseIntElementsAttr>(
        g.getInitialValueAttr());
    if (!init || !isBool(init.getElementType()))
      return;
    auto byte = mlir::IntegerType::get(g.getContext(), 8);
    g.setInitialValueAttr(
        init.mapValues(byte, [](const llvm::APInt &v) { return v.zext(8); }));
  });

  // Every type that names a buffer of bools, wherever it is: results,
  // block arguments, function types and globals.
  mlir::AttrTypeReplacer bytes;
  bytes.addReplacement([](mlir::MemRefType t) -> std::optional<Type> {
    if (!isBool(t.getElementType()))
      return std::nullopt;
    return widened(t);
  });
  bytes.recursivelyReplaceElementsIn(module, /*replaceAttrs=*/true,
                                     /*replaceLocs=*/false,
                                     /*replaceTypes=*/true);

  // The reads and writes whose buffer is now bytes but whose value is
  // still a bool.
  llvm::SmallVector<mlir::Operation *> reads;
  llvm::SmallVector<std::pair<mlir::Operation *, unsigned>> writes;
  module.walk([&](mlir::Operation *op) {
    if (auto load = mlir::dyn_cast<mlir::memref::LoadOp>(op)) {
      if (isBool(load.getType()))
        reads.push_back(op);
    } else if (auto load = mlir::dyn_cast<mlir::vector::LoadOp>(op)) {
      if (isBool(load.getVectorType().getElementType()) &&
          !isBoolBuffer(load.getBase().getType()))
        reads.push_back(op);
    } else if (auto read = mlir::dyn_cast<mlir::vector::TransferReadOp>(op)) {
      if (isBool(read.getVectorType().getElementType()) &&
          !isBoolBuffer(read.getBase().getType()) &&
          mlir::isa<mlir::MemRefType>(read.getBase().getType())) {
        reads.push_back(op);
        writes.push_back({op, read.getPaddingMutable().getOperandNumber()});
      }
    } else if (auto store = mlir::dyn_cast<mlir::memref::StoreOp>(op)) {
      if (isBool(store.getValueToStore().getType()))
        writes.push_back({op, 0});
    } else if (auto store = mlir::dyn_cast<mlir::vector::StoreOp>(op)) {
      if (isBool(store.getVectorType().getElementType()) &&
          !isBoolBuffer(store.getBase().getType()))
        writes.push_back({op, 0});
    } else if (auto write = mlir::dyn_cast<mlir::vector::TransferWriteOp>(op)) {
      if (isBool(write.getVectorType().getElementType()) &&
          mlir::isa<mlir::MemRefType>(write.getBase().getType()) &&
          !isBoolBuffer(write.getBase().getType()))
        writes.push_back({op, 0});
    }
  });
  for (auto [op, index] : writes)
    widenWrite(op, index);
  for (mlir::Operation *op : reads)
    widenRead(op);
  return mlir::success();
}

} // namespace pia::codegen
