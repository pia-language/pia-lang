//===- BoolBytes.h - bools are bytes in memory -----------------*- C++ -*-===//
//
// A `bool` is an `i1` in registers and a byte in memory, as it is in C
// (#1263). Core MLIR keeps a buffer of bools as `memref<...xi1>`, which is
// right for scalar loads and stores, since LLVM gives an `i1` a byte of its
// own, but wrong for a vector of them: LLVM stores `<N x i1>` as N packed
// bits, so a vectorised loop over a `[bool]` touched an eighth of the bytes
// it stepped over. Widening every buffer of bools to bytes before anything
// vectorises means no vector of `i1` ever reaches memory.
//
//===----------------------------------------------------------------------===//

#ifndef PIA_CODEGEN_BOOLBYTES_H
#define PIA_CODEGEN_BOOLBYTES_H

#include "mlir/IR/BuiltinOps.h"
#include "mlir/Support/LogicalResult.h"

namespace pia::codegen {

// Makes every `memref` of `i1` in `module` a `memref` of `i8`: globals'
// initial values become bytes, each load of a bool reads a byte and
// compares it with zero, and each store writes the bool zero-extended to a
// byte. Vector loads, stores and transfers of bools are widened the same
// way. The layout does not change, since a bool already took a byte, so the
// C ABI is the same. Fails, with an error at the op, if a buffer of bools
// reaches an op that reads or writes its elements some other way.
mlir::LogicalResult boolsAsBytes(mlir::ModuleOp module);

} // namespace pia::codegen

#endif // PIA_CODEGEN_BOOLBYTES_H
