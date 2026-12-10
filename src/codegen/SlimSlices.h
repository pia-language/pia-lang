#ifndef PIA_CODEGEN_SLIMSLICES_H
#define PIA_CODEGEN_SLIMSLICES_H

#include "mlir/IR/BuiltinOps.h"
#include "mlir/IR/BuiltinTypes.h"
#include "llvm/ADT/StringMap.h"

namespace pia::codegen {

// The Pia functions of a module, by name, with their types before the
// conversion to the LLVM dialect: every function the module defines and
// every other module's export it declares (`__pia$`).
using PiaSignatures = llvm::StringMap<mlir::FunctionType>;

PiaSignatures collectPiaSignatures(mlir::ModuleOp module);

// Whether `t` is a slice that crosses Pia boundaries as two words: a
// one-dimensional memref of unit stride, the shape of every Pia `[t]`.
bool isSlice(mlir::Type t);

// Passes each unit-stride, one-dimensional slice a Pia function takes or
// returns as two words, its first element's address and its length, in
// place of the five of MLIR's memref descriptor (#1160). Runs on the LLVM
// dialect, after the C entry points are built, over the functions in
// `sigs` that only direct calls use. The callee rebuilds the descriptor,
// {p, p, 0, n, 1}, which LLVM folds away.
void slimSlices(mlir::ModuleOp module, const PiaSignatures &sigs);

} // namespace pia::codegen

#endif
