#ifndef PIA_VERIFY_VARYING_H
#define PIA_VERIFY_VARYING_H

#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/BuiltinOps.h"
#include "llvm/ADT/DenseSet.h"

namespace pia::verify {

bool isAtomicOp(mlir::Operation *op);

bool mayVary(mlir::Operation *op);

bool saidToVary(mlir::func::FuncOp f);

// The functions of `module` that may give different results for the same
// arguments: one that reads an atomic or module state, or calls C or code that
// is not here to read, itself or through what it calls; and an import whose
// interface says so (ADR 0069).
llvm::DenseSet<mlir::Operation *> varyingFunctions(mlir::ModuleOp module);

} // namespace pia::verify

#endif // PIA_VERIFY_VARYING_H
