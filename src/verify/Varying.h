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
// interface says so (ADR 0069). With `requirements`, also those that reach a
// requirement which a generic's proof calls on its contract
// (`pia.requirement`): that proof takes each such call to give a new value.
llvm::DenseSet<mlir::Operation *> varyingFunctions(mlir::ModuleOp module,
                                                   bool requirements = false);

} // namespace pia::verify

#endif // PIA_VERIFY_VARYING_H
