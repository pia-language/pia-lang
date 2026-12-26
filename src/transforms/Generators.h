// Splits the body of a stackless generator (#77) into steps.
//
// IRGen proves a generator f by one walk of its whole body, the function
// f'body, which writes each value it yields to a buffer that only the proof
// has. The program never calls it. It calls f, which makes the frame, and
// f'next, which runs the body from the yield it is suspended at to the next
// one; the body of each is a `pia.generator` op, which names f'body.
//
// The code of both is one function, f.body, made here from f'body once the
// proofs are done. Its loops become branches between blocks, each yield ends
// a block by returning the frame, and the block after it is entered from the
// frame's state. The blocks become structured loops again, so the rest of
// code generation sees an ordinary function. What the frame must keep is
// what is live across a yield, so its size is known when it is declared.

#ifndef PIA_TRANSFORMS_GENERATORS_H
#define PIA_TRANSFORMS_GENERATORS_H

#include <optional>
#include <string>

#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/BuiltinOps.h"
#include "mlir/Support/LLVM.h"
#include "llvm/ADT/SmallVector.h"

namespace pia::transforms {

// Why a generator cannot be split, and where.
struct GeneratorError {
  std::string message;
  mlir::Location loc;
};

// Leaves in `module` what its code computes, without contracts or spec state:
// what `generatorSlots` looks at, since a frame keeps neither.
void eraseProofs(mlir::ModuleOp module);

// The types of the values that f'body, `body`, keeps across its yields
// besides its parameters: the slots of its frame. `body` is not changed.
std::optional<llvm::SmallVector<mlir::Type>>
generatorSlots(mlir::func::FuncOp body, std::optional<GeneratorError> &error);

// Gives each `pia.generator` op in `module` its code, and erases the bodies
// that only the proofs needed. Contracts must be erased first.
mlir::LogicalResult splitGenerators(mlir::ModuleOp module);

} // namespace pia::transforms

#endif // PIA_TRANSFORMS_GENERATORS_H
