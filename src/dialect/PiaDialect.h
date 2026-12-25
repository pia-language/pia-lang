// The pia dialect: range-typed integers, arrays, slices, dyn and scalar ops.

#ifndef PIA_DIALECT_PIADIALECT_H
#define PIA_DIALECT_PIADIALECT_H

#include "mlir/Bytecode/BytecodeOpInterface.h"
#include "mlir/IR/BuiltinOps.h"
#include "mlir/IR/BuiltinTypes.h"
#include "mlir/IR/Dialect.h"
#include "mlir/IR/OpDefinition.h"
#include "mlir/IR/OpImplementation.h"
#include "mlir/Interfaces/InferTypeOpInterface.h"
#include "mlir/Interfaces/SideEffectInterfaces.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/StringRef.h"

#include <optional>
#include <utility>

#include "dialect/PiaDialect.h.inc"
#include "dialect/PiaEnums.h.inc"

#define GET_TYPEDEF_CLASSES
#include "dialect/PiaTypes.h.inc"

#define GET_OP_CLASSES
#include "dialect/Pia.h.inc"

namespace pia {

/// The least and greatest of the exact integers `a op c` can be, `a` and `c`
/// anywhere in [aLo, aHi] and [cLo, cHi]. `op` is an arithmetic op's
/// mnemonic, such as "add". A divisor is taken not to be zero and a shift
/// amount to lie in [0, shiftWidth), which are goals of their own. None
/// where nothing useful is known. The bounds are 192-bit signed integers.
std::optional<std::pair<llvm::APInt, llvm::APInt>>
exactArithRange(llvm::StringRef op, const llvm::APInt &aLo,
                const llvm::APInt &aHi, const llvm::APInt &cLo,
                const llvm::APInt &cHi, unsigned shiftWidth);

} // namespace pia

#endif  // PIA_DIALECT_PIADIALECT_H
