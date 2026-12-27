// How a spread runs (ADR 0060, ADR 0119 section 7): its body becomes a
// function of its own, which runs a part of the range, and the spread a call
// of the runtime, lib/Pia/Task/Spread.pia, which has the workers with nothing
// else to do take parts beside the caller.
//
// This takes two steps, since a slice that the body reads is an argument like
// any other to the func dialect and several words to LLVM's:
//
//   outlineSpreads   makes `f.spread(captures..., lo, hi)` from each
//                    scf.parallel in `f`, which becomes a call of
//                    `pia$spread$f.spread(captures..., n)`
//   callSpreadRuntime, once the module is in the llvm dialect, has each such
//                    call put its captures in a record in the caller's frame
//                    and call `__pia_spread(f.spread.part, record, n)`, where
//                    `f.spread.part(record, lo, hi)` calls the body

#ifndef PIA_CODEGEN_SPREADS_H
#define PIA_CODEGEN_SPREADS_H

#include "mlir/IR/BuiltinOps.h"
#include "mlir/Support/LLVM.h"

namespace pia::codegen {

// What a spread calls, lib/Pia/Task/Spread.pia.
inline constexpr const char *kSpreadRuntime = "__pia_spread";

mlir::LogicalResult outlineSpreads(mlir::ModuleOp module);
mlir::LogicalResult callSpreadRuntime(mlir::ModuleOp module);

} // namespace pia::codegen

#endif // PIA_CODEGEN_SPREADS_H
