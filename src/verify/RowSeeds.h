// Rows for a property from the solver (ADR 0101, section 2). A requires such
// as `len xs = 9 && xs.[3] = 7` refuses nearly every row a generator draws,
// so Z3 is asked for models of it. A model becomes the choices the generator
// would have made to draw it (lib/Pia/Test/Arb.pia), and the harness draws the
// row again from those: a row a seed gives is always one its type allows, and
// is tested against the requires like any other, so a model Z3 got wrong, or
// one these choices do not describe, costs a run and proves nothing.

#ifndef PIA_VERIFY_ROWSEEDS_H
#define PIA_VERIFY_ROWSEEDS_H

#include <cstdint>
#include <vector>

#include "mlir/Dialect/Func/IR/FuncOps.h"

namespace pia::verify {

struct SeedOptions {
  unsigned rows = 8;             // how many models to ask for
  unsigned long long size = 100; // the most elements a slice is drawn with
  // Which parameters are drawn as their types are, before any other: bit i
  // is the i-th. One with a generator of its own, or that the harness builds,
  // is drawn at random after them.
  unsigned long long drawn = 0;
  unsigned long long seed = 0;
};

// The choices of up to `options.rows` rows that meet the requires of `prop`,
// the function of a property that calls the one it tests. `draw` is the one
// that draws its rows, and says each parameter's type where it shows it. The
// module is one that verifyModule has checked. The rows depend on the program,
// the seed and the solver's version, and never on the clock.
std::vector<std::vector<uint64_t>> rowSeeds(mlir::ModuleOp module,
                                            mlir::func::FuncOp prop,
                                            mlir::func::FuncOp draw,
                                            const SeedOptions &options);

} // namespace pia::verify

#endif // PIA_VERIFY_ROWSEEDS_H
