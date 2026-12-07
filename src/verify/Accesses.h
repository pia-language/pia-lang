#ifndef PIA_VERIFY_ACCESSES_H
#define PIA_VERIFY_ACCESSES_H

// Probes for accesses of one buffer that never touch the same element
// (#807, ADR 0098). For two loads or stores of a buffer argument whose
// indices are computed from the function's parameters and the variables
// of the `for` loops around them, a probe function claims that no
// iteration of one meets any iteration of the other: its parameters are
// the function's, then each access's loop variables, its `requires` are
// the function's and the loops' bounds, and its one `assert` is that the
// two indices differ. The verifier proves each probe on its own budget,
// by the Presburger stage and then Z3, and records the pairs proved on
// the function as `pia.disjoint`, which codegen turns into alias scopes.
//
// A loop's probes (#806) ask the same of each pair of its accesses, a
// written one with itself too, at two iterations of the loop that differ,
// with the loops around it at the same iterations for both. The loops
// whose probes all hold are listed as `pia.independent`, which codegen
// turns into `llvm.loop.parallel_accesses`.

#include <cstdint>
#include <vector>

#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/BuiltinOps.h"

namespace pia::verify {

// The tag on each load and store a probe names, unique in the module.
inline constexpr const char *kAccessTag = "pia.access";
// On a function: the pairs of its accesses proved apart, each a
// dictionary of `a` and `b` (the tags) and `goals` (the probe's goal ids).
inline constexpr const char *kDisjoint = "pia.disjoint";
// The tag on each loop an independence probe names (#806), and on a
// function the loops proved independent: each a dictionary of `loop` (the
// tag) and `goals`, every goal of every probe of the loop.
inline constexpr const char *kLoopTag = "pia.loop";
inline constexpr const char *kIndependent = "pia.independent";

struct AccessProbe {
  mlir::func::FuncOp fn;    // where the two accesses are
  mlir::func::FuncOp probe; // made at the module's end; erased when solved
  int64_t a = 0, b = 0;     // their tags
  // For an independence probe (#806), the loop's tag: its iterations
  // never touch one element when every probe of the loop holds.
  int64_t loop = -1;
};

// Makes the probes for every function of `module` that runs, at most
// `perFunction` for each, and tags the accesses they name.
std::vector<AccessProbe> raiseAccessProbes(mlir::ModuleOp module,
                                           unsigned perFunction = 16);

} // namespace pia::verify

#endif // PIA_VERIFY_ACCESSES_H
