// Executable contracts (ADR 0101, section 3): in a test build, the `ensures`
// of a function that `piac --test` runs is code that says whether it held.
//
// IRGen writes each such `ensures` as a `pia_contract.check`. This pass
// replaces it, before eraseContracts, with a computation of each of its
// clauses (the conjuncts of its predicate) that means what the proof means:
//
//   - integers are 128-bit, and arithmetic that leaves them is reported;
//   - a spec function with a body is compiled, its `requires` checked;
//   - a quantifier over a finite range is a loop;
//   - `old` of a buffer reads a copy made on entry;
//   - `&&`, `||`, `==>` and `if` evaluate a side only when it decides.
//
// Each clause ends in a call of the C function
//
//   void pia_test_clause(int32_t clause, int32_t verdict);
//
// with a Verdict below. A clause with no meaning in code (a real, an
// unbounded quantifier, an abstract function) is left out and listed.

#ifndef PIA_CODEGEN_EXECUTABLECONTRACTS_H
#define PIA_CODEGEN_EXECUTABLECONTRACTS_H

#include <map>
#include <string>
#include <vector>

#include "mlir/IR/BuiltinOps.h"
#include "mlir/Support/LLVM.h"

namespace pia::codegen {

// What a clause's evaluation came to. Only Holds and Broken decide it.
enum class Verdict {
  Broken = 0,
  Holds = 1,
  Overflow = 2,   // a value left 128 bits
  Undefined = 3,  // a division by zero, an index out of bounds, or a spec
                  // function called outside its `requires`
  Unfinished = 4, // it ran out of steps, or recursed too deeply
};

// A clause that has no code, by its function and its number in it.
struct NotRunnable {
  std::string function;
  unsigned clause;
  std::string why;
};

// What the pass made of a module's checks.
struct ExecutedContracts {
  std::map<std::string, unsigned> clauses; // how many each function has
  std::vector<NotRunnable> notRunnable;
};

// Compiles every `pia_contract.check` of the module, whose context has the
// arith, func, memref and scf dialects loaded. Fails only on an internal
// error: a clause that cannot run is listed in `out`.
mlir::LogicalResult executeContracts(mlir::ModuleOp module,
                                     ExecutedContracts &out);

// Registers the pass as pia-opt's --pia-execute-contracts, with a remark
// for each clause that has no code.
void registerExecuteContracts();

} // namespace pia::codegen

#endif // PIA_CODEGEN_EXECUTABLECONTRACTS_H
