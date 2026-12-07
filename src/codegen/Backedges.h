#ifndef PIA_CODEGEN_BACKEDGES_H
#define PIA_CODEGEN_BACKEDGES_H

// A loop that steps by a compare, such as a probe that moves on while the
// key it loaded is not the one it wants,
//
//   while go && i < n do if xs.[i] = x then go <- false else i <- i + 1
//
// reaches LLVM as a branch, which SimplifyCFG folds into a select and
// InstCombine into arithmetic on the compare: `i + zext (xs.[i] <> x)`.
// The backedge is only taken when that compare is true, so the step is
// always `i + 1` there, but the folded form makes the next index wait on
// this step's load, and the next load wait on the index: a chain of load
// latencies where a branch would let the CPU run ahead, and at sizes past
// the caches a chain of misses (#1091).
//
// `StepOnBackedgesPass` gives each loop header's phi the value its
// incoming value has on the backedge, given the latch's branch: an
// operand that is a select, `zext` or `sext` of a condition the branch
// decides is replaced by what it is on that edge. Nothing else changes:
// the exit edges keep the folded form, so a value read after the loop is
// still the compare's.

#include "llvm/IR/PassManager.h"

namespace pia::codegen {

struct StepOnBackedgesPass : llvm::OptionalPassInfoMixin<StepOnBackedgesPass> {
  llvm::PreservedAnalyses run(llvm::Function &f,
                              llvm::FunctionAnalysisManager &fam);
};

} // namespace pia::codegen

#endif // PIA_CODEGEN_BACKEDGES_H
