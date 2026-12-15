#ifndef PIA_CODEGEN_TAILRETURNS_H
#define PIA_CODEGEN_TAILRETURNS_H

// A recursive function that returns a variant, such as the B+ tree's
// descent,
//
//   match step x with
//   | Err e -> Err e
//   | Ok n -> descend n
//
// reaches the end of LLVM's pipeline with its self call's result taken
// apart into fields, merged with the other arms' fields by one phi each,
// and put back together in a shared return block. TailCallElim only
// turns a call into a loop when the call's result is what is returned,
// so the call stays a call: a frame per level, and its saves and
// restores (#1082).
//
// `ReturnIntoSelfCallsPass` copies a small return block into each
// predecessor that ends in a call of the function itself and branches
// there unconditionally. InstCombine then folds the copied rebuild of the
// call's own fields back into the call's result, and TailCallElim, run
// after it, makes the call a branch to the top.

#include "llvm/IR/PassManager.h"

namespace pia::codegen {

struct ReturnIntoSelfCallsPass
    : llvm::OptionalPassInfoMixin<ReturnIntoSelfCallsPass> {
  llvm::PreservedAnalyses run(llvm::Function &f,
                              llvm::FunctionAnalysisManager &fam);
};

// The passes to run after LLVM's pipeline so that a self call whose
// fields are rebuilt in a shared return block becomes a loop:
// ReturnIntoSelfCallsPass, InstCombine, TailCallElim and SimplifyCFG.
llvm::FunctionPassManager selfTailCallPasses();

} // namespace pia::codegen

#endif // PIA_CODEGEN_TAILRETURNS_H
