#ifndef PIA_CODEGEN_HIGHPRODUCTS_H
#define PIA_CODEGEN_HIGHPRODUCTS_H

// The upper 64 bits of a 64 by 64 bit product, which Pia code writes as a
// sum of four 32-bit products, reach LLVM's vectorisers as `llvm.umulh.i64`:
// AggressiveInstCombine knows the sum. A CPU has one instruction for it,
// and x86-64 and arm64 have no vector form, but LLVM's cost model gives a
// vector of them the price of any simple intrinsic, so the SLP vectoriser
// packs a few together, and each lane is then multiplied in 32-bit pieces
// again (#2266).
//
// `HideHighProductsPass`, run before the vectorisers, makes each a call of
// a function without a body or a vector form, `pia.umulh`, which reads and
// writes nothing. (An i128 product would not do: InstCombine, which runs
// between the vectorisers, makes it `llvm.umulh.i64` again.)
// `showHighProducts`, run after the pipeline, puts the intrinsic back,
// which instruction selection joins with the lower half's `mul` into one
// multiplication.

#include "llvm/IR/PassManager.h"

namespace pia::codegen {

struct HideHighProductsPass
    : llvm::OptionalPassInfoMixin<HideHighProductsPass> {
  llvm::PreservedAnalyses run(llvm::Function &f,
                              llvm::FunctionAnalysisManager &fam);
};

void showHighProducts(llvm::Module &m);

} // namespace pia::codegen

#endif // PIA_CODEGEN_HIGHPRODUCTS_H
