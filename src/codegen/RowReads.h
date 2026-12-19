#ifndef PIA_CODEGEN_ROWREADS_H
#define PIA_CODEGEN_ROWREADS_H

// A fixed-array field of a buffer element, such as a string's 30 inline
// bytes in `xs.[k]`, is a value: codegen copies the row onto the stack
// (Codegen.cpp's LoadLowering), as one load of the row and one store into
// an alloca, where the load is (#1583). After inlining, the copy still
// sits above the branch that picks the arm that reads it, so a match on a
// variant pays for the row on every arm, and a random read misses the
// cache on a row it never looks at.
//
// `ReadRowsInPlacePass` reads such a copy at its source instead: each load
// from the alloca becomes a load from the same offset of the row, where
// MemorySSA shows nothing may write the row between the copy and that
// load. The copy, then unread, is deleted.

#include "llvm/IR/PassManager.h"

namespace pia::codegen {

struct ReadRowsInPlacePass : llvm::OptionalPassInfoMixin<ReadRowsInPlacePass> {
  llvm::PreservedAnalyses run(llvm::Function &f,
                              llvm::FunctionAnalysisManager &fam);
};

// ReadRowsInPlacePass, then InstCombine and dead-store elimination to
// clear what the moved reads leave behind.
llvm::FunctionPassManager rowReadPasses();

} // namespace pia::codegen

#endif // PIA_CODEGEN_ROWREADS_H
