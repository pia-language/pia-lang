#include "codegen/TailReturns.h"

#include "llvm/ADT/SetVector.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/ValueMap.h"
#include "llvm/Transforms/InstCombine/InstCombine.h"
#include "llvm/Transforms/Scalar/SimplifyCFG.h"
#include "llvm/Transforms/Scalar/TailRecursionElimination.h"
#include "llvm/Transforms/Utils/ValueMapper.h"

namespace pia::codegen {
namespace {

// The most instructions a return block may have to be copied: the phis
// that merge a variant's fields, the insertvalues that rebuild it and the
// return. Larger blocks are not a rebuild, and copying them grows code.
constexpr unsigned kMaxReturnBlock = 16;

// Whether `bb` holds only what rebuilds a returned value: phis,
// extractvalue, insertvalue, casts and the return.
bool rebuildsOnly(const llvm::BasicBlock &bb) {
  if (bb.size() > kMaxReturnBlock)
    return false;
  for (const llvm::Instruction &inst : bb)
    if (!llvm::isa<llvm::PHINode, llvm::ExtractValueInst, llvm::InsertValueInst,
                   llvm::CastInst, llvm::ReturnInst>(inst))
      return false;
  return true;
}

// Whether `pred` ends in a call of `f` followed by nothing but the
// extraction of its result's fields and an unconditional branch: the call
// is in tail position once the return is copied here.
bool endsInSelfCall(const llvm::BasicBlock &pred, const llvm::Function &f) {
  if (!llvm::isa<llvm::UncondBrInst>(pred.getTerminator()))
    return false;
  for (auto it = std::next(pred.rbegin()); it != pred.rend(); ++it) {
    if (auto *call = llvm::dyn_cast<llvm::CallInst>(&*it))
      return call->getCalledFunction() == &f;
    if (!llvm::isa<llvm::ExtractValueInst, llvm::CastInst>(*it))
      return false;
  }
  return false;
}

// Copies return block `bb` to the end of `pred`, which branches to it
// unconditionally: each phi of `bb` becomes its value from `pred`, the
// rest of `bb` is cloned in order, and `pred` leaves `bb`'s phis.
// LLVM's FoldReturnIntoUncondBranch only follows a phi, a bitcast or one
// extractvalue to the return, not a chain of insertvalues.
void copyReturnInto(llvm::BasicBlock &bb, llvm::BasicBlock &pred) {
  llvm::ValueToValueMapTy map;
  for (llvm::PHINode &phi : bb.phis())
    map[&phi] = phi.getIncomingValueForBlock(&pred);
  pred.getTerminator()->eraseFromParent();
  for (llvm::Instruction &inst : bb) {
    if (llvm::isa<llvm::PHINode>(inst))
      continue;
    llvm::Instruction *copy = inst.clone();
    copy->insertInto(&pred, pred.end());
    llvm::RemapInstruction(copy, map,
                           llvm::RF_NoModuleLevelChanges |
                               llvm::RF_IgnoreMissingLocals);
    map[&inst] = copy;
  }
  bb.removePredecessor(&pred);
}

} // namespace

llvm::PreservedAnalyses
ReturnIntoSelfCallsPass::run(llvm::Function &f,
                             llvm::FunctionAnalysisManager &) {
  llvm::SmallVector<llvm::ReturnInst *, 4> returns;
  for (llvm::BasicBlock &bb : f)
    if (auto *ret = llvm::dyn_cast<llvm::ReturnInst>(bb.getTerminator()))
      if (rebuildsOnly(bb))
        returns.push_back(ret);
  bool changed = false;
  for (llvm::ReturnInst *ret : returns) {
    llvm::BasicBlock *bb = ret->getParent();
    // copyReturnInto erases each predecessor's branch, so read them first.
    llvm::SmallSetVector<llvm::BasicBlock *, 4> preds;
    for (llvm::BasicBlock *pred : llvm::predecessors(bb))
      if (endsInSelfCall(*pred, f))
        preds.insert(pred);
    for (llvm::BasicBlock *pred : preds) {
      copyReturnInto(*bb, *pred);
      changed = true;
    }
  }
  return changed ? llvm::PreservedAnalyses::none()
                 : llvm::PreservedAnalyses::all();
}

llvm::FunctionPassManager selfTailCallPasses() {
  llvm::FunctionPassManager fpm;
  fpm.addPass(ReturnIntoSelfCallsPass());
  fpm.addPass(llvm::InstCombinePass());
  fpm.addPass(llvm::TailCallElimPass());
  fpm.addPass(llvm::SimplifyCFGPass());
  return fpm;
}

} // namespace pia::codegen
