#include "codegen/HighProducts.h"

#include "llvm/ADT/STLExtras.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"

namespace pia::codegen {
namespace {

constexpr llvm::StringLiteral kHidden = "pia.umulh";

llvm::FunctionCallee hidden(llvm::Module &m) {
  llvm::Type *i64 = llvm::Type::getInt64Ty(m.getContext());
  llvm::FunctionCallee callee = m.getOrInsertFunction(kHidden, i64, i64, i64);
  auto *f = llvm::cast<llvm::Function>(callee.getCallee());
  f->setDoesNotAccessMemory();
  f->setDoesNotThrow();
  f->setWillReturn();
  f->setSpeculatable();
  return callee;
}

} // namespace

llvm::PreservedAnalyses
HideHighProductsPass::run(llvm::Function &f, llvm::FunctionAnalysisManager &) {
  bool changed = false;
  for (llvm::Instruction &inst :
       llvm::make_early_inc_range(llvm::instructions(f))) {
    auto *high = llvm::dyn_cast<llvm::IntrinsicInst>(&inst);
    if (!high || high->getIntrinsicID() != llvm::Intrinsic::umulh ||
        !high->getType()->isIntegerTy(64))
      continue;
    llvm::IRBuilder<> b(high);
    high->replaceAllUsesWith(
        b.CreateCall(hidden(*f.getParent()),
                     {high->getArgOperand(0), high->getArgOperand(1)}));
    high->eraseFromParent();
    changed = true;
  }
  if (!changed)
    return llvm::PreservedAnalyses::all();
  llvm::PreservedAnalyses kept;
  kept.preserveSet<llvm::CFGAnalyses>();
  return kept;
}

void showHighProducts(llvm::Module &m) {
  llvm::Function *f = m.getFunction(kHidden);
  if (!f)
    return;
  for (llvm::User *user : llvm::make_early_inc_range(f->users())) {
    auto *call = llvm::cast<llvm::CallInst>(user);
    llvm::IRBuilder<> b(call);
    call->replaceAllUsesWith(b.CreateBinaryIntrinsic(llvm::Intrinsic::umulh,
                                                     call->getArgOperand(0),
                                                     call->getArgOperand(1)));
    call->eraseFromParent();
  }
  f->eraseFromParent();
}

} // namespace pia::codegen
