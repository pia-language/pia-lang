#include "codegen/RowReads.h"

#include <functional>
#include <optional>

#include "llvm/ADT/SmallVector.h"
#include "llvm/Analysis/MemoryLocation.h"
#include "llvm/Analysis/MemorySSA.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/Transforms/InstCombine/InstCombine.h"
#include "llvm/Transforms/Scalar/DeadStoreElimination.h"

namespace pia::codegen {
namespace {

// A copy of a row onto the stack: `slot` is written only by `stores`, in
// one block, each storing a value one of `loads` read from the same offset
// of `row` as it writes in the slot, and together they fill the slot. By
// the end of LLVM's pipeline InstCombine has split the one aggregate copy
// Codegen.cpp makes into such pieces.
struct RowCopy {
  llvm::AllocaInst *slot = nullptr;
  llvm::Value *row = nullptr;
  llvm::SmallVector<llvm::StoreInst *, 4> stores;
  llvm::SmallVector<llvm::LoadInst *, 4> loads;
  // Each read of the slot: a load of the slot or of an inbounds GEP chain
  // from it.
  llvm::SmallVector<llvm::LoadInst *, 4> reads;
  // The lifetime markers on the slot, dropped with it.
  llvm::SmallVector<llvm::Instruction *, 2> markers;
};

// Whether every use of `v`, the slot or a GEP from it, is an inbounds GEP
// (checked the same way), a simple load, or one of the stores that fill
// the slot, gathering the loads and stores.
bool onlyRead(llvm::Value *v, RowCopy &copy) {
  for (llvm::User *u : v->users()) {
    if (auto *store = llvm::dyn_cast<llvm::StoreInst>(u)) {
      if (store->getPointerOperand() != v || store->getValueOperand() == v)
        return false;
      copy.stores.push_back(store);
      continue;
    }
    if (auto *load = llvm::dyn_cast<llvm::LoadInst>(u)) {
      if (!load->isSimple())
        return false;
      copy.reads.push_back(load);
      continue;
    }
    if (auto *gep = llvm::dyn_cast<llvm::GetElementPtrInst>(u)) {
      if (gep->getPointerOperand() != v || !gep->isInBounds() ||
          !onlyRead(gep, copy))
        return false;
      continue;
    }
    if (auto *marker = llvm::dyn_cast<llvm::IntrinsicInst>(u)) {
      if (v == copy.slot && marker->isLifetimeStartOrEnd()) {
        copy.markers.push_back(marker);
        continue;
      }
    }
    return false;
  }
  return true;
}

// The copy `slot` holds, if it is one.
std::optional<RowCopy> rowCopy(llvm::AllocaInst *slot,
                               const llvm::DataLayout &layout) {
  if (!slot->isStaticAlloca())
    return std::nullopt;
  std::optional<llvm::TypeSize> size = slot->getAllocationSize(layout);
  if (!size || size->isScalable())
    return std::nullopt;
  uint64_t bytes = size->getFixedValue();
  RowCopy copy;
  copy.slot = slot;
  if (!onlyRead(slot, copy) || copy.stores.empty() || copy.reads.empty())
    return std::nullopt;
  llvm::BasicBlock *block = copy.stores.front()->getParent();
  llvm::SmallVector<bool, 64> filled(bytes, false);
  unsigned bitWidth = layout.getIndexTypeSizeInBits(slot->getType());
  for (llvm::StoreInst *store : copy.stores) {
    auto *load = llvm::dyn_cast<llvm::LoadInst>(store->getValueOperand());
    if (!store->isSimple() || !load || !load->isSimple() ||
        store->getParent() != block || load->getParent() != block)
      return std::nullopt;
    llvm::APInt to(bitWidth, 0), from(bitWidth, 0);
    llvm::Value *base =
        store->getPointerOperand()->stripAndAccumulateConstantOffsets(
            layout, to, /*AllowNonInbounds=*/false);
    llvm::Value *row =
        load->getPointerOperand()->stripAndAccumulateConstantOffsets(
            layout, from, /*AllowNonInbounds=*/false);
    if (base != slot || to != from || (copy.row && copy.row != row))
      return std::nullopt;
    copy.row = row;
    uint64_t at = to.getZExtValue();
    uint64_t n = layout.getTypeStoreSize(load->getType()).getFixedValue();
    if (at + n > bytes)
      return std::nullopt;
    for (uint64_t i = at; i < at + n; ++i)
      filled[i] = true;
    copy.loads.push_back(load);
  }
  // Every byte a read can see is a byte of the row, so a read inside the
  // slot is a read inside the row.
  if (!llvm::all_of(filled, [](bool b) { return b; }))
    return std::nullopt;
  return copy;
}

// `ptr`, the slot or a GEP chain from it, rebuilt on `row` before `at`.
llvm::Value *rebase(llvm::Value *ptr, llvm::AllocaInst *slot, llvm::Value *row,
                    llvm::Instruction *at) {
  if (ptr == slot)
    return row;
  auto *gep = llvm::cast<llvm::GetElementPtrInst>(ptr);
  llvm::Value *base = rebase(gep->getPointerOperand(), slot, row, at);
  llvm::SmallVector<llvm::Value *, 4> indices(gep->indices());
  llvm::IRBuilder<> b(at);
  return b.CreateInBoundsGEP(gep->getSourceElementType(), base, indices,
                             gep->getName() + ".row");
}

} // namespace

llvm::PreservedAnalyses
ReadRowsInPlacePass::run(llvm::Function &f,
                         llvm::FunctionAnalysisManager &fam) {
  const llvm::DataLayout &layout = f.getDataLayout();
  llvm::SmallVector<RowCopy, 4> copies;
  for (llvm::Instruction &inst : f.getEntryBlock())
    if (auto *slot = llvm::dyn_cast<llvm::AllocaInst>(&inst))
      if (std::optional<RowCopy> copy = rowCopy(slot, layout))
        copies.push_back(std::move(*copy));
  if (copies.empty())
    return llvm::PreservedAnalyses::all();

  auto &domTree = fam.getResult<llvm::DominatorTreeAnalysis>(f);
  auto &memorySSA = fam.getResult<llvm::MemorySSAAnalysis>(f).getMSSA();
  llvm::MemorySSAWalker *walker = memorySSA.getWalker();

  // Decide every read before changing anything, so that MemorySSA answers
  // about the function as it was built.
  llvm::SmallVector<std::pair<RowCopy *, llvm::LoadInst *>, 8> moves;
  for (RowCopy &copy : copies) {
    llvm::MemoryLocation row(
        copy.row, llvm::LocationSize::precise(
                      copy.slot->getAllocationSize(layout)->getFixedValue()));
    // The last write that may touch the row before the copy, the same for
    // every piece of it.
    llvm::MemoryAccess *atCopy = nullptr;
    bool whole = true;
    for (llvm::LoadInst *load : copy.loads) {
      llvm::MemoryUseOrDef *access = memorySSA.getMemoryAccess(load);
      llvm::MemoryAccess *clobber = access
                                        ? walker->getClobberingMemoryAccess(
                                              access->getDefiningAccess(), row)
                                        : nullptr;
      if (!clobber || (atCopy && atCopy != clobber))
        whole = false;
      atCopy = clobber;
    }
    if (!whole)
      continue;
    for (llvm::LoadInst *read : copy.reads) {
      // A read every store of the copy does not dominate may see the slot
      // before it is filled; leave it, and the copy, alone.
      if (!llvm::all_of(copy.stores, [&](llvm::StoreInst *store) {
            return domTree.dominates(store, read);
          }))
        continue;
      llvm::MemoryUseOrDef *access = memorySSA.getMemoryAccess(read);
      if (!access)
        continue;
      // The row is unchanged at the read when the last write that may
      // touch it is the one before the copy.
      llvm::MemoryAccess *atRead =
          walker->getClobberingMemoryAccess(access->getDefiningAccess(), row);
      if (atRead != atCopy)
        continue;
      moves.push_back({&copy, read});
    }
  }
  if (moves.empty())
    return llvm::PreservedAnalyses::all();

  for (auto [copy, read] : moves) {
    llvm::Value *ptr =
        rebase(read->getPointerOperand(), copy->slot, copy->row, read);
    read->setOperand(llvm::LoadInst::getPointerOperandIndex(), ptr);
  }

  // A copy no read uses any more goes, with its GEPs, markers and, when
  // nothing else reads it, the row's load.
  for (RowCopy &copy : copies) {
    bool unread = llvm::all_of(copy.slot->users(), [&](llvm::User *u) {
      std::function<bool(llvm::User *)> dead = [&](llvm::User *v) {
        if (llvm::isa<llvm::StoreInst>(v))
          return true;
        if (auto *marker = llvm::dyn_cast<llvm::IntrinsicInst>(v))
          return marker->isLifetimeStartOrEnd();
        auto *gep = llvm::dyn_cast<llvm::GetElementPtrInst>(v);
        return gep && llvm::all_of(gep->users(), dead);
      };
      return dead(u);
    });
    if (!unread)
      continue;
    llvm::SmallVector<llvm::Instruction *, 16> gone;
    std::function<void(llvm::Instruction *)> collect =
        [&](llvm::Instruction *inst) {
          for (llvm::User *u : inst->users())
            collect(llvm::cast<llvm::Instruction>(u));
          gone.push_back(inst);
        };
    collect(copy.slot);
    for (llvm::Instruction *inst : gone)
      inst->eraseFromParent();
    for (llvm::LoadInst *load : copy.loads)
      if (load->use_empty())
        load->eraseFromParent();
  }
  return llvm::PreservedAnalyses::none();
}

llvm::FunctionPassManager rowReadPasses() {
  llvm::FunctionPassManager fpm;
  fpm.addPass(ReadRowsInPlacePass());
  fpm.addPass(llvm::InstCombinePass());
  fpm.addPass(llvm::DSEPass());
  return fpm;
}

} // namespace pia::codegen
