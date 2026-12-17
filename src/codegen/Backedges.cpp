#include "codegen/Backedges.h"

#include <optional>

#include "support/Cat.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/Analysis/InstructionSimplify.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/PatternMatch.h"

namespace pia::codegen {
namespace {

// How far into a step's operands to look for a decided condition. The
// steps this is for are one or two operations deep: `i + zext c`, or a
// select between two of them.
constexpr unsigned kMaxDepth = 4;

// What the value of the latch's branch decides on the backedge, and the
// clones made for this edge, by original.
struct Edge {
  llvm::Value *cond;
  bool taken;
  llvm::Instruction *insertBefore;
  const llvm::DataLayout &layout;
  llvm::Loop *loop;
  llvm::DenseMap<llvm::Value *, llvm::Value *> done;
};

// What `v`, an i1, is when `cond` is `taken`. LLVM's isImpliedCondition
// splits `cond` only when `v` is a compare, so a true `a && b` (or a
// false `a || b`) is split here, for a `v` such as a phi of compares.
std::optional<bool> implied(llvm::Value *cond, bool taken, llvm::Value *v,
                            const llvm::DataLayout &layout, unsigned depth) {
  if (v == cond)
    return taken;
  if (std::optional<bool> known =
          llvm::isImpliedCondition(cond, v, layout, taken))
    return known;
  using namespace llvm::PatternMatch;
  llvm::Value *a, *b;
  if (depth < kMaxDepth &&
      (taken ? match(cond, m_LogicalAnd(m_Value(a), m_Value(b)))
             : match(cond, m_LogicalOr(m_Value(a), m_Value(b))))) {
    if (std::optional<bool> known = implied(a, taken, v, layout, depth + 1))
      return known;
    return implied(b, taken, v, layout, depth + 1);
  }
  return std::nullopt;
}

// Whether `v`, an i1, is decided on the edge.
std::optional<bool> decided(Edge &edge, llvm::Value *v) {
  return implied(edge.cond, edge.taken, v, edge.layout, 0);
}

// Only operations that compute a value from their operands are rebuilt;
// the clone runs where the original already did, on the same values.
bool rebuildable(const llvm::Instruction *inst) {
  if (llvm::isa<llvm::CastInst, llvm::SelectInst, llvm::CmpInst>(inst))
    return true;
  switch (inst->getOpcode()) {
  case llvm::Instruction::Add:
  case llvm::Instruction::Sub:
  case llvm::Instruction::Mul:
  case llvm::Instruction::And:
  case llvm::Instruction::Or:
  case llvm::Instruction::Xor:
  case llvm::Instruction::Shl:
  case llvm::Instruction::LShr:
  case llvm::Instruction::AShr:
    return true;
  default:
    return false;
  }
}

// `v` as it is on the edge: itself when nothing in it is decided there,
// otherwise a value built before the latch's branch with each decided
// condition replaced by its value.
llvm::Value *onEdge(Edge &edge, llvm::Value *v, unsigned depth) {
  // Any condition the branch decides, a phi of conditions included.
  if (v->getType()->isIntegerTy(1) && !llvm::isa<llvm::Constant>(v)) {
    if (std::optional<bool> known = decided(edge, v))
      return llvm::ConstantInt::getBool(v->getType(), *known);
  }
  auto *inst = llvm::dyn_cast<llvm::Instruction>(v);
  // A value from outside the loop, or a phi, is the same on every edge
  // out of the latch.
  if (!inst || llvm::isa<llvm::PHINode>(inst) || !edge.loop->contains(inst) ||
      depth > kMaxDepth || !rebuildable(inst))
    return v;
  if (auto it = edge.done.find(v); it != edge.done.end())
    return it->second;
  llvm::Value *result = v;
  if (auto *select = llvm::dyn_cast<llvm::SelectInst>(inst)) {
    if (std::optional<bool> known = decided(edge, select->getCondition()))
      result = onEdge(edge,
                      *known ? select->getTrueValue() : select->getFalseValue(),
                      depth + 1);
  }
  if (result == v) {
    llvm::SmallVector<llvm::Value *, 3> operands;
    bool changed = false;
    for (llvm::Value *operand : inst->operands()) {
      operands.push_back(onEdge(edge, operand, depth + 1));
      changed |= operands.back() != operand;
    }
    if (changed) {
      llvm::Instruction *clone = inst->clone();
      for (unsigned i = 0; i < operands.size(); ++i)
        clone->setOperand(i, operands[i]);
      clone->setName(cat(inst->getName(), ".step"));
      clone->insertBefore(edge.insertBefore->getIterator());
      result = clone;
      // `i + zext true` is `i + 1`. The clone computes the original's
      // value on this edge, so its flags still hold.
      if (llvm::Value *simple = llvm::simplifyInstruction(
              clone, llvm::SimplifyQuery(edge.layout))) {
        clone->eraseFromParent();
        result = simple;
      }
    }
  }
  edge.done[v] = result;
  return result;
}

// A latch's guard `c && g`, as LLVM writes it, `select c, g, false`,
// reads `g` only when `c` is true, so `g` may be computed as it is given
// `c`: `i + zext c < n` is `i + 1 < n` there, which leaves the guard's
// bound check off the compare as well. The same holds for `c || g` when
// `c` is false.
bool splitGuard(llvm::Value *guard, const llvm::DataLayout &layout,
                llvm::Loop *loop) {
  auto *select = llvm::dyn_cast<llvm::SelectInst>(guard);
  if (!select || !select->getType()->isIntegerTy(1))
    return false;
  using namespace llvm::PatternMatch;
  bool isAnd = match(select->getFalseValue(), m_Zero());
  bool isOr = match(select->getTrueValue(), m_One());
  if (isAnd == isOr)
    return false;
  unsigned arm = isAnd ? 1 : 2;
  Edge edge{select->getCondition(), isAnd, select, layout, loop, {}};
  llvm::Value *read = select->getOperand(arm);
  llvm::Value *given = onEdge(edge, read, 0);
  if (given == read)
    return false;
  select->setOperand(arm, given);
  return true;
}

bool stepLoop(llvm::Loop *loop, const llvm::DataLayout &layout) {
  bool changed = false;
  for (llvm::Loop *inner : *loop)
    changed |= stepLoop(inner, layout);
  // Every loop has a header; clang-tidy cannot see that.
  llvm::BasicBlock *header = loop->getHeader();
  if (!header)
    return changed;
  llvm::SmallVector<llvm::BasicBlock *, 2> latches;
  loop->getLoopLatches(latches);
  for (llvm::BasicBlock *latch : latches) {
    auto *branch = llvm::dyn_cast<llvm::CondBrInst>(latch->getTerminator());
    if (!branch || branch->getSuccessor(0) == branch->getSuccessor(1))
      continue;
    changed |= splitGuard(branch->getCondition(), layout, loop);
    Edge edge{branch->getCondition(),
              branch->getSuccessor(0) == header,
              branch,
              layout,
              loop,
              {}};
    for (llvm::PHINode &phi : header->phis()) {
      int index = phi.getBasicBlockIndex(latch);
      if (index < 0)
        continue;
      llvm::Value *incoming = phi.getIncomingValue(index);
      llvm::Value *stepped = onEdge(edge, incoming, 0);
      if (stepped == incoming)
        continue;
      phi.setIncomingValue(index, stepped);
      changed = true;
    }
  }
  return changed;
}

} // namespace

llvm::PreservedAnalyses
StepOnBackedgesPass::run(llvm::Function &f,
                         llvm::FunctionAnalysisManager &fam) {
  llvm::LoopInfo &loops = fam.getResult<llvm::LoopAnalysis>(f);
  const llvm::DataLayout &layout = f.getParent()->getDataLayout();
  bool changed = false;
  for (llvm::Loop *loop : loops)
    changed |= stepLoop(loop, layout);
  if (!changed)
    return llvm::PreservedAnalyses::all();
  // Only instructions and phi operands changed, never a block or edge.
  llvm::PreservedAnalyses kept;
  kept.preserveSet<llvm::CFGAnalyses>();
  return kept;
}

} // namespace pia::codegen
