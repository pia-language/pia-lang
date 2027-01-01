#include "verify/Reindex.h"

#include <algorithm>
#include <optional>

#include "mlir/Dialect/SMT/IR/SMTOps.h"
#include "mlir/Dialect/SMT/IR/SMTTypes.h"
#include "mlir/IR/Builders.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/SmallVector.h"

namespace pia::verify {
namespace {

using mlir::BlockArgument;
using mlir::OpBuilder;
using mlir::Operation;
using mlir::Value;

// The values of the body that depend on `q`, its results included where an
// op's nested region reads one. A post-order walk visits each op after the
// ops before it and after its own nested ops.
llvm::DenseSet<Value> dependents(mlir::Block &body, BlockArgument q) {
  llvm::DenseSet<Value> deps{q};
  for (Operation &top : body) {
    top.walk([&](Operation *op) {
      bool reads = llvm::any_of(op->getOperands(),
                                [&](Value v) { return deps.contains(v); });
      if (!reads)
        op->walk([&](Operation *in) {
          if (in != op)
            reads = reads || llvm::any_of(in->getResults(), [&](Value v) {
                      return deps.contains(v);
                    });
        });
      if (reads)
        deps.insert(op->result_begin(), op->result_end());
    });
  }
  return deps;
}

// The summands of `v`, through the bit-vector additions that depend on `q`.
void summands(Value v, const llvm::DenseSet<Value> &deps,
              llvm::SmallVectorImpl<Value> &out) {
  auto add = v.getDefiningOp<mlir::smt::BVAddOp>();
  if (add && deps.contains(v)) {
    summands(add.getLhs(), deps, out);
    summands(add.getRhs(), deps, out);
    return;
  }
  out.push_back(v);
}

// The offset `c` of an argument `c + q`: its summands other than `q`, in a
// canonical order, or none when the argument is not such a sum.
std::optional<llvm::SmallVector<Value>>
offsetOf(Value arg, BlockArgument q, const llvm::DenseSet<Value> &deps) {
  llvm::SmallVector<Value> parts;
  summands(arg, deps, parts);
  llvm::SmallVector<Value> rest;
  unsigned seen = 0;
  for (Value p : parts) {
    if (p == q) {
      ++seen;
      continue;
    }
    if (deps.contains(p))
      return std::nullopt;
    rest.push_back(p);
  }
  if (seen != 1 || rest.empty())
    return std::nullopt;
  llvm::sort(rest, [](Value a, Value b) {
    return a.getAsOpaquePointer() < b.getAsOpaquePointer();
  });
  return rest;
}

// The ops of `body` that `values` are computed from, in block order, or
// none when one of them is in a nested region or holds one.
std::optional<llvm::SmallVector<Operation *>>
sliceOf(mlir::Block &body, llvm::ArrayRef<Value> values) {
  llvm::SetVector<Operation *> slice;
  llvm::SmallVector<Value> work(values.begin(), values.end());
  while (!work.empty()) {
    Value v = work.pop_back_val();
    if (auto a = mlir::dyn_cast<BlockArgument>(v)) {
      // An argument of the body itself is a bound variable, which `values`
      // never depend on; one of an enclosing block is in scope throughout.
      // That block may still be being built, and then has no parent yet.
      Operation *binder = a.getOwner()->getParentOp();
      if (a.getOwner() != &body && binder &&
          body.getParentOp()->isAncestor(binder))
        return std::nullopt;
      continue;
    }
    Operation *def = v.getDefiningOp();
    if (!body.getParentOp()->isProperAncestor(def))
      continue;
    if (def->getBlock() != &body || def->getNumRegions() > 0)
      return std::nullopt;
    if (!slice.insert(def))
      continue;
    work.append(def->operand_begin(), def->operand_end());
  }
  llvm::SmallVector<Operation *> ordered(slice.begin(), slice.end());
  llvm::sort(ordered,
             [](Operation *a, Operation *b) { return a->isBeforeInBlock(b); });
  return ordered;
}

} // namespace

bool reindexOffsets(Operation *quantifier,
                    const llvm::DenseSet<Value> &unfolded) {
  if (!mlir::isa<mlir::smt::ForallOp, mlir::smt::ExistsOp>(quantifier))
    return false;
  mlir::Region &region = quantifier->getRegion(0);
  if (!region.hasOneBlock())
    return false;
  mlir::Block &body = region.front();
  // Ops already moved or made, which the next variable's ops follow.
  Operation *after = nullptr;
  bool changed = false;
  for (BlockArgument q : body.getArguments()) {
    auto type = mlir::dyn_cast<mlir::smt::BitVectorType>(q.getType());
    if (!type)
      continue;
    llvm::DenseSet<Value> deps = dependents(body, q);
    std::optional<llvm::SmallVector<Value>> offset;
    bool usable = true;
    // A body that already reads `q` bare, as an argument or as an index,
    // has a trigger on the bare variable, and its author chose the
    // absolute form: `dst.[j] = sym (j - o)` keeps it (Pia.Image.Gif.Lzw).
    quantifier->walk([&](Operation *op) {
      if (auto apply = mlir::dyn_cast<mlir::smt::ApplyFuncOp>(op))
        usable = usable && !llvm::is_contained(apply.getArgs(), q);
      if (auto select = mlir::dyn_cast<mlir::smt::ArraySelectOp>(op))
        usable = usable && select.getIndex() != q;
    });
    quantifier->walk([&](mlir::smt::ApplyFuncOp apply) {
      for (Value arg : apply.getArgs()) {
        if (!usable || !deps.contains(arg))
          continue;
        if (unfolded.contains(apply.getFunc())) {
          usable = false;
          continue;
        }
        auto c = offsetOf(arg, q, deps);
        if (!c || (offset && *offset != *c)) {
          usable = false;
          continue;
        }
        offset = std::move(c);
      }
    });
    // A constant offset, as a successor `nb b (j + 1)` has, is left as
    // written: goals name such a cell the same way, and restating facts
    // like it made a proof in Pia.Mem.Map give up.
    if (!usable || !offset || llvm::all_of(*offset, [](Value v) {
          return v.getDefiningOp<mlir::smt::BVConstantOp>() != nullptr;
        }))
      continue;
    std::optional<llvm::SmallVector<Operation *>> slice =
        sliceOf(body, *offset);
    if (!slice)
      continue;
    // The offset is computed first, then `q - c`, and every other use of
    // `q` reads that.
    OpBuilder b(quantifier->getContext());
    for (Operation *op : *slice) {
      // Ops an earlier variable's offset moved up are already in place.
      if (after && !after->isBeforeInBlock(op))
        continue;
      if (after)
        op->moveAfter(after);
      else
        op->moveBefore(&body, body.begin());
      after = op;
    }
    if (after)
      b.setInsertionPointAfter(after);
    else
      b.setInsertionPointToStart(&body);
    Value c = (*offset)[0];
    for (Value v : llvm::ArrayRef<Value>(*offset).drop_front())
      c = mlir::smt::BVAddOp::create(b, quantifier->getLoc(), type, c, v);
    Value negated =
        mlir::smt::BVNegOp::create(b, quantifier->getLoc(), type, c);
    auto shifted =
        mlir::smt::BVAddOp::create(b, quantifier->getLoc(), type, q, negated);
    q.replaceAllUsesExcept(shifted, shifted.getOperation());
    after = shifted.getOperation();
    changed = true;
  }
  return changed;
}

} // namespace pia::verify
