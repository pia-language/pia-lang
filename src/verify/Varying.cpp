#include "verify/Varying.h"

#include <vector>

#include "dialect/PiaDialect.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/StringMap.h"

using mlir::Operation;

namespace pia::verify {

// An atomic op (ADR 0052): another task may write the cell between any two
// of them, so a function that has one never defines a value.
bool isAtomicOp(Operation *op) {
  return mlir::isa<AtomicNewOp, AtomicLoadOp, AtomicStoreOp, AtomicRmwOp,
                   AtomicCasOp, FenceOp, StateLockOp>(op);
}

// An op whose result its operands do not decide: an atomic one, or a call XX A
// value that a spread gathers is the other iterations', not C's, and a cast is
// a view within what it was given.
bool mayVary(Operation *op) {
  if (auto f = mlir::dyn_cast<ForeignOp>(op))
    return !f->hasAttr("pia.gather");
  if (mlir::isa<ViewOp>(op))
    return !op->hasAttr("pia.within");
  if (mlir::isa<BoxCallOp>(op))
    return !op->hasAttr("pia.function");
  return isAtomicOp(op) || mlir::isa<mlir::func::CallIndirectOp, StateOp>(op);
}

// Whether the interface that `f` was imported from says that two calls with
// the same arguments may differ (ADR 0069).
bool saidToVary(mlir::func::FuncOp f) {
  return f->hasAttr("pia.impure") || f->hasAttr("pia.one_task") ||
         f->hasAttr("pia.reenters");
}

llvm::DenseSet<Operation *> varyingFunctions(mlir::ModuleOp module) {
  llvm::DenseSet<Operation *> varying;
  llvm::StringMap<mlir::func::FuncOp> functions;
  for (auto f : module.getOps<mlir::func::FuncOp>())
    functions[f.getSymName()] = f;
  llvm::DenseMap<Operation *, std::vector<mlir::func::FuncOp>> callers;
  std::vector<mlir::func::FuncOp> todo;
  auto mark = [&](mlir::func::FuncOp f) {
    if (varying.insert(f).second)
      todo.push_back(f);
  };
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    // A term, which is its arguments' alone.
    if (f->hasAttr(PiaDialect::getSpecAttrName()) ||
        f->hasAttr(PiaDialect::getAbstractAttrName()) ||
        f->hasAttr(PiaDialect::getLemmaAttrName()) ||
        f->hasAttr("pia.generic_eq"))
      continue;
    const bool foreign = f->hasAttr("pia.extern");
    if (foreign || f->hasAttr(PiaDialect::getImportAttrName())) {
      if (foreign || saidToVary(f))
        mark(f);
      continue;
    }
    f.walk([&](Operation *op) {
      if (mayVary(op))
        mark(f);
      if (auto c = mlir::dyn_cast<mlir::func::CallOp>(op);
          c && !c->hasAttr("pia.in_contract"))
        if (auto callee = functions.lookup(c.getCallee()))
          callers[callee].push_back(f);
    });
  }
  while (!todo.empty()) {
    mlir::func::FuncOp f = todo.back();
    todo.pop_back();
    if (auto of = callers.find(f); of != callers.end())
      for (mlir::func::FuncOp caller : of->second)
        mark(caller);
  }
  return varying;
}

} // namespace pia::verify
