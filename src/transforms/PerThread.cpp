#include "transforms/PerThread.h"

#include "dialect/ContractDialect.h"
#include "dialect/PiaDialect.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/Builders.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/ADT/StringSet.h"

namespace pia::transforms {

using mlir::func::CallOp;
using mlir::func::FuncOp;

void settlePerThread(mlir::ModuleOp module) {
  llvm::StringMap<StateOp> states;
  llvm::SmallVector<mlir::Attribute> symbols;
  llvm::StringSet<> named;
  module.walk([&](StateOp s) {
    auto key = s->getAttrOfType<mlir::StringAttr>("pia.per_thread");
    if (!key)
      return;
    states.try_emplace(key.getValue(), s);
    // Leaf `i` of a record has its own global, `symbol$i`, or lies in one for
    // the whole record. A module's own state has a `$` before its name.
    auto [record, leaf] = s.getSymbol().rsplit('$');
    const bool part = !leaf.empty() && leaf.find_first_not_of("0123456789") ==
                                           llvm::StringRef::npos;
    for (llvm::StringRef name : {s.getSymbol(), part ? record : s.getSymbol()})
      if (named.insert(name).second)
        symbols.push_back(mlir::StringAttr::get(module.getContext(), name));
  });
  if (states.empty())
    return;
  module->setAttr("pia.per_thread",
                  mlir::ArrayAttr::get(module.getContext(), symbols));

  // Whether `use` only passes the state on, or is about a call that may.
  auto passes = [&](mlir::OpOperand &use) {
    if (mlir::isa<ShareOp, contract::HavocOthersOp>(use.getOwner()))
      return true;
    auto call = mlir::dyn_cast<CallOp>(use.getOwner());
    auto f = call ? module.lookupSymbol<FuncOp>(call.getCallee()) : FuncOp();
    return f && f.getArgAttr(use.getOperandNumber(), "pia.static");
  };
  for (FuncOp f : module.getOps<FuncOp>()) {
    if (f.isExternal())
      continue;
    for (unsigned i = 0; i < f.getNumArguments(); ++i) {
      auto key = f.getArgAttrOfType<mlir::StringAttr>(i, "pia.per_thread");
      auto s = key ? states.find(key.getValue()) : states.end();
      if (s == states.end())
        continue;
      mlir::BlockArgument arg = f.getArgument(i);
      llvm::SmallVector<mlir::OpOperand *> own;
      // A debugger finds a state by its own name, and `-g` must not make a
      // function that only passes one on look its thread's up.
      for (mlir::Operation *user : llvm::make_early_inc_range(arg.getUsers()))
        if (mlir::isa<DebugLocalOp>(user))
          user->erase();
      for (mlir::OpOperand &use : arg.getUses())
        if (!passes(use))
          own.push_back(&use);
      if (own.empty())
        continue;
      auto b = mlir::OpBuilder::atBlockBegin(&f.getBody().front());
      auto here = mlir::cast<StateOp>(b.clone(*s->second));
      here->setLoc(f.getLoc());
      for (mlir::OpOperand *use : own)
        use->set(here.getResult());
    }
  }
  module.walk([&](StateOp s) {
    if (!s->hasAttr("pia.per_thread") ||
        !s->getParentOfType<FuncOp>()->hasAttr("pia.may_reenter") ||
        llvm::all_of(s->getUses(), passes))
      return;
    // Under -g the location holds the function's debug records as well.
    auto line = s.getLoc()->findInstanceOf<mlir::FileLineColLoc>();
    mlir::emitError(line ? mlir::Location(line) : s.getLoc())
        << "a function that uses a state of its thread's own, @per_thread, "
           "cannot wait or be left: it may go on in another thread";
    module->setAttr(kRefused, mlir::UnitAttr::get(module.getContext()));
  });
}

} // namespace pia::transforms
