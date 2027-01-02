#include "transforms/SpecState.h"

#include <utility>

#include "dialect/PiaDialect.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/IR/Builders.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/SmallVector.h"

namespace pia::transforms {

using mlir::OpBuilder;
using mlir::Type;
using mlir::Value;

void eraseSpecState(mlir::ModuleOp module) {
  // A spec function, lemma or axiom goes whole later, and its body may
  // return a spec field it was passed, as `view m = m.abs` does: its
  // parameters stay until then, or the return would keep a use of an
  // erased argument (#1479).
  auto specArgs = [](mlir::func::FuncOp f) {
    llvm::BitVector out(f.getNumArguments());
    if (f->hasAttr(PiaDialect::getLemmaAttrName()) ||
        f->hasAttr(PiaDialect::getSpecAttrName()) ||
        f->hasAttr(PiaDialect::getAxiomAttrName()))
      return out;
    for (unsigned i = 0; i < f.getNumArguments(); ++i)
      if (f.getArgAttr(i, PiaDialect::getSpecStateAttrName()))
        out.set(i);
    return out;
  };
  auto specResult = [](mlir::func::FuncOp f, unsigned i) {
    return f && static_cast<bool>(
                    f.getResultAttr(i, PiaDialect::getSpecStateAttrName()));
  };
  // What a function hands back of a spec parameter that it may write is spec
  // state too (#2585). The results it hands back are its last ones, in the
  // order of the parameters.
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    llvm::BitVector spec = specArgs(f);
    unsigned r = f.getNumResults();
    for (unsigned i = f.getNumArguments(); i > 0 && r > 0; --i)
      if (f.getArgAttr(i - 1, "pia.threaded")) {
        --r;
        if (spec.test(i - 1))
          f.setResultAttr(r, PiaDialect::getSpecStateAttrName(),
                          mlir::UnitAttr::get(module.getContext()));
      }
  }
  // A call to a spec function, lemma or axiom only computes spec state.
  auto specOnlyCallee = [&](mlir::func::CallOp call) {
    auto f = module.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
    return f && (f->hasAttr(PiaDialect::getLemmaAttrName()) ||
                 f->hasAttr(PiaDialect::getSpecAttrName()) ||
                 f->hasAttr(PiaDialect::getAxiomAttrName()));
  };
  llvm::SetVector<mlir::Operation *> doomed;
  llvm::SmallVector<Value> work;
  llvm::DenseSet<Value> seen;
  auto push = [&](Value v) {
    if (seen.insert(v).second)
      work.push_back(v);
  };
  module.walk([&](mlir::Operation *op) {
    if (op->hasAttr(PiaDialect::getSpecStateAttrName())) {
      doomed.insert(op);
      for (Value r : op->getResults())
        push(r);
    }
    // A spec field's leaf in a callee's result (ADR 0058).
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op)) {
      auto f = module.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
      for (unsigned i = 0; i < call.getNumResults(); ++i)
        if (specResult(f, i))
          push(call.getResult(i));
    }
    // A frame keeps its parameters, and with them their spec fields: the
    // two functions that run a generator or a task return it whole (#77).
    if (auto ret = mlir::dyn_cast<mlir::func::ReturnOp>(op)) {
      auto f = ret->getParentOfType<mlir::func::FuncOp>();
      for (unsigned i = 0; i < ret.getNumOperands(); ++i)
        if (ret.getOperand(i).getDefiningOp<GeneratorOp>() && specResult(f, i))
          push(ret.getOperand(i));
    }
  });
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    if (f.isExternal())
      continue;
    llvm::BitVector spec = specArgs(f);
    for (unsigned i : spec.set_bits())
      push(f.getArgument(i));
  }
  // Spec state that a record held moves through structured control flow
  // once records are scalarized (ADR 0058): what a loop or branch carries
  // stays spec state, and the operand that carried it becomes pia.erased.
  llvm::SmallVector<std::pair<mlir::Operation *, unsigned>> erasedOperands;
  while (!work.empty()) {
    Value v = work.pop_back_val();
    for (mlir::OpOperand &use : v.getUses()) {
      mlir::Operation *user = use.getOwner();
      unsigned at = use.getOperandNumber();
      if (doomed.contains(user))
        continue;
      // A spec argument that a spec function computes, as in
      // `f (pick bj i)`: the call goes with the argument it feeds.
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(user)) {
        if (specOnlyCallee(call)) {
          doomed.insert(user);
          for (Value r : user->getResults())
            push(r);
        }
        continue; // otherwise dropped below
      }
      if (mlir::isa<mlir::func::ReturnOp>(user))
        continue; // dropped below, with the result
      if (mlir::isa<GeneratorOp>(user))
        continue; // dropped below, with the frame's field

      if (auto yield = mlir::dyn_cast<mlir::scf::YieldOp>(user)) {
        erasedOperands.push_back({user, at});
        mlir::Operation *parent = yield->getParentOp();
        if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(parent)) {
          push(loop.getResult(at));
          push(loop.getRegionIterArgs()[at]);
        } else if (mlir::isa<mlir::scf::IfOp, mlir::scf::IndexSwitchOp>(
                       parent)) {
          push(parent->getResult(at));
        } else if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(parent)) {
          push(loop.getBeforeArguments()[at]);
        }
        continue;
      }
      if (auto cond = mlir::dyn_cast<mlir::scf::ConditionOp>(user)) {
        erasedOperands.push_back({user, at});
        if (at > 0) {
          auto loop = mlir::cast<mlir::scf::WhileOp>(cond->getParentOp());
          push(loop.getAfterArguments()[at - 1]);
          push(loop.getResult(at - 1));
        }
        continue;
      }
      if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(user)) {
        if (at >= loop.getNumControlOperands()) {
          unsigned k = at - loop.getNumControlOperands();
          erasedOperands.push_back({user, at});
          push(loop.getRegionIterArgs()[k]);
          push(loop.getResult(k));
        }
        continue;
      }
      if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(user)) {
        erasedOperands.push_back({user, at});
        push(loop.getBeforeArguments()[at]);
        continue;
      }
      // A branch on spec state, as in `f (if h then bj.[0] else 0)`: code
      // reads spec state only to compute spec state, so the whole branch
      // goes, and what it yields is spec state.
      if (mlir::isa<mlir::scf::IfOp, mlir::scf::IndexSwitchOp>(user) &&
          at == 0) {
        doomed.insert(user);
        for (Value r : user->getResults())
          push(r);
        continue;
      }
      if (user->getNumRegions() > 0)
        continue;
      doomed.insert(user);
      for (Value r : user->getResults())
        push(r);
    }
  }
  // An op inside a doomed branch goes with the branch, not on its own.
  llvm::SmallVector<mlir::Operation *> nested;
  for (mlir::Operation *op : doomed)
    for (mlir::Operation *p = op->getParentOp(); p; p = p->getParentOp())
      if (doomed.contains(p)) {
        nested.push_back(op);
        break;
      }
  for (mlir::Operation *op : nested)
    doomed.remove(op);
  for (auto [op, at] : erasedOperands) {
    if (doomed.contains(op))
      continue;
    OpBuilder b(op);
    Value v = op->getOperand(at);
    op->setOperand(at, ErasedOp::create(b, op->getLoc(), v.getType()));
  }
  // The results that are spec fields' leaves, which go below.
  llvm::DenseMap<mlir::Operation *, llvm::BitVector> specResults;
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    llvm::BitVector r(f.getNumResults());
    for (unsigned i = 0; i < f.getNumResults(); ++i)
      if (specResult(f, i))
        r.set(i);
    if (r.any())
      specResults[f] = r;
  }
  // Each call drops the arguments for its callee's spec parameters.
  module.walk([&](mlir::func::CallOp call) {
    auto f = module.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
    if (!f)
      return;
    llvm::BitVector spec = specArgs(f);
    if (spec.any())
      call->eraseOperands(spec);
  });
  // What steps a task passes the buffers of its body's statics last.
  module.walk([&](GeneratorOp step) {
    auto f = module.lookupSymbol<mlir::func::FuncOp>(step.getBody());
    if (!f || step.getStart())
      return;
    llvm::BitVector spec = specArgs(f);
    llvm::BitVector gone(step->getNumOperands());
    unsigned at = step->getNumOperands();
    for (unsigned i = f.getNumArguments();
         i > 0 && at > 0 && f.getArgAttr(i - 1, "pia.static"); --i) {
      --at;
      if (spec.test(i - 1))
        gone.set(at);
    }
    if (gone.any())
      step->eraseOperands(gone);
  });
  // So does one that makes or steps a frame, for its spec fields.
  llvm::SmallVector<GeneratorOp> frames;
  module.walk([&](GeneratorOp op) {
    llvm::BitVector gone(op->getNumOperands());
    for (mlir::OpOperand &o : op->getOpOperands())
      if (seen.contains(o.get()))
        gone.set(o.getOperandNumber());
    if (gone.any())
      op->eraseOperands(gone);
    if (llvm::any_of(op->getResults(),
                     [&](Value r) { return seen.contains(r); }))
      frames.push_back(op);
  });
  // A call keeps an argument that is spec state where its callee has no spec
  // parameter: a field of type `int` is proof only by its type, as in
  // `give m { i = i; owner = owner m }`, and goes in codegen.
  for (mlir::Operation *op : doomed)
    for (mlir::OpOperand &use : llvm::make_early_inc_range(op->getUses()))
      if (mlir::isa<mlir::func::CallOp>(use.getOwner()) &&
          !doomed.contains(use.getOwner())) {
        OpBuilder b(use.getOwner());
        use.set(ErasedOp::create(b, op->getLoc(), use.get().getType()));
      }
  for (mlir::Operation *op : doomed)
    op->dropAllUses();
  for (mlir::Operation *op : doomed)
    op->dropAllReferences();
  for (mlir::Operation *op : doomed)
    op->erase();
  // A spec result goes from the function, its returns and its calls,
  // whose uses of it went with the spec state above. The returns go
  // first: a function may return a spec result of a call it makes, and
  // that call is rebuilt below, so a return still using it would hold a
  // use of an erased op.
  for (auto &entry : specResults) {
    const llvm::BitVector &r = entry.second;
    mlir::cast<mlir::func::FuncOp>(entry.first)
        .walk([&](mlir::func::ReturnOp ret) { ret->eraseOperands(r); });
  }
  for (GeneratorOp op : frames) {
    llvm::SmallVector<Value> kept;
    llvm::SmallVector<Type> types;
    for (Value r : op->getResults())
      if (!seen.contains(r)) {
        kept.push_back(r);
        types.push_back(r.getType());
      }
    OpBuilder b(op);
    auto fresh =
        GeneratorOp::create(b, op.getLoc(), types, op.getBody(), op.getStart(),
                            op.getTask(), op->getOperands());
    fresh->setDiscardableAttrs(op->getDiscardableAttrDictionary());
    for (auto [r, now] : llvm::zip_equal(kept, fresh->getResults()))
      r.replaceAllUsesWith(now);
    op.erase();
  }
  llvm::SmallVector<mlir::func::CallOp> calls;
  module.walk([&](mlir::func::CallOp call) { calls.push_back(call); });
  for (mlir::func::CallOp call : calls) {
    auto f = module.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
    auto r = f ? specResults.find(f) : specResults.end();
    if (r == specResults.end())
      continue;
    llvm::SmallVector<Type> kept;
    for (unsigned i = 0; i < call.getNumResults(); ++i)
      if (!r->second.test(i))
        kept.push_back(call.getResult(i).getType());
    OpBuilder b(call);
    auto fresh = mlir::func::CallOp::create(b, call.getLoc(), call.getCallee(),
                                            kept, call.getOperands());
    fresh->setDiscardableAttrs(call->getDiscardableAttrDictionary());
    unsigned k = 0;
    for (unsigned i = 0; i < call.getNumResults(); ++i)
      if (!r->second.test(i))
        call.getResult(i).replaceAllUsesWith(fresh.getResult(k++));
    call.erase();
  }
  for (auto &entry : specResults) {
    auto f = mlir::cast<mlir::func::FuncOp>(entry.first);
    const llvm::BitVector &r = entry.second;
    (void)f.eraseResults(r);
  }
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    llvm::BitVector spec = specArgs(f);
    if (spec.none())
      continue;
    // pia.length_of names an argument by position: the fields of a slice
    // of records share the first field's length. When that field is a
    // spec field, the first field kept carries the length instead.
    auto lengthOf = PiaDialect::getLengthOfAttrName();
    auto i64 = mlir::IntegerType::get(module.getContext(), 64);
    llvm::SmallVector<int> newIndex(f.getNumArguments(), -1);
    for (unsigned i = 0, k = 0; i < f.getNumArguments(); ++i)
      if (!spec.test(i))
        newIndex[i] = k++;
    llvm::DenseMap<unsigned, unsigned> carrier; // old carrier -> new one
    for (unsigned i = 0; i < f.getNumArguments(); ++i) {
      if (spec.test(i))
        continue;
      auto shared = f.getArgAttrOfType<mlir::IntegerAttr>(i, lengthOf);
      if (!shared)
        continue;
      unsigned c = shared.getInt();
      if (!spec.test(c)) {
        f.setArgAttr(i, lengthOf, mlir::IntegerAttr::get(i64, newIndex[c]));
        continue;
      }
      auto [it, fresh] = carrier.try_emplace(c, i);
      if (fresh)
        f.removeArgAttr(i, lengthOf);
      else
        f.setArgAttr(i, lengthOf,
                     mlir::IntegerAttr::get(i64, newIndex[it->second]));
    }
    if (f.isExternal()) {
      llvm::SmallVector<Type> inputs;
      llvm::SmallVector<mlir::DictionaryAttr> attrs;
      for (unsigned i = 0; i < f.getNumArguments(); ++i)
        if (!spec.test(i)) {
          inputs.push_back(f.getFunctionType().getInput(i));
          attrs.push_back(f.getArgAttrDict(i));
        }
      f.setType(mlir::FunctionType::get(module.getContext(), inputs,
                                        f.getFunctionType().getResults()));
      f.setAllArgAttrs(attrs);
      continue;
    }
    (void)f.eraseArguments(spec);
  }
}

} // namespace pia::transforms
