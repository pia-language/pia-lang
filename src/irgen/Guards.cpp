// Guards on a theory's steps (ADR 0144, section 1): where a contract or a
// theory applies a step, and what shows that its guard holds there.
#include "irgen/Gen.h"
#include "mlir/Transforms/RegionUtils.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SetVector.h"

namespace pia::irgen {

// A step's guard: the abstract function `fn` has no body, so its `requires`
// stays in a lemma beside it, `f'guard`, with fn's parameters, whose
// preconditions the verifier makes goals at every call of f. Takes fn's body,
// for the lemma or to delete it.
bool Gen::genGuard(const Node &item, const sema::FuncSig &sig,
                   mlir::func::FuncOp fn) {
  bool guarded = false;
  for (const syntax::NodePtr &c : item.kids[2]->kids) {
    if (c->kind != NodeKind::Requires)
      continue;
    R p = genPredicate(*c->kids[0]);
    if (!p)
      return false;
    create<contract::RequiresOp>(loc(*c), p->value);
    guarded = true;
  }
  if (!guarded) {
    fn.getBody().getBlocks().clear();
    return true;
  }
  create<mlir::func::ReturnOp>(loc(item), mlir::ValueRange{});
  mlir::OpBuilder::InsertionGuard at(b_);
  b_.setInsertionPoint(fn);
  std::string name = cat(sig.name, "'guard");
  auto type = b_.getFunctionType(fn.getFunctionType().getInputs(), {});
  auto guard = create<mlir::func::FuncOp>(fn.getLoc(), name, type);
  guard->setAttrs(fn->getAttrs());
  guard.setSymName(name);
  guard.setFunctionType(type);
  guard.removeResAttrsAttr();
  guard.setPrivate();
  guard->setAttr(PiaDialect::getLemmaAttrName(), b_.getUnitAttr());
  guard.getBody().takeBody(fn.getBody());
  fn->setAttr("pia.guard", mlir::FlatSymbolRefAttr::get(guard));
  return true;
}

namespace {

using mlir::Attribute;
using mlir::Operation;

bool isQuantifier(Operation *op) {
  return mlir::isa<contract::ForallOp, contract::ExistsOp>(op);
}

bool isBuffer(Type t) { return mlir::isa<ArrayType, SliceType>(t); }

class Guards {
public:
  explicit Guards(mlir::ModuleOp module)
      : module_(module), b_(module.getContext()) {
    for (auto f : module.getOps<mlir::func::FuncOp>())
      if (auto g = f->getAttrOfType<mlir::FlatSymbolRefAttr>("pia.guard")) {
        auto guard = module.lookupSymbol<mlir::func::FuncOp>(g.getAttr());
        // Part of the generic's proof that its step is part of, known only
        // once the step was made.
        if (Attribute proof = f->getAttr("pia.generic_proof"))
          guard->setAttr("pia.generic_proof", proof);
        guards_[f.getSymNameAttr()] = guard;
      }
  }

  void run() {
    if (guards_.empty())
      return;
    llvm::SmallVector<mlir::func::FuncOp> fns;
    for (auto f : module_.getOps<mlir::func::FuncOp>()) {
      // An axiom is no goal: `T.guards.a` asks this of it. What is proved
      // elsewhere was asked there.
      if (f.isExternal() || f->hasAttr(PiaDialect::getAxiomAttrName()) ||
          f->hasAttr(PiaDialect::getImportAttrName()) ||
          f->hasAttr("pia.spec_from") || f->hasAttr("pia.extern"))
        continue;
      bool steps = false;
      f.walk([&](mlir::func::CallOp c) { steps |= isStep(c); });
      if (steps)
        fns.push_back(f);
    }
    for (mlir::func::FuncOp f : fns) {
      mlir::func::FuncOp promise =
          f->hasAttr("pia.guards") ? mlir::func::FuncOp() : promiseOf(f);
      if (promise)
        within(promise, /*ensures=*/true);
      within(f, /*ensures=*/!promise);
    }
  }

private:
  mlir::ModuleOp module_;
  OpBuilder b_;
  llvm::DenseMap<mlir::StringAttr, mlir::func::FuncOp> guards_;
  // The quantifiers and the steps under `old` that a goal was made for.
  llvm::DenseSet<Operation *> asked_;

  bool isStep(Operation *op) {
    auto c = mlir::dyn_cast<mlir::func::CallOp>(op);
    return c && guards_.count(c.getCalleeAttr().getAttr());
  }

  // What `v` is computed from, its own op too, in the function's order. Goes
  // through the values that a region reads from outside it.
  static void computes(Value v, llvm::SetVector<Operation *> &out) {
    Operation *op = v.getDefiningOp();
    if (!op || !out.insert(op))
      return;
    for (Value o : op->getOperands())
      computes(o, out);
    llvm::SetVector<Value> above;
    mlir::getUsedValuesDefinedAbove(op->getRegions(), above);
    for (Value a : above)
      computes(a, out);
  }

  // Whether `v` applies a step, inside a quantifier or not.
  bool applies(Value v) {
    llvm::SetVector<Operation *> ops;
    computes(v, ops);
    return llvm::any_of(ops, [&](Operation *op) {
      return op
          ->walk([&](Operation *in) {
            return isStep(in) ? mlir::WalkResult::interrupt()
                              : mlir::WalkResult::advance();
          })
          .wasInterrupted();
    });
  }

  Value both(Location l, Value a, Value b) {
    if (!a || !b)
      return a ? a : b;
    return mlir::arith::AndIOp::create(b_, l, a, b);
  }

  // The guard of the step `call`, of its arguments: a copy of what its lemma
  // requires, here.
  Value guardAt(mlir::func::CallOp call) {
    mlir::Block &entry =
        guards_.lookup(call.getCalleeAttr().getAttr()).getBody().front();
    mlir::IRMapping map;
    map.map(entry.getArguments(), call.getOperands());
    Value all;
    for (Operation &op : entry) {
      if (auto r = mlir::dyn_cast<contract::RequiresOp>(op))
        all = both(call.getLoc(), all, map.lookup(r.getPredicate()));
      else if (!mlir::isa<mlir::func::ReturnOp, contract::ObligationOp>(op))
        b_.clone(op, map);
    }
    return all;
  }

  // What must hold for every step that `v` applies to be applied under its
  // guard, or null when nothing must: the right of an `&&` or an `||` and the
  // arms of an `if` count only where they are read, and a quantifier's body
  // at each value. A step that is `inside` none is a call the verifier walks,
  // which asks for its guard there, so nothing is said of it here.
  Value needs(Value v, bool inside, mlir::Region *scope) {
    Operation *op = v.getDefiningOp();
    if (!op || (scope && !scope->isAncestor(op->getParentRegion())))
      return Value();
    Location l = op->getLoc();
    if (mlir::isa<mlir::arith::AndIOp, mlir::arith::OrIOp>(op)) {
      Value a = needs(op->getOperand(0), inside, scope);
      Value b = needs(op->getOperand(1), inside, scope);
      if (!b)
        return a;
      Value left = op->getOperand(0);
      if (mlir::isa<mlir::arith::AndIOp>(op))
        left = negated(l, left);
      return both(l, a, mlir::arith::OrIOp::create(b_, l, left, b));
    }
    if (isQuantifier(op))
      return needsAll(op);
    if (auto old = mlir::dyn_cast<contract::OldOp>(op)) {
      // Memory is read as it was, by the guard as by the step.
      bool memory = inside || readsMemory(old.getValue());
      Value w = needs(old.getValue(), memory, scope);
      return w ? contract::OldOp::create(b_, l, w).getResult() : Value();
    }
    if (auto ifOp = mlir::dyn_cast<mlir::scf::IfOp>(op))
      return needsIf(ifOp, mlir::cast<mlir::OpResult>(v), inside, scope);
    Value all;
    for (Value o : op->getOperands())
      all = both(l, all, needs(o, inside, scope));
    if (inside && isStep(op)) {
      asked_.insert(op);
      all = both(l, all, guardAt(mlir::cast<mlir::func::CallOp>(op)));
    } else if (inside && op->getNumRegions() > 0 && hasStep(op)) {
      // A form whose arms this does not read: refused rather than missed.
      all = mlir::arith::ConstantOp::create(b_, l, b_.getBoolAttr(false));
    }
    return all;
  }

  Value negated(Location l, Value v) {
    Value yes = mlir::arith::ConstantOp::create(b_, l, b_.getBoolAttr(true));
    return mlir::arith::XOrIOp::create(b_, l, v, yes);
  }

  bool hasStep(Operation *op) {
    return op
        ->walk([&](Operation *in) {
          return isStep(in) ? mlir::WalkResult::interrupt()
                            : mlir::WalkResult::advance();
        })
        .wasInterrupted();
  }

  // Whether a step is applied in what `v` is computed from, with memory read
  // on the way.
  bool readsMemory(Value v) {
    llvm::SetVector<Operation *> ops;
    computes(v, ops);
    return llvm::any_of(ops, [&](Operation *op) { return isStep(op); }) &&
           llvm::any_of(ops, [](Operation *op) {
             return llvm::any_of(op->getOperandTypes(), isBuffer);
           });
  }

  // `forall x. needs p` for a quantifier over p, `forall` or `exists`.
  Value needsAll(Operation *q) {
    if (!hasStep(q))
      return Value();
    asked_.insert(q);
    mlir::OperationState state(q->getLoc(),
                               contract::ForallOp::getOperationName());
    state.addTypes(q->getResultTypes());
    state.addAttributes(q->getAttrs());
    mlir::IRMapping map;
    q->getRegion(0).cloneInto(state.addRegion(), map);
    Operation *all = b_.create(state);
    mlir::Region &body = all->getRegion(0);
    auto yield = mlir::cast<contract::YieldOp>(body.front().getTerminator());
    OpBuilder::InsertionGuard at(b_);
    b_.setInsertionPoint(yield);
    Value w = needs(yield.getPredicate(), /*inside=*/true, &body);
    if (!w) {
      all->erase();
      return Value();
    }
    yield->setOperand(0, w);
    return all->getResult(0);
  }

  Value needsIf(mlir::scf::IfOp ifOp, mlir::OpResult v, bool inside,
                mlir::Region *scope) {
    Value c = needs(ifOp.getCondition(), inside, scope);
    // Code's own `if`, which the verifier walks.
    if (!inside && !ifOp->hasAttr("pia.in_contract"))
      return c;
    if (!hasStep(ifOp) || ifOp.getElseRegion().empty())
      return c;
    auto arms = mlir::scf::IfOp::create(
        b_, ifOp.getLoc(), mlir::TypeRange{b_.getI1Type()}, ifOp.getCondition(),
        /*withElseRegion=*/true);
    arms->setAttr("pia.in_contract", b_.getUnitAttr());
    for (unsigned k : {0u, 1u}) {
      mlir::Region &to = arms->getRegion(k);
      to.getBlocks().clear();
      mlir::IRMapping map;
      ifOp->getRegion(k).cloneInto(&to, map);
      Operation *yield = to.front().getTerminator();
      OpBuilder::InsertionGuard at(b_);
      b_.setInsertionPoint(yield);
      Value w = needs(yield->getOperand(v.getResultNumber()), inside, &to);
      if (!w)
        w = mlir::arith::ConstantOp::create(b_, ifOp.getLoc(),
                                            b_.getBoolAttr(true));
      yield->setOperands(w);
    }
    return both(ifOp.getLoc(), c, arms.getResult(0));
  }

  // The first step that `v` applies in a quantifier or to memory as it was,
  // for a goal to name.
  mlir::func::CallOp firstStep(Value v) {
    llvm::SetVector<Operation *> ops;
    computes(v, ops);
    mlir::func::CallOp first;
    for (Operation *op : ops)
      op->walk([&](mlir::func::CallOp c) {
        if (!first && isStep(c) && (asked_.contains(c) || op != c))
          first = c;
      });
    return first;
  }

  void ask(Operation *before, Value v) {
    b_.setInsertionPoint(before);
    Value w = needs(v, /*inside=*/false, nullptr);
    if (!w)
      return;
    mlir::func::CallOp step = firstStep(v);
    auto o = contract::ObligationOp::create(
        b_, step ? step.getLoc() : before->getLoc(),
        contract::ObligationKind::requires_, w);
    o->setAttr("pia.guards_step", b_.getUnitAttr());
    o->setAttr("pia.claim",
               b_.getStringAttr(cat("the precondition of '",
                                    step ? step.getCallee().str() : "a step",
                                    "' holds")));
  }

  // The goals for the steps in f that no walked call asks for: those in a
  // quantifier, and those of memory as it was.
  void within(mlir::func::FuncOp f, bool ensures) {
    bool hidden = false;
    f.walk([&](mlir::func::CallOp c) {
      if (isStep(c))
        hidden |= c->getParentOfType<contract::ForallOp>() ||
                  c->getParentOfType<contract::ExistsOp>() ||
                  llvm::any_of(c.getOperandTypes(), isBuffer) ||
                  llvm::any_of(c->getUsers(), [](Operation *u) {
                    return mlir::isa<contract::OldOp>(u);
                  });
    });
    if (!hidden)
      return;
    llvm::SmallVector<Operation *> sinks, quantifiers;
    f.walk([&](Operation *op) {
      if (mlir::isa<contract::RequiresOp, contract::InvariantOp,
                    contract::DecreasesOp, contract::AssertOp,
                    contract::AssumeOp>(op) ||
          (ensures && mlir::isa<contract::EnsuresOp>(op)) ||
          (mlir::isa<mlir::func::ReturnOp>(op) &&
           f->hasAttr(PiaDialect::getSpecAttrName())))
        sinks.push_back(op);
      if (isQuantifier(op) && !op->getParentOfType<contract::ForallOp>() &&
          !op->getParentOfType<contract::ExistsOp>())
        quantifiers.push_back(op);
    });
    // What only a postcondition reads is asked of the promise.
    if (!ensures)
      f.walk([&](contract::EnsuresOp e) {
        llvm::SetVector<Operation *> ops;
        computes(e.getPredicate(), ops);
        asked_.insert(ops.begin(), ops.end());
      });
    for (Operation *s : sinks)
      for (Value v : llvm::to_vector(s->getOperands()))
        ask(s, v);
    // One that a call takes, say.
    for (Operation *q : quantifiers)
      if (!asked_.contains(q))
        ask(q->getNextNode(), q->getResult(0));
    // A step read only as it was is asked by the goals above.
    f.walk([&](mlir::func::CallOp c) {
      if (isStep(c) && asked_.contains(c) &&
          llvm::all_of(c->getUsers(), [](Operation *u) {
            return mlir::isa<contract::OldOp>(u);
          }))
        c->setAttr("pia.guard_asked", b_.getUnitAttr());
    });
  }

  // A postcondition's steps are taken under their guards by what the contract
  // says, its preconditions and the clauses to the left, so that a caller
  // sees why: not by what f's body does. So `f'promise` asks it, which has f's
  // contract and, for a body, a call that may give and write anything. f's own
  // goal there says less, so only a core file has it. Null when no
  // postcondition applies a step.
  mlir::func::FuncOp promiseOf(mlir::func::FuncOp f) {
    mlir::Block &entry = f.getBody().front();
    bool steps = false;
    for (auto e : entry.getOps<contract::EnsuresOp>())
      steps |= applies(e.getPredicate());
    if (!steps)
      return {};

    std::string name = f.getSymName().str();
    b_.setInsertionPoint(f);
    auto promise = mlir::cast<mlir::func::FuncOp>(b_.clone(*f));
    promise.setSymName(cat(name, "'promise"));
    promise.setPrivate();
    promise->removeAttr("pia.obligation");
    promise->setAttr(PiaDialect::getLemmaAttrName(), b_.getUnitAttr());
    promise->setAttr("pia.promise_of", b_.getStringAttr(name));

    mlir::Block &body = promise.getBody().front();
    auto ret = mlir::cast<mlir::func::ReturnOp>(body.getTerminator());
    // f's own steps are asked of the promise.
    for (auto e : entry.getOps<contract::EnsuresOp>()) {
      llvm::SetVector<Operation *> ops;
      computes(e.getPredicate(), ops);
      llvm::DenseSet<Operation *> code;
      for (Value r : entry.getTerminator()->getOperands()) {
        llvm::SetVector<Operation *> of;
        computes(r, of);
        code.insert(of.begin(), of.end());
      }
      for (Operation *op : ops)
        if (!code.contains(op))
          op->walk([&](Operation *in) {
            if (isStep(in))
              in->setAttr("pia.guard_twin", b_.getUnitAttr());
          });
    }

    auto any = mlir::cast<mlir::func::FuncOp>(b_.cloneWithoutRegions(*f));
    any.setSymName(cat(name, "'any"));
    any.setPrivate();
    llvm::SmallVector<mlir::StringAttr> marks;
    for (mlir::NamedAttribute a : any->getDiscardableAttrs())
      if (a.getName() != "pia.generic_proof")
        marks.push_back(a.getName());
    for (mlir::StringAttr m : marks)
      any->removeAttr(m);
    any->setAttr("pia.promise_any", b_.getUnitAttr());

    // The call is where the body was, after the preconditions.
    Operation *last = nullptr;
    for (auto r : body.getOps<contract::RequiresOp>())
      last = r;
    if (last)
      b_.setInsertionPointAfter(last);
    else
      b_.setInsertionPointToStart(&body);
    auto call =
        mlir::func::CallOp::create(b_, f.getLoc(), any, body.getArguments());
    for (auto [r, v] : llvm::zip(ret.getOperands(), call.getResults()))
      if (r.getDefiningOp() != call.getOperation() &&
          !mlir::isa<mlir::BlockArgument>(r))
        Value(r).replaceUsesWithIf(v, [&](mlir::OpOperand &u) {
          return u.getOwner() != call.getOperation();
        });

    llvm::SetVector<Operation *> kept;
    kept.insert(call);
    kept.insert(ret);
    for (Operation &op : body)
      if (mlir::isa<contract::RequiresOp, contract::EnsuresOp,
                    contract::RevealOp>(op)) {
        kept.insert(&op);
        for (Value v : op.getOperands())
          computes(v, kept);
      }
    for (Value v : ret.getOperands())
      computes(v, kept);
    for (Operation &op : llvm::make_early_inc_range(llvm::reverse(body)))
      if (!kept.contains(&op)) {
        op.dropAllUses();
        op.erase();
      }
    return promise;
  }
};

} // namespace

void askGuards(mlir::ModuleOp module) { Guards(module).run(); }

} // namespace pia::irgen
