// Encoder's methods for spec functions and frames.
#include "verify/Encoder.h"

namespace pia::verify {

unsigned Encoder::fuelOf(mlir::func::FuncOp f) {
  if (auto a =
          f->getAttrOfType<mlir::IntegerAttr>(PiaDialect::getFuelAttrName()))
    return static_cast<unsigned>(a.getInt());
  return 1;
}

// Marks where spec functions are declared, ahead of everything that may
// apply one. Nothing uses the mark, so dropUnusedSpecFuns erases it.
void Encoder::declareSpecFunctions() {
  Value mark = create<mlir::smt::DeclareFunOp>(
      boolType(), b_.getStringAttr("spec.functions"));
  specMark_ = mark.getDefiningOp();
  specMark_->setAttr(kSpecFunAttr, b_.getUnitAttr());
}

// The uninterpreted functions that stand for `f`'s results, or null when
// this query has none for it. Each is declared at its first use: declaring
// every spec function of the module in every query made encoding a module
// quadratic in its functions (#978, #334). They stand in the module's
// order whatever order they are asked for in, since Z3's search depends on
// the order of a query's declarations.
llvm::SmallVector<Value> *Encoder::specFunsOf(mlir::func::FuncOp f) {
  Operation *key = f.getOperation();
  if (auto it = specFuns_.find(key); it != specFuns_.end())
    return &it->second;
  if (!f || !specMark_ || !specAsked_.insert(key).second || !specVisible(f))
    return nullptr;
  size_t order = scan_.functions.order(f);
  auto next = specEnds_.lower_bound(order);
  OpBuilder::InsertionGuard guard(b_);
  Operation *before =
      next == specEnds_.begin() ? specMark_ : std::prev(next)->second;
  b_.setInsertionPointAfter(before);
  // Shared by every call, so not a symbol of the call that met it first
  // (specCall).
  unsigned declared = declared_;
  declareSpecFunction(f);
  declared_ = declared;
  // The builder stands after the last operation it made, if any.
  if (Operation *last = &*std::prev(b_.getInsertionPoint()); last != before)
    specEnds_[order] = last;
  auto it = specFuns_.find(key);
  return it == specFuns_.end() ? nullptr : &it->second;
}

// Whether a query of this function may see `f` as a spec function.
bool Encoder::specVisible(mlir::func::FuncOp f) {
  if (!hasSpecDecl(f))
    return false;
  // A generic's proof's functions are over its sorts (ADR 0043).
  if (f->hasAttr("pia.generic_proof") &&
      !(fn_ && fn_->hasAttr("pia.generic_proof")))
    return false;
  // A model is sealed: outside it, a query never sees its functions. An
  // `@target(m)` function sees m's functions too (ADR 0049).
  auto m = f->getAttrOfType<mlir::StringAttr>("pia.model");
  if (!m)
    return true;
  auto here = fn_->getAttrOfType<mlir::StringAttr>("pia.model");
  if (!here)
    here = fn_->getAttrOfType<mlir::StringAttr>("pia.target");
  return here && here == m;
}

void Encoder::declareSpecFunction(mlir::func::FuncOp f) {
  llvm::SmallVector<Type> domain;
  bool ok = true;
  for (auto [i, t] : llvm::enumerate(f.getFunctionType().getInputs())) {
    Type sort = sortOf(t);
    if (!sort)
      ok = false;
    domain.push_back(sort);
    if (mlir::isa<ArrayType, SliceType>(t))
      domain.push_back(bvType());
    if (holdsSlices(t) ||
        (mlir::isa<ArrayType, SliceType>(t) && testsMoved(f, i)))
      domain.push_back(mlir::smt::ArrayType::get(ctx_, bvType(), bvType()));
  }
  llvm::SmallVector<Value> funs;
  for (Type r : f.getFunctionType().getResults()) {
    Type sort = sortOf(r);
    if (!sort)
      ok = false;
    if (!ok)
      break;
    Type ft =
        domain.empty() ? sort : mlir::smt::SMTFuncType::get(ctx_, domain, sort);
    funs.push_back(declareSpec(f, funs.size(), ft));
    funs.back().getDefiningOp()->setAttr(kSpecFunAttr, b_.getUnitAttr());
  }
  if (ok && !funs.empty())
    specFuns_[f.getOperation()] = std::move(funs);
  // An array of slices is their contents and, by another function, their
  // lengths (#2616).
  if (ok && !isAbstract(f))
    for (auto [k, t] : llvm::enumerate(f.getFunctionType().getResults())) {
      if (!mlir::isa<ArrayType>(t) || !holdsSlices(t))
        continue;
      Type lens = mlir::smt::ArrayType::get(ctx_, bvType(), bvType());
      Type ft = domain.empty()
                    ? lens
                    : mlir::smt::SMTFuncType::get(ctx_, domain, lens);
      Value fun = declareSpec(f, k, ft, "!lens");
      fun.getDefiningOp()->setAttr(kSpecFunAttr, b_.getUnitAttr());
      specInner_[{f.getOperation(), static_cast<unsigned>(k)}] = fun;
    }
  // An abstract function's slice result is its contents and its
  // length, each a function of the arguments, so two calls with the
  // same arguments return the same slice (#1368). So is each slice of a
  // record it returns.
  if (!ok || !isAbstract(f))
    return;
  for (auto [k, t] : llvm::enumerate(f.getFunctionType().getResults())) {
    if (!mlir::isa<SliceType>(t) || holdsSlices(t))
      continue;
    Type ft = domain.empty()
                  ? bvType()
                  : mlir::smt::SMTFuncType::get(ctx_, domain, bvType());
    std::string suffix = f.getNumResults() == 1 ? "!len" : cat("!len", k);
    Value lenFun = declareSpec(f, 0, ft, suffix);
    lenFun.getDefiningOp()->setAttr(kSpecFunAttr, b_.getUnitAttr());
    abstractLens_[{f.getOperation(), static_cast<unsigned>(k)}] = lenFun;
  }
}

// A definition: asserted, or a hypothesis of the enclosing quantifier.
void Encoder::define(Value fact) {
  if (collectDefs_) {
    collectDefs_->push_back(fact);
    return;
  }
  if (quantifierDepth_ > 0)
    pendingDefs_.push_back(fact);
  else
    assertTerm(fact);
}

// Each integer argument of a call is in its parameter's type. A spec
// body's terms are exact, so in a branch the body does not take an
// argument can be outside it, as `cnt xs (k - 1)` is at k = 0; facts
// about the function there, which its proof never covered, must not be
// claimed (a precondition `k <= len xs` alone holds of k = -1).
// So is each slice's length a length, which `a.[0 .. k - 1]`'s is not
// there.
// Code's are in their types where its path runs.
// With `exact`, for a definition that ends whatever its arguments are, one of a
// recursive type may be any term.
Value Encoder::argsInRange(mlir::Block &entry, Demand &args, bool exact) {
  Value ok = args.onPath.empty() ? boolConst(true) : args.path;
  for (mlir::BlockArgument a : entry.getArguments()) {
    // What a value under a quantifier holds past a buffer's length, or a
    // contract makes, is any term of the datatype.
    if (auto rt = mlir::dyn_cast<RecType>(a.getType());
        rt && !exact && recQuantified(rt) && !args.onPath.contains(a))
      if (Value v = args.values.lookup(a))
        ok = andOf(ok, recOk(v, rt));
    if (Value in = args.within.lookup(a))
      ok = andOf(ok, in);
    if (!args.computed.contains(a) || args.loose.contains(a) ||
        args.onPath.contains(a))
      continue;
    if (auto it = mlir::dyn_cast<IntType>(a.getType())) {
      if (Value v = args.values.lookup(a))
        ok = andOf(ok, inRange(v, it));
    } else if (mlir::isa<SliceType>(a.getType())) {
      if (Value len = args.lengths.lookup(a))
        ok = andOf(ok, inRange(len, indexRange()));
    }
  }
  return ok;
}

// A call of a spec function that says what it reads (ADR 0060, section
// 3), on contents that came from older ones by a change outside its
// footprint, equals the call on the older contents: the frame lemma
// `f'frame`, proved where f is, as a fact here. The older call gets its
// own facts, and is linked to the contents before it in turn.
void Encoder::frameLink(mlir::func::FuncOp callee, unsigned k, Demand &args,
                        Value app) {
  using P = mlir::smt::BVCmpPredicate;
  mlir::Block &entry = callee.getBody().front();
  for (auto r : entry.getOps<contract::ReadsOp>()) {
    Value formal = r.getBuffer();
    Value arr = args.arrays.lookup(formal);
    auto d = derived_.find(arr);
    if (!arr || d == derived_.end())
      continue;
    Derived from = d->second;
    Demand bounds;
    bounds.call = true;
    bounds.computed = args.computed;
    bounds.onPath = args.onPath;
    bounds.path = args.path;
    bounds.values = args.values;
    bounds.arrays = args.arrays;
    bounds.lengths = args.lengths;
    bounds.inner = args.inner;
    Value lo = demand(r.getLo(), bounds), hi = demand(r.getHi(), bounds);
    if (!lo || !hi)
      continue;
    // The footprint: a range, or the cells an owner array gives to `lo`.
    Value fowner;
    if (r.getOwner()) {
      fowner = args.arrays.lookup(r.getOwner());
      if (!fowner)
        continue;
    }
    Value len = args.lengths.lookup(formal);
    auto inFoot = [&](Value c) -> Value {
      if (!fowner)
        return andOf(cmp(P::sge, c, lo), cmp(P::slt, c, hi));
      auto ft = mlir::cast<mlir::smt::ArrayType>(fowner.getType());
      Value inLen = len ? andOf(cmp(P::sge, c, bv(0)), cmp(P::slt, c, len))
                        : boolConst(true);
      return andOf(inLen, eq(create<mlir::smt::ArraySelectOp>(ft.getRangeType(),
                                                              fowner, c),
                             lo));
    };
    Value outside;
    if (from.byCall) {
      auto at = mlir::cast<mlir::smt::ArrayType>(arr.getType());
      outside = forallIndex([&](Value c) {
        return implies(
            inFoot(c),
            eq(create<mlir::smt::ArraySelectOp>(at.getRangeType(), arr, c),
               create<mlir::smt::ArraySelectOp>(at.getRangeType(), from.old,
                                                c)));
      });
    } else if (from.at) {
      outside = notOf(inFoot(from.at));
    } else {
      outside = forallIndex([&](Value c) {
        Value in = inFoot(c);
        Value own;
        if (from.owner) {
          auto ot = mlir::cast<mlir::smt::ArrayType>(from.owner.getType());
          own = eq(create<mlir::smt::ArraySelectOp>(ot.getRangeType(),
                                                    from.owner, c),
                   from.iv);
        } else {
          own = eq(c, from.iv);
        }
        return implies(in, own);
      });
    }
    Demand older = args;
    older.arrays[formal] = from.old;
    Value prev = specCall(callee, k, older);
    if (prev)
      define(implies(outside, eq(app, prev)));
  }
}

// A cost counter's add, read as the `Pia.Math.Cost.sadd` that bounds are
// written with. A counter adds `1 + bound` for each call, in call order,
// and a bound sums the same terms in the same order, so the two are the
// same term by congruence; read as two different saturating sums, Z3
// bit-blasts both (#1441: NodeHash insert's goal 30.6M -> 1.8M). None
// where the module does not import sadd.
Value Encoder::costSum(Value a, Value b) {
  if (!saddLooked_) {
    saddLooked_ = true;
    if (auto f = module_.lookupSymbol<mlir::func::FuncOp>("Pia.Math.Cost.sadd"))
      if (!f.getBody().empty() && f.getNumArguments() == 2 &&
          f.getNumResults() == 1)
        sadd_ = f;
  }
  if (!sadd_ || !specFunsOf(sadd_))
    return Value();
  mlir::Block &entry = sadd_.getBody().front();
  Demand d;
  d.values[entry.getArgument(0)] = a;
  d.values[entry.getArgument(1)] = b;
  // Its definitions are hypotheses of the cost goals alone: asserted for
  // the whole function, they slowed every other goal (Nodes +13%).
  std::vector<Value> *saved = collectDefs_;
  collectDefs_ = &costDefs_;
  Value sum = specCall(sadd_, 0, d);
  collectDefs_ = saved;
  return sum;
}

// A call's term, with the facts it brings asserted. A query meets the
// same call hundreds of times, at terms made anew each time, and its
// facts are then the same: they are asserted again as they are, since
// Z3's search changes without them, but not built again (#1320). They
// are facts this query already holds, so a call taken for another could
// only leave facts out, never bring a wrong one.
Value Encoder::specCall(mlir::func::FuncOp callee, unsigned k, Demand &args) {
  llvm::SmallVector<Value> flat;
  if (!sameEachTime(callee, args) || !flatSpecArgs(callee, args, flat))
    return specCallAnew(callee, k, args);
  if (knownRevealed_ != revealed_) {
    knownCalls_.clear();
    knownRevealed_ = revealed_;
  }
  callKey_.clear();
  callKey_.add(callee.getOperation());
  callKey_.add(uintptr_t(k));
  for (const auto *stack : {&specStack_, &ensuresStack_}) {
    callKey_.add(uintptr_t(stack->size()));
    for (Operation *f : *stack)
      callKey_.add(f);
  }
  callKey_.add(uintptr_t(args.before));
  for (mlir::BlockArgument a : callee.getBody().front().getArguments())
    callKey_.add(uintptr_t(args.computed.contains(a)) |
                 uintptr_t(args.loose.contains(a)) << 1 |
                 uintptr_t(args.loaded.contains(a)) << 2 |
                 uintptr_t(args.onPath.contains(a)) << 3);
  if (!args.onPath.empty() && !callKey_.add(args.path))
    return specCallAnew(callee, k, args);
  for (Value v : flat)
    if (!callKey_.add(v))
      return specCallAnew(callee, k, args);
  auto key = callKey_.words(); // the calls inside this one use callKey_
  if (auto it = knownCalls_.find(key); it != knownCalls_.end()) {
    KnownCall &known = it->second;
    Value app = applySpecFun(callee, k, flat);
    for (size_t i = known.facts.first; i < known.facts.second; ++i) {
      Value fact = facts_[i];
      assertTerm(fact);
    }
    for (size_t i = known.hidden.first; i < known.hidden.second; ++i) {
      Hidden again = hiddenCalls_[i];
      hiddenCalls_.push_back(std::move(again));
    }
    return app;
  }
  size_t facts = facts_.size(), hidden = hiddenCalls_.size();
  int names = nextName_;
  unsigned declared = declared_, unknowns = unknowns_;
  Value app = specCallAnew(callee, k, args);
  // Only a call that is its application, and that made no constant or
  // function of its own, brings the same facts next time.
  auto apply = app ? app.getDefiningOp<mlir::smt::ApplyFuncOp>() : nullptr;
  if (apply && apply.getFunc() == (*specFunsOf(callee))[k] &&
      names == nextName_ && declared == declared_ && unknowns == unknowns_)
    knownCalls_.try_emplace(
        std::move(key),
        KnownCall{{facts, facts_.size()}, {hidden, hiddenCalls_.size()}});
  return app;
}

// Whether what a call states depends only on its arguments' terms and
// what the walk has revealed: it is outside any quantifier, whose
// definitions are hypotheses of its own, and passes no buffer that is
// read another way or was made from an earlier one (frameLink). Nor is
// it in a loop invariant to prove on entry, which assumes the range of
// each element that encoding the call reads (loadRanges_).
bool Encoder::sameEachTime(mlir::func::FuncOp callee, const Demand &args) {
  if (quantifierDepth_ != 0 || clampLoads_ || collectDefs_ || forceUnfold_ ||
      !args.alias.empty() || !args.views.empty() || !args.faced.empty() ||
      !specFunsOf(callee))
    return false;
  return derived_.empty() || llvm::none_of(args.arrays, [&](const auto &a) {
           return derived_.count(a.second) != 0;
         });
}

// For runContract: that each of `results`, new constants, is what the
// function gives for the arguments, as stepCall says of a call in code of
// one that a specification may call too.
void Encoder::stateValue(llvm::ArrayRef<Value> results, const Demand &pre) {
  const bool specified =
      isSpecFunction(fn_) || definesValue(fn_) || contractOnly(fn_);
  if (!specified && (!isPureFunction(fn_) || !ensurePureSpecFun(fn_)))
    return;
  llvm::SmallVector<Value> flat;
  if (!specified && !flatSpecArgs(fn_, pre, flat))
    return;
  auto state = [&](Value p) {
    assertTerm(p)->setAttr("pia.axiom", b_.getStringAttr("always"));
  };
  // What the code gives for result k, or null where that depends on what a
  // call may give, which has a new constant here and says nothing to a caller.
  auto given = [&](unsigned k) {
    Demand args = pre;
    const auto unknowns = unknowns_;
    const auto names = nextName_;
    Value app = specCall(fn_, k, args);
    return unknowns_ == unknowns && nextName_ == names ? app : Value();
  };
  for (auto [k, r] : llvm::enumerate(results)) {
    Value app = specified ? given(k) : applySpecFun(fn_, k, flat);
    if (app && r && app.getType() == r.getType())
      state(eq(r, app));
  }
  // A call in a contract of one that returns a record says what its code gives
  // for each field too, where one in code only names it (stepCall).
  if (specified || !definesFields(fn_))
    return;
  for (auto [k, r] : llvm::enumerate(results)) {
    if (Value app = given(k); app && r && app.getType() == r.getType())
      state(eq(r, app));
    if (auto it = mlir::dyn_cast<IntType>(fn_.getResultTypes()[k]))
      if (Value named = applySpecFun(fn_, k, flat))
        state(inRange(named, it));
  }
}

static bool isTrue(Value p) {
  auto c = p.getDefiningOp<mlir::smt::BoolConstantOp>();
  return c && c.getValue();
}

// How each argument of a call was made, which is what the guards in its
// definition depend on beside the arguments themselves: 'c' for one the
// calling specification computed, 'l' for one of those that the call's own
// facts hold of whether it is in its type or not, 'p' for one computed where
// its path runs, and '-' for one in its type.
std::string Encoder::coreArgs(mlir::Block &entry, const Demand &args) {
  std::string out;
  out.reserve(entry.getNumArguments());
  for (mlir::BlockArgument a : entry.getArguments())
    out += args.onPath.contains(a)     ? 'p'
           : args.loose.contains(a)    ? 'l'
           : args.computed.contains(a) ? 'c'
                                       : '-';
  return out;
}

// For runMeaning: `fact`, if any, where `pre` holds.
void Encoder::stateMeaning(Value pre, Value fact) {
  auto mark = [&](Value p, llvm::StringRef what) {
    if (isTrue(p))
      return;
    assertTerm(p)->setAttr("pia.axiom", b_.getStringAttr(what));
  };
  llvm::SmallVector<Value> work;
  if (pre)
    work.push_back(pre);
  while (!work.empty()) {
    Value p = work.pop_back_val();
    if (auto both = p.getDefiningOp<mlir::smt::AndOp>())
      work.append(both.getInputs().begin(), both.getInputs().end());
    else
      mark(p, "requires");
  }
  if (fact)
    mark(fact, pre ? "ensures" : "always");
}

Value Encoder::specCallAnew(mlir::func::FuncOp callee, unsigned k,
                            Demand &args) {
  // The call that runMeaning states, not one its body makes.
  const bool meaning =
      std::exchange(meaningOf_, nullptr) == callee.getOperation();
  llvm::SmallVector<Value> *funs = specFunsOf(callee);
  if (!funs)
    return Value();
  size_t numFuns = funs->size();
  noteTheoryUse(callee);
  mlir::Block &entry = callee.getBody().front();
  if (trackSteps_ && !meaning)
    calledAs_[callee].insert(coreArgs(entry, args));
  llvm::SmallVector<Value> flat;
  if (!flatSpecArgs(callee, args, flat))
    return Value();
  Type rt = callee.getFunctionType().getResult(k);
  Value app = applySpecFun(callee, k, flat);
  if (!app)
    return Value();
  frameLink(callee, k, args, app);
  // A pure function's call is its body, where its precondition holds:
  // it has no recursion, so the body is a term, and a fact inside a
  // quantifier about it needs no definition, which an assumed `forall`
  // could not use (ADR 0044: a lambda's body at its caller).
  bool fields = definesFields(callee);
  bool unfolds = !isSpecFunction(callee) && (definesValue(callee) || fields) &&
                 !mlir::isa<mlir::FloatType>(rt);
  Value byBody;
  if (unfolds) {
    unsigned before = unknowns_;
    Demand body;
    body.call = true;
    body.values = args.values;
    body.computed = args.computed;
    body.onPath = args.onPath;
    body.path = args.path;
    Value def;
    callee.walk([&](mlir::func::ReturnOp ret) {
      if (k < ret.getNumOperands())
        def = demand(ret.getOperand(k), body);
    });
    if (def && def.getType() != app.getType())
      def = Value(); // a slice's placeholder, as below
    Value pre = boolConst(true);
    bool guarded = false;
    for (auto r : entry.getOps<contract::RequiresOp>()) {
      Value p = demand(r.getPredicate(), body);
      if (!p)
        def = Value();
      else
        pre = andOf(pre, p);
      guarded = true;
    }
    if (def && unknowns_ == before) {
      if (!guarded && !fields)
        return def;
      if (auto it2 = mlir::dyn_cast<IntType>(rt)) {
        if (meaning)
          stateMeaning(Value(), inRange(app, it2));
        else
          define(inRange(app, it2));
      }
      byBody = guarded ? ite(pre, def, app) : def;
      if (!fields)
        return byBody;
      // Code's calls, and what the postconditions say, which may be what no
      // solver works out from the body, are of the function's applications:
      // each is its field's value.
      Value where = andOf(argsInRange(entry, args), pre);
      if (meaning)
        stateMeaning(where, eq(app, def));
      else
        define(implies(where, eq(app, def)));
      if (entry.getOps<contract::EnsuresOp>().empty())
        return byBody;
    }
  }
  // The body was proved to return a value of the result type, and to
  // meet the postconditions where the precondition holds.
  if (auto it2 = mlir::dyn_cast<IntType>(rt)) {
    Value held = inRange(app, it2);
    for (mlir::BlockArgument a : entry.getArguments())
      if (Value in = args.within.lookup(a))
        held = implies(in, held); // as the definition is (sliceWithin)
    if (meaning)
      stateMeaning(Value(), held);
    else
      define(held);
  }
  if (!llvm::is_contained(ensuresStack_, callee.getOperation())) {
    ensuresStack_.push_back(callee.getOperation());
    unsigned before = unknowns_;
    Demand post;
    post.call = true;
    post.values = args.values;
    post.computed = args.computed;
    post.onPath = args.onPath;
    post.path = args.path;
    post.arrays = args.arrays;
    post.lengths = args.lengths;
    post.inner = args.inner;
    post.oldArrays = args.arrays;
    post.oldInner = args.inner;
    Value pre = argsInRange(entry, args), facts = boolConst(true);
    callee.walk([&](mlir::func::ReturnOp ret) {
      for (unsigned j = 0; j < ret.getNumOperands(); ++j) {
        Value appJ = j == k ? app : applySpecFun(callee, j, flat);
        if (!appJ)
          continue;
        if (j != k)
          if (auto itJ = mlir::dyn_cast<IntType>(
                  callee.getFunctionType().getResult(j)))
            define(inRange(appJ, itJ));
        if (auto prev = post.values.find(ret.getOperand(j));
            prev != post.values.end()) {
          if (prev->second)
            facts = andOf(facts, eq(appJ, prev->second));
          continue;
        }
        post.values[ret.getOperand(j)] = appJ;
      }
    });
    bool ok = callee.getNumResults() >= 1 && numFuns == callee.getNumResults();
    for (auto r : entry.getOps<contract::RequiresOp>()) {
      Value p = demand(r.getPredicate(), post);
      if (!p)
        ok = false;
      else
        pre = andOf(pre, p);
    }
    callee.walk([&](contract::EnsuresOp e) {
      Value p = demand(e.getPredicate(), post);
      if (!p)
        ok = false;
      else
        facts = andOf(facts, p);
    });
    ensuresStack_.pop_back();
    // It says nothing, at the cost of `rec.tree.ok` for each argument.
    if (!meaning && entry.getOps<contract::EnsuresOp>().empty() &&
        llvm::any_of(entry.getArguments(), [&](mlir::BlockArgument a) {
          auto r = mlir::dyn_cast<RecType>(a.getType());
          return r && recQuantified(r);
        }))
      ok = false;
    if (ok && unknowns_ == before && meaning) {
      stateMeaning(pre, facts);
    } else if (ok && unknowns_ == before) {
      define(implies(pre, facts));
      // The query rests on the callee's contract (ADR 0098). The fact is
      // a definition, which may be asserted under a quantifier, so it is
      // never tracked: a narrowed proof keeps it as a premise (#758).
      std::string name = callee.getSymName().str();
      if (!llvm::is_contained(sentContracts_, name))
        sentContracts_.push_back(name);
      if (!llvm::is_contained(untrackedContracts_, name))
        untrackedContracts_.push_back(name);
    }
  }
  // Only spec functions unfold their body past here; an imported or
  // ordinary pure function is known only by its contract (#375).
  if (!isSpecFunction(callee))
    return byBody ? byBody : app;
  // An @opaque function's definition is a fact only where a `reveal`
  // asks for it (ADR 0063). A call met before the reveal gets it then.
  if (((callee->hasAttr("pia.opaque") && !meaning &&
        !llvm::any_of(revealed_,
                      [&](llvm::StringRef r) {
                        return reveals(r, callee.getSymName());
                      })) ||
       namesCost(callee))) {
    opaqueHidden_.insert(callee.getSymName().str());
    if (quantifierDepth_ == 0)
      hiddenCalls_.push_back({callee, k, args, app});
    return app;
  }
  if (static_cast<unsigned>(llvm::count(specStack_, callee.getOperation())) >=
      std::max(fuelOf(callee), minFuel_)) {
    // Unfolded as far as the fuel allows: past here the function is
    // uninterpreted, so a model of the query need not be one of the
    // program (#188).
    truncated_ = true;
    return app;
  }

  if (auto apply = app.getDefiningOp<mlir::smt::ApplyFuncOp>())
    unfoldedFuns_.insert(apply.getFunc());
  // Inside a quantifier, the definition at the call's arguments is a
  // hypothesis over the quantifier's own variables, and a model that
  // refutes a false goal must satisfy it at every value of them, which
  // Z3 searched for minutes (#618). A non-recursive spec over scalars
  // is also defined once over its own parameters, triggered by its
  // application, which gives the model the function's table directly.
  bool forced = forceUnfold_ == callee.getOperation();
  forceUnfold_ = nullptr;
  if (forced)
    defsFrom_ = pendingDefs_.size();
  else if (quantifierDepth_ > 0 && llvm::any_of(flat, readsBound) &&
           definableOverParams(callee)) {
    if (paramDefs_)
      defineOverParams(callee, k);
    definedApps_.insert(app);
  }
  specStack_.push_back(callee.getOperation());
  unsigned before = unknowns_;
  Demand body;
  body.call = true;
  body.values = args.values;
  body.computed = args.computed;
  body.onPath = args.onPath;
  body.path = args.path;
  body.arrays = args.arrays;
  body.lengths = args.lengths;
  body.inner = args.inner;
  Value def, lens;
  // A spec that reads `cost of` outside a cost clause means the larger of
  // its costs on the two counters (IRGen genSpecBody), which is known
  // here only as at least each: a bound over it needs no case split, and
  // what holds for every such bound holds for the larger (ADR 0128).
  Value atLeast;
  callee.walk([&](mlir::func::ReturnOp ret) {
    if (k >= ret.getNumOperands())
      return;
    if (auto larger = ret.getOperand(k).getDefiningOp<mlir::scf::IfOp>();
        larger && larger->hasAttr("pia.cost_max") &&
        larger.getNumResults() == 1) {
      // A cost is no negative number, but what a spec makes of one may be
      // (#2373).
      auto ranged = mlir::dyn_cast<IntType>(ret.getOperand(k).getType());
      bool negative = !ranged || ranged.isSigned();
      auto atMost = [&](Value part, Value whole) {
        if (!negative || mlir::isa<mlir::smt::IntType>(part.getType()))
          return boundAtMost(part, whole);
        return cmp(mlir::smt::BVCmpPredicate::sle, part, whole);
      };
      Value fact;
      llvm::SmallVector<Value, 2> parts;
      for (mlir::Region *arm :
           {&larger.getThenRegion(), &larger.getElseRegion()}) {
        auto y = mlir::cast<mlir::scf::YieldOp>(arm->front().getTerminator());
        Value part = demand(y.getOperand(0), body);
        if (!part) {
          fact = Value();
          break;
        }
        parts.push_back(part);
        Value le = atMost(part, app);
        fact = fact ? andOf(fact, le) : le;
      }
      // And at most their sum, when it does not wrap, so a concrete
      // instance, whose costs are known, still has a known bound.
      // A sum with a negative number may be below both, so there the bound
      // is at most one of them.
      if (fact && parts.size() == 2 && negative) {
        fact = andOf(fact, create<mlir::smt::OrOp>(boolType(),
                                                   llvm::SmallVector<Value>{
                                                       atMost(app, parts[0]),
                                                       atMost(app, parts[1])}));
      } else if (fact && parts.size() == 2) {
        Value sum;
        if (mlir::isa<mlir::smt::IntType>(parts[0].getType()))
          sum = create<mlir::smt::IntAddOp>(
              intType(), mlir::ValueRange{parts[0], parts[1]});
        else
          sum = create<mlir::smt::BVAddOp>(parts[0].getType(), parts[0],
                                           parts[1]);
        fact = andOf(
            fact, implies(boundAtMost(parts[0], sum), boundAtMost(app, sum)));
      }
      atLeast = fact;
      return;
    }
    def = demand(ret.getOperand(k), body);
    // An array result is the array its body built, not the placeholder.
    if (def && mlir::isa<ArrayType>(rt))
      def = body.arrays.lookup(ret.getOperand(k));
    if (def && innerOfCall_.contains(app))
      lens = body.inner.lookup(ret.getOperand(k));
  });
  // Nor is a slice what it stands for among the terms (semantics), and a call
  // tells nobody what a slice result holds, so it has no definition (#2314).
  if (def && def.getType() != app.getType())
    def = Value();
  bool ends = !measureOf(callee) && !callee->hasAttr("pia.recursive_group");
  callee.walk([&](mlir::func::CallOp c) {
    if (c.getCallee() == callee.getSymName())
      ends = false;
  });
  Value pre = argsInRange(entry, args, /*exact=*/ends);
  for (auto r : entry.getOps<contract::RequiresOp>()) {
    // An invariant of an element read from a buffer holds: it does not
    // guard the definition (#1504).
    if (r->hasAttr("pia.invariant") && readsOnly(r, entry, args.loaded))
      continue;
    Value p = demand(r.getPredicate(), body);
    if (!p)
      def = Value();
    else
      pre = andOf(pre, p);
  }
  specStack_.pop_back();
  // A definition with a value the encoding could not model would claim
  // too much inside a quantifier; leave the call uninterpreted.
  if (meaning && !args.loose.empty() && !atLeast && def && unknowns_ == before)
    stateMeaning(Value(),
                 isTrue(pre) ? eq(app, def) : implies(pre, eq(app, def)));
  else if (meaning && (atLeast || def) && unknowns_ == before)
    stateMeaning(pre, atLeast ? atLeast : eq(app, def));
  else if (atLeast && unknowns_ == before)
    define(implies(pre, atLeast));
  else if (def && unknowns_ == before) {
    Value same = eq(app, def);
    if (lens)
      same = andOf(same, eq(innerOfCall_.lookup(app), lens));
    define(implies(pre, same));
    showByBody(app, pre, def);
  }
  return app;
}

// A goal that applies a spec function whose body has a `forall` that reads a
// buffer may show that body instead, with the elements it reads in their
// types' ranges, as one written out in the goal has them: the application's
// goal version (goalTerm), so an element of a `[u32]` is not negative (#1752,
// #2223). Only the goal says so: as part of the definition, every query that
// applies the function had the body twice, and one took 11 GB. And a goal is
// asked without it first, and with it only when that fails (encodeJobs):
// asked at once, Pia.Mem.Nodes's proof cost a fifth more, and
// docs/streams.pia.md's a sixth.
void Encoder::showByBody(Value app, Value pre, Value def) {
  if (def.getType() != boolType())
    return;
  if (!showBodies_) {
    if (goalHas(def, [&](Value v) {
          return goalVersion_.contains(v) || unshown_.contains(v);
        }))
      unshown_.insert(app);
    return;
  }
  Value shown = goalTerm(def);
  if (shown == def)
    return;
  setGoalVersion(app, orShown(app, andOf(pre, shown)));
}

Value Encoder::orShown(Value app, Value shown) {
  return create<mlir::smt::OrOp>(boolType(),
                                 llvm::SmallVector<Value>{app, shown});
}

void Encoder::setGoalVersion(Value plain, Value goal) {
  goalVersion_[plain] = goal;
  plainVersion_[goal] = plain;
}

// Whether a term reads one of `values`, inside its quantifiers too.
bool Encoder::readsAny(Value v, const llvm::DenseSet<Value> &values) {
  llvm::SmallVector<Value> work{v};
  llvm::DenseSet<Value> seen;
  llvm::DenseSet<Operation *> walked;
  while (!work.empty()) {
    Value t = work.pop_back_val();
    if (!seen.insert(t).second)
      continue;
    if (values.contains(t))
      return true;
    Operation *op = t.getDefiningOp();
    if (!op || !walked.insert(op).second)
      continue;
    for (Value o : op->getOperands())
      work.push_back(o);
    bool found = false;
    op->walk([&](Operation *inner) {
      for (Value r : inner->getResults())
        if (values.contains(r))
          found = true;
      for (Value o : inner->getOperands())
        work.push_back(o);
    });
    if (found)
      return true;
  }
  return false;
}

// Whether a term reads a quantifier's variable. A call at ground
// arguments inside a quantifier keeps its definition there alone.
bool Encoder::readsBound(Value v) {
  llvm::SmallVector<Value> work{v};
  llvm::DenseSet<Value> seen;
  while (!work.empty()) {
    Value t = work.pop_back_val();
    if (!seen.insert(t).second)
      continue;
    if (mlir::isa<mlir::BlockArgument>(t))
      return true;
    Operation *op = t.getDefiningOp();
    if (!op)
      continue;
    if (op->getNumRegions() > 0)
      return true;
    for (Value o : op->getOperands())
      work.push_back(o);
  }
  return false;
}

// A spec function whose definition can be stated over its own
// parameters: scalars only, outside any cycle of calls, and calling
// nothing, so its trigger cannot match a term its own body makes.
bool Encoder::definableOverParams(mlir::func::FuncOp callee) {
  if (measureOf(callee) || callee->hasAttr("pia.recursive_group"))
    return false;
  mlir::Block &entry = callee.getBody().front();
  if (entry.getNumArguments() == 0)
    return false; // a constant: ground
  // Integers and Booleans: a float's definition, through its bits or a
  // real, costs the attempt more than it finds.
  auto scalar = [](Type t) { return mlir::isa<IntType>(t) || t.isInteger(1); };
  for (mlir::BlockArgument a : entry.getArguments())
    if (!scalar(a.getType()) || !sortOf(a.getType()))
      return false;
  for (Type t : callee.getFunctionType().getResults())
    if (!scalar(t) || !sortOf(t))
      return false;
  // A body of arithmetic alone: one that calls a function, as `equiv`
  // calls Ord's `less`, puts new terms under every application, which
  // the theory's axioms then match, and a BtreeNodePair assertion that
  // proved in 17 s timed out.
  bool plain = true;
  callee.walk([&](Operation *op) {
    if (mlir::isa<mlir::func::CallOp, contract::ForallOp, contract::ExistsOp>(
            op))
      plain = false;
  });
  return plain;
}

// Asserts, once per query, `forall params. f params = body` with the
// application as its trigger, the facts the body's unfolding makes
// joining the conclusion, as a theory axiom's do.
void Encoder::defineOverParams(mlir::func::FuncOp callee, unsigned k) {
  if (!definedOverParams_.insert({callee.getOperation(), k}).second)
    return;
  mlir::Block &entry = callee.getBody().front();
  llvm::SmallVector<Type> sorts;
  llvm::SmallVector<std::string> names;
  for (mlir::BlockArgument a : entry.getArguments()) {
    sorts.push_back(sortOf(a.getType()));
    names.push_back("p" + std::to_string(a.getArgNumber()));
  }
  llvm::SmallVector<llvm::StringRef> nameRefs(names.begin(), names.end());
  bool failed = false, stated = false;
  unsigned before = unknowns_;
  auto bindParams = [&](Demand &d, mlir::ValueRange vars) {
    for (mlir::BlockArgument a : entry.getArguments())
      d.values[a] = vars[a.getArgNumber()];
  };
  auto body = [&](OpBuilder &ob, Location, mlir::ValueRange vars) -> Value {
    OpBuilder::InsertionGuard g(b_);
    b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
    ++quantifierDepth_;
    Demand d;
    bindParams(d, vars);
    size_t mark = pendingDefs_.size();
    defsFrom_ = SIZE_MAX;
    forceUnfold_ = callee.getOperation();
    if (!specCall(callee, k, d))
      failed = true;
    forceUnfold_ = nullptr;
    // The result's range and the callee's ensures, which come before
    // the unfolding, are stated where it is called; repeated here they
    // made a false goal time out again (#618).
    if (defsFrom_ == SIZE_MAX)
      failed = true;
    Value facts = boolConst(true);
    for (size_t i = mark; i < pendingDefs_.size(); ++i) {
      nestedDefs_.erase(pendingDefs_[i]);
      if (i < defsFrom_)
        continue;
      facts = andOf(facts, pendingDefs_[i]);
      stated = true;
    }
    pendingDefs_.resize(mark);
    --quantifierDepth_;
    return facts;
  };
  llvm::SmallVector<Value> patternTerms;
  auto patterns = [&](OpBuilder &ob, Location,
                      mlir::ValueRange vars) -> mlir::ValueRange {
    OpBuilder::InsertionGuard g(b_);
    b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
    llvm::SmallVector<Value> flat(vars.begin(), vars.end());
    if (Value t = applySpecFun(callee, k, flat))
      patternTerms.push_back(t);
    else
      failed = true;
    return mlir::ValueRange(patternTerms);
  };
  OpBuilder::InsertionGuard guard(b_);
  b_.setInsertionPointToEnd(solverBlock_);
  auto q = create<mlir::smt::ForallOp>(
      mlir::TypeRange(sorts), body, llvm::ArrayRef<llvm::StringRef>(nameRefs),
      patterns);
  markOrigin(q, kFromSpec);
  if (failed || !stated || unknowns_ != before) {
    eraseTerm(q);
    return;
  }
  assertTerm(q.getResult());
}

// A spec call met while demanding a contract.
// The contents and the length that a buffer argument passes to a spec
// function, as its parameter takes them, or nulls.
std::pair<Value, Value> Encoder::bufferArg(Value actual, Demand &d) {
  // `old xs` passed to a spec function: xs as it was on entry, with its
  // length, which a slice keeps (ADR 0044, `permutation xs (old xs)`).
  if (auto o = actual.getDefiningOp<contract::OldOp>();
      o && d.oldArrays && o.getValue() == rootOf(o.getValue())) {
    Value inner = o.getValue();
    Value arr = d.oldArrays->lookup(inner);
    Value len = d.lengths.lookup(inner);
    if (!len)
      len = lengths_.lookup(inner);
    return {arr, len};
  }
  (void)demand(actual, d); // a view records its offset and length
  // A view the callee returns, seen from its caller: `result` is the
  // call's own array, not the view of the callee's argument the body
  // made it from, whose offset the caller never learns (#1290). A view
  // whose offset is known, such as a field of a static instance's
  // element, is read through its root below, as before.
  if (Value arr = d.arrays.lookup(actual))
    if (Value len = d.lengths.lookup(actual))
      if (actual == rootOf(actual) ||
          (!d.views.lookup(actual) && !views_.lookup(actual)))
        return {arr, len};
  actual = same(actual);
  Value root = rootOf(actual);
  Value arr = d.arrays.lookup(root);
  Value len = d.lengths.lookup(actual);
  if (!len)
    len = lengths_.lookup(actual);
  if (!arr || !len)
    return {};
  if (actual != root) {
    Value off = d.views.lookup(actual);
    if (!off)
      off = views_.lookup(actual);
    if (!off)
      return {};
    arr = viewArray(arr, off, len, /*reuse=*/true, strideOf(actual));
    if (!arr)
      return {};
  }
  return {arr, len};
}

// That the slice `actual` of `len` elements is inside the buffer it is part
// of, when boundView made it. What a spec function says of a slice is stated
// there only: said of every offset, a model that refutes a false goal had to
// meet it far past the buffer's end, which Z3 searched for a minute (#2229).
Value Encoder::sliceWithin(Value actual, Value len, Demand &d) {
  using P = mlir::smt::BVCmpPredicate;
  while (auto o = actual.getDefiningOp<contract::OldOp>())
    actual = o.getValue();
  actual = same(actual);
  Value root = rootOf(actual);
  auto of = [&](llvm::DenseMap<Value, Value> &mine,
                llvm::DenseMap<Value, Value> &walk, Value v) {
    Value t = mine.lookup(v);
    return t ? t : walk.lookup(v);
  };
  Value off = of(d.views, views_, actual),
        whole = of(d.lengths, lengths_, root);
  if (actual == root || !off || !whole)
    return Value();
  Value size = len;
  if (unsigned k = strideOf(actual); k != 1)
    size = bvBin("mul", len, bv(k));
  return andOf(cmp(P::sge, off, bv(0)),
               cmp(P::sle, bvBin("add", off, size), whole));
}

// Whether `v`, as `d` reads it, may be outside its type (maybeOutside).
bool Encoder::outsideIn(Value v, Demand &d) {
  Demand *prev = cur_;
  cur_ = &d;
  bool outside = maybeOutside(v);
  cur_ = prev;
  return outside;
}

// A demand made inside another reads the faces that one reads: memory
// before a call among them.
void Encoder::inheritFaces(Demand &from, Demand &to) {
  for (auto &[k, arr] : from.arrays)
    if (faces_.count(k))
      to.arrays[k] = arr;
}

// A spec function that returns a cast of its bytes, `carve b o n`, is its
// body at the call: the view reads the caller's face (ADR 0130, decision
// 4), which an uninterpreted function of the bytes' array could not.
Value Encoder::inlineFacedView(mlir::func::CallOp call, unsigned k, Demand &d) {
  mlir::func::FuncOp callee = calleeOf(call);
  if (!callee || callee.isExternal() || call->hasAttr("pia.unsafe") ||
      !mlir::isa<SliceType>(call.getResult(k).getType()))
    return Value();
  if (!isSpecFunction(callee) && !isPureFunction(callee))
    return Value();
  // Its precondition is a goal where it is called, as for any spec call.
  mlir::Block &entry = callee.getBody().front();
  Value ret;
  callee.walk([&](mlir::func::ReturnOp r) {
    if (k < r.getNumOperands())
      ret = r.getOperand(k);
  });
  if (!ret || !castSource(ret))
    return Value();
  Demand body;
  body.call = true;
  body.before = d.before;
  inheritFaces(d, body);
  for (unsigned i = 0; i < call.getNumOperands(); ++i) {
    Value formal = entry.getArgument(i), actual = call.getOperand(i);
    if (mlir::isa<ArrayType, SliceType>(actual.getType())) {
      if (holdsSlices(actual.getType()))
        return Value();
      auto [arr, len] = bufferArg(actual, d);
      if (!arr || !len)
        return Value();
      body.arrays[formal] = arr;
      body.lengths[formal] = len;
      if (auto at = bytesAt(actual, d.views); at.first)
        body.alias[formal] = at;
      continue;
    }
    Value t = demand(actual, d);
    if (!t)
      return Value();
    body.values[formal] = t;
    if (outsideIn(actual, d))
      body.computed.insert(formal);
  }
  if (!demand(ret, body))
    return Value();
  Value key;
  {
    Demand *prev = cur_;
    cur_ = &body;
    key = faceKey(ret);
    cur_ = prev;
  }
  Value off = body.views.lookup(ret), len = body.lengths.lookup(ret);
  Value arr = key ? body.arrays.lookup(key) : Value();
  if (!key || !off || !len || !arr)
    return Value();
  Value v = call.getResult(k);
  d.faced[v] = key;
  d.views[v] = off;
  d.lengths[v] = len;
  d.arrays[key] = arr;
  return bv(0); // a placeholder: buffers are not terms
}

// inlineFacedView where the walk meets the call: its result reads the
// face, with its offset and length, instead of a fresh array.
void Encoder::walkFacedView(mlir::func::CallOp call, Value r) {
  Demand w;
  for (Value a : call.getOperands()) {
    if (mlir::isa<ArrayType, SliceType>(a.getType())) {
      a = same(a);
      Value root = rootOf(a);
      Value arr = arrays_.lookup(root), len = lengths_.lookup(a);
      if (!arr || !len)
        return;
      w.arrays[root] = arr;
      w.lengths[a] = len;
      continue;
    }
    Value t = term(a);
    if (!t)
      return;
    w.values[a] = t;
  }
  if (!inlineFacedView(call, mlir::cast<mlir::OpResult>(r).getResultNumber(),
                       w))
    return;
  Value key = w.faced.lookup(r);
  walkFaced_[r] = key;
  views_[r] = w.views.lookup(r);
  lengths_[r] = w.lengths.lookup(r);
}

// A call with effects that `demand` meets, such as one in a callee's
// precondition at its call site: a fresh value that meets the callee's
// postcondition where its precondition holds, as stepping the call in
// the caller's own contract gives it. Without it the value was any
// value at all, so `requires ok x && more x` could not meet a callee's
// `requires ok x && more x` (#1390). Two such calls are not known
// equal; only the contract says what each is.
Value Encoder::effectCall(mlir::func::CallOp call, unsigned k, Demand &d) {
  mlir::func::FuncOp callee = calleeOf(call);
  if (!callee || callee.isExternal() || callee.getBody().empty() ||
      call->hasAttr("pia.unsafe") || quantifierDepth_ > 0 ||
      k >= call.getNumResults() ||
      llvm::is_contained(ensuresStack_, callee.getOperation()))
    return Value();
  mlir::Block &entry = callee.getBody().front();
  if (entry.getNumArguments() != call.getNumOperands())
    return Value();
  unsigned before = unknowns_;
  Demand post;
  post.call = true;
  post.before = d.before;
  for (unsigned i = 0; i < call.getNumOperands(); ++i) {
    Value actual = call.getOperand(i);
    // Only calls that read: one that writes an argument keeps the call
    // an unknown. A buffer it reads is its contents and length here, as
    // for a pure call (demandSpecCall); `old` of one is left unknown.
    Value formal = entry.getArgument(i);
    if (callWrites(call, i))
      return Value();
    if (outsideIn(actual, d))
      post.computed.insert(formal);
    if (mlir::isa<ArrayType, SliceType>(actual.getType())) {
      if (actual.getDefiningOp<contract::OldOp>())
        return Value();
      auto [arr, len] = bufferArg(actual, d);
      if (!arr || !len)
        return Value();
      post.arrays[formal] = arr;
      post.lengths[formal] = len;
      if (auto at = bytesAt(actual, d.views); at.first)
        post.alias[formal] = at;
      if (holdsSlices(actual.getType())) {
        Value root = rootOf(actual);
        Value lens = d.inner.lookup(root);
        if (!lens)
          lens = innerLengths_.lookup(root);
        if (!lens)
          return Value();
        if (actual != root) {
          Value off = d.views.lookup(actual);
          if (!off)
            off = views_.lookup(actual);
          lens = viewArray(lens, off, len);
          if (!lens)
            return Value();
        }
        post.inner[formal] = lens;
      }
      continue;
    }
    Value t = demand(actual, d);
    if (!t)
      return Value();
    post.values[formal] = t;
  }
  post.oldArrays = post.arrays;
  post.oldInner = post.inner;
  llvm::SmallVector<Value> results;
  for (Type t : callee.getFunctionType().getResults()) {
    std::optional<Value> h = havoc(t);
    if (!h)
      return Value();
    results.push_back(*h);
  }
  Value facts = boolConst(true);
  callee.walk([&](mlir::func::ReturnOp ret) {
    for (unsigned j = 0; j < ret.getNumOperands() && j < results.size(); ++j) {
      auto prev = post.values.find(ret.getOperand(j));
      if (prev != post.values.end()) {
        if (prev->second)
          facts = andOf(facts, eq(results[j], prev->second));
        continue;
      }
      post.values[ret.getOperand(j)] = results[j];
    }
  });
  ensuresStack_.push_back(callee.getOperation());
  Value pre = argsInRange(entry, post);
  bool ok = true;
  for (auto r : entry.getOps<contract::RequiresOp>()) {
    Value p = demand(r.getPredicate(), post);
    if (!p)
      ok = false;
    else
      pre = andOf(pre, p);
  }
  callee.walk([&](contract::EnsuresOp e) {
    Value p = demand(e.getPredicate(), post);
    if (!p)
      ok = false;
    else
      facts = andOf(facts, p);
  });
  ensuresStack_.pop_back();
  if (!ok || unknowns_ != before) {
    unknowns_ = before;
    return Value();
  }
  assume(implies(pre, facts));
  return results[k];
}

Value Encoder::demandSpecCall(mlir::func::CallOp call, unsigned k, Demand &d) {
  mlir::func::FuncOp callee = calleeOf(call);
  if (!callee || callee.isExternal())
    return Value();
  if (!specFunsOf(callee) && !ensurePureSpecFun(callee))
    return Value();
  mlir::Block &entry = callee.getBody().front();
  Demand args;
  args.call = true;
  args.before = d.before;
  inheritFaces(d, args);
  struct Through {
    Value formal, param;
    IntType type;
  };
  llvm::SmallVector<Through> through;
  for (unsigned i = 0; i < call.getNumOperands(); ++i) {
    Value formal = entry.getArgument(i), actual = call.getOperand(i);
    if (mlir::isa<ArrayType, SliceType>(actual.getType())) {
      auto [arr, len] = bufferArg(actual, d);
      if (!arr || !len)
        return Value();
      args.arrays[formal] = arr;
      args.lengths[formal] = len;
      if (quantifierDepth_ > 0 && boundViewOf(arr))
        if (Value in = sliceWithin(actual, len, d))
          args.within[formal] = in;
      {
        Value a = actual;
        while (auto o = a.getDefiningOp<contract::OldOp>())
          a = o.getValue();
        if (a.getDefiningOp<SliceOp>() || d.computed.contains(a)) {
          args.computed.insert(formal);
          if (cannotContradict(callee)) {
            args.loose.insert(formal);
          } else if (d.onPath.contains(a)) {
            args.onPath.insert(formal);
            args.path = d.path;
          }
        }
        if (a.getDefiningOp<LoadOp>())
          args.loaded.insert(formal);
      }
      if (auto at = bytesAt(actual, d.views); at.first)
        args.alias[formal] = at;
      // `old xs` of a buffer of slices passes its elements' lengths as
      // they were too, or the call cannot be made and stands for an
      // unknown: `used (old g) z` after a call writing g did not meet
      // the callee's frame `old (used g z)` (#1130).
      if (auto o = actual.getDefiningOp<contract::OldOp>();
          o && d.oldArrays && o.getValue() == rootOf(o.getValue())) {
        if (holdsSlices(actual.getType())) {
          Value lens = d.oldInner ? d.oldInner->lookup(o.getValue())
                                  : entryInner_.lookup(o.getValue());
          if (!lens)
            return Value();
          args.inner[formal] = lens;
        } else if (testsMoved(callee, i)) {
          if (Value held = d.oldInner ? d.oldInner->lookup(o.getValue())
                                      : entryInner_.lookup(o.getValue()))
            args.inner[formal] = held;
        }
        continue;
      }
      Value root = rootOf(actual);
      // A buffer of slices passes its elements' lengths; one whose slots
      // the spec function tests, which are full (#1141).
      bool slots = !holdsSlices(actual.getType()) && testsMoved(callee, i);
      if (holdsSlices(actual.getType()) || slots) {
        Value lens = d.inner.lookup(root);
        if (!lens)
          lens = innerLengths_.lookup(root);
        // The function's own buffer, as it is now: the state is made
        // when first asked for.
        if (!lens && slots && !d.oldArrays &&
            fn_->isAncestor(root.getParentRegion()->getParentOp()))
          lens = heldOf(root);
        if (!lens)
          return Value();
        if (actual != root) {
          Value off = d.views.lookup(actual);
          if (!off)
            off = views_.lookup(actual);
          lens = viewArray(lens, off, len);
          if (!lens)
            return Value();
        }
        args.inner[formal] = lens;
      }
    } else {
      Value t = demand(actual, d);
      if (!t)
        return Value();
      // An argument the spec body computed, `k - 1`, is exact, and may
      // be outside the parameter's type; a parameter, a load, an imported
      // function's result or a constant is not.
      // `old` of one of those is the same value as it was on entry, and
      // one widened into the parameter's type is inside it.
      Value root = actual;
      for (;;) {
        if (auto o = root.getDefiningOp<contract::OldOp>()) {
          root = o.getOperand();
          continue;
        }
        auto c = root.getDefiningOp<ConvertOp>();
        if (c && c.isWidening() && c.getType() == formal.getType()) {
          root = c.getInput();
          continue;
        }
        break;
      }
      Operation *def = root.getDefiningOp();
      if (def && !mlir::isa<LoadOp, ArbitraryOp>(def) &&
          !def->hasTrait<mlir::OpTrait::ConstantLike>())
        args.computed.insert(formal);
      if (!def && d.computed.contains(root))
        if (auto it = mlir::dyn_cast<IntType>(formal.getType()))
          through.push_back({formal, root, it});
      args.values[formal] = t;
      {
        Value a = actual;
        while (auto o = a.getDefiningOp<contract::OldOp>())
          a = o.getValue();
        if (a.getDefiningOp<LoadOp>())
          args.loaded.insert(formal);
      }
    }
  }
  // A parameter of the call being unfolded whose own argument was
  // computed is outside its type where that call is (argsInRange), as `k`
  // is in `cap k` while unfolding `s (k - 1)` at k = 0. The facts this
  // call's unfolding states would be claimed of `cap (0 - 1)`, which no
  // proof covered: beside its result range `0 <= cap (0 - 1)`, a
  // definition `cap (0 - 1) = -2` contradicts, and proves any goal
  // (#958). A call already guarded, by a computed argument or a
  // precondition, takes the parameter's range into its guard, as the
  // call it came through did. One that is not gets the parameter held to
  // its type: itself where it is inside, so the call's facts are its own,
  // and the type's least value where not, where they are true facts of
  // another call. Its facts stay unguarded equations, which the solver
  // substitutes away; a guard on each would not let it, and the queries
  // grow tenfold (json_shape_route_run.pia).
  //
  // A callee whose facts cannot contradict each other at any argument
  // needs neither: one with no recursion, no postcondition and only
  // boolean results, whose only fact is a definition by a term. Its
  // parameters stay computed for the calls inside it, which are kept by these
  // same rules, but out of its guard. Holding the hundred fields of a map's
  // `valid` instead took SparseHash's goals past the solver's limit.
  if (!through.empty()) {
    bool guarded =
        !args.computed.empty() || !entry.getOps<contract::RequiresOp>().empty();
    bool consistent = !guarded && cannotContradict(callee);
    for (const Through &p : through) {
      // A call of code's passes its path down with its arguments.
      if (d.onPath.contains(p.param) && !consistent) {
        args.computed.insert(p.formal);
        args.onPath.insert(p.formal);
        args.path = d.path;
        continue;
      }
      if (guarded || consistent) {
        args.computed.insert(p.formal);
        if (consistent)
          args.loose.insert(p.formal);
        continue;
      }
      Value &h = d.held[{p.param, p.type}];
      if (!h) {
        Value t = args.values.lookup(p.formal);
        h = ite(inRange(t, p.type), t, bv(p.type.getLo()));
      }
      args.values[p.formal] = h;
    }
  }
  return specCall(callee, k, args);
}

// Whether a spec function's facts at any arguments, its definition and
// its result's range, hold together: it is not recursive, so its
// definition is a term; its results are booleans, with no range the
// term might leave; and it has no postcondition.
bool Encoder::cannotContradict(mlir::func::FuncOp f) {
  // What a theory's function gives is for its axioms to say (#2621).
  if (f.isExternal())
    return false;
  if (measureOf(f) || f->hasAttr("pia.recursive_group"))
    return false;
  if (!f.getBody().front().getOps<contract::EnsuresOp>().empty())
    return false;
  if (!llvm::all_of(f.getFunctionType().getResults(),
                    [](Type t) { return t.isInteger(1); }))
    return false;
  bool self = false;
  f.walk([&](mlir::func::CallOp c) {
    self = self || c.getCallee() == f.getSymName();
  });
  return !self;
}

// Under `old`, a call the walk has already stepped, with its contract
// assumed, is already that value when its postconditions do not read
// memory, so demanding it needs no uninterpreted function.
bool Encoder::steppedOldCall(mlir::func::CallOp call, Value v,
                             const Demand &d) {
  if (!d.envForBlockArgs || !env_.lookup(v))
    return false;
  return llvm::none_of(
             call.getOperandTypes(),
             [](Type t) { return mlir::isa<ArrayType, SliceType>(t); }) ||
         !ensuresReadMemory(calleeOf(call));
}

} // namespace pia::verify
