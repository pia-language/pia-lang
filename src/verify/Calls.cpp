// Encoder's methods for calls and pure functions.
#include "verify/Encoder.h"

#include "verify/Varying.h"

namespace pia::verify {

// Whether a while loop's condition calls a function `demand` cannot
// apply as a term: one with effects, whose result is a fresh value with
// only its postcondition to say what it is.
bool Encoder::needsReplay(mlir::Block &before) {
  bool found = false;
  before.walk([&](mlir::func::CallOp call) {
    if (found || call.getNumResults() == 0 || isGhostOp(call))
      return;
    mlir::func::FuncOp callee = calleeOf(call);
    if (!callee || callee->hasAttr("pia.generic_eq") || isAbstract(callee))
      return;
    if (!call->hasAttr("pia.unsafe") &&
        (isSpecFunction(callee) || definesValue(callee) ||
         contractOnly(callee) || isPureFunction(callee)))
      return;
    found = true;
  });
  return found;
}

// The array a callee sees for a buffer argument: the root's own array, or
// for a slice a fresh array of its elements.
Value Encoder::calleeArray(Value actual) {
  actual = same(actual);
  Value root = rootOf(actual);
  Value arr = arrays_.lookup(root);
  if (!arr || actual == root)
    return arr;
  Value off = views_.lookup(actual), len = lengths_.lookup(actual);
  if (!off || !len)
    return declare(arr.getType(), "", false);
  return viewArray(arr, off, len, false, strideOf(actual));
}

// The element lengths a callee sees for a buffer of slices (ADR 0048):
// the root's own, or for a view of it, those of the elements it views.
Value Encoder::calleeInner(Value actual) {
  Value root = rootOf(actual);
  Value lens = innerLengths_.lookup(root);
  if (!lens || actual == root)
    return lens;
  Value off = views_.lookup(actual), len = lengths_.lookup(actual);
  if (!off || !len)
    return declare(lens.getType(), "", false);
  return viewArray(lens, off, len);
}

// The same for an argument of a call that a contract makes, whose length
// is `len`: under `old`, the lengths on entry. Null when they are unknown.
Value Encoder::innerArg(Value actual, Demand &d, Value len) {
  if (auto o = actual.getDefiningOp<contract::OldOp>())
    if (d.oldArrays && o.getValue() == rootOf(o.getValue()))
      return d.oldInner ? d.oldInner->lookup(o.getValue())
                        : entryInner_.lookup(o.getValue());
  Value root = rootOf(actual);
  Value lens = d.inner.lookup(root);
  if (!lens)
    lens = innerLengths_.lookup(root);
  if (!lens || actual == root)
    return lens;
  Value off = d.views.lookup(actual);
  if (!off)
    off = views_.lookup(actual);
  return off && len ? viewArray(lens, off, len) : Value();
}

// Where the value of a call that only feeds contracts matters: the
// guards of the short-circuit operators it is the right operand of, on
// its way to the contract. `a ==> f x` is `not a || f x`, so f x is read
// only where a holds; `a && f x` likewise, and `a || f x` where a does
// not. The walk follows single uses only, and stops at a guard it cannot
// encode yet, which only leaves the goal stronger (#282).
// With `build` false it only says whether there is one: any non-null
// value, with no term made for it.
// A call with several results (one per field once ScalarizeRecords has
// split a record) is read wherever any result it gives is read, so its
// guard is the disjunction of its used results' guards, and it has none
// if any of them has none (#1307).
Value Encoder::contractGuard(Operation *op, bool build) {
  llvm::DenseMap<Operation *, Guards> known;
  return allOf(contractGuards(op, build, known));
}

// The conjunction of `guards`, first to last, or null when there are none.
Value Encoder::allOf(const Guards &guards) {
  Value acc;
  for (Value g : guards)
    acc = acc ? andOf(acc, g) : g;
  return acc;
}

// The guards contractGuard joins, the nearest reader's first. `known` holds
// those found so far, so that an op whose results all reach the same one, as
// a record's fields do, is walked once.
Encoder::Guards
Encoder::contractGuards(Operation *op, bool build,
                        llvm::DenseMap<Operation *, Guards> &known) {
  if (auto it = known.find(op); it != known.end())
    return it->second;
  llvm::SmallVector<Guards> ways;
  for (Value r : op->getResults())
    if (!r.use_empty())
      ways.push_back(resultGuards(r, build, known));
  return known[op] = anyOf(ways, build);
}

// The guards of one value on its way to a contract: see contractGuard. A
// value read more than once is needed wherever one of its readers needs it.
Encoder::Guards
Encoder::resultGuards(Value v, bool build,
                      llvm::DenseMap<Operation *, Guards> &known) {
  llvm::SmallVector<Guards> ways;
  llvm::SmallPtrSet<Operation *, 4> met;
  for (Operation *u : v.getUsers())
    if (met.insert(u).second)
      ways.push_back(readerGuards(v, u, build, known));
  return anyOf(ways, build);
}

// Where one of `ways` holds: none when one of them has no guard.
Encoder::Guards Encoder::anyOf(llvm::ArrayRef<Guards> ways, bool build) {
  if (ways.empty())
    return {};
  for (const Guards &w : ways)
    if (w.empty())
      return {};
  if (!build || llvm::all_equal(ways))
    return ways.front();
  Value acc;
  for (const Guards &w : ways) {
    Value g = allOf(w);
    acc = acc ? orOf(acc, g) : g;
  }
  return {acc};
}

// The guards under which `u` needs its operand `v`.
Encoder::Guards
Encoder::readerGuards(Value v, Operation *u, bool build,
                      llvm::DenseMap<Operation *, Guards> &known) {
  Guards guards;
  bool isOr = mlir::isa<mlir::arith::OrIOp>(u);
  if ((isOr || mlir::isa<mlir::arith::AndIOp>(u)) && u->getOperand(1) == v &&
      u->getOperand(0) != v) {
    // `a ==> b` negates a after the call is walked, so `not a` is
    // read through to a.
    Value l = u->getOperand(0);
    bool negated = false;
    if (auto x = l.getDefiningOp<mlir::arith::XOrIOp>())
      if (auto c = x.getRhs().getDefiningOp<mlir::arith::ConstantOp>())
        if (auto b = mlir::dyn_cast<mlir::BoolAttr>(c.getValue());
            b && b.getValue()) {
          l = x.getLhs();
          negated = true;
        }
    // A left side with no term yet is left out, and the readers after it still
    // guard `v`: so it is of the fields that `=` compares in a record (#2207).
    if (Value left = env_.lookup(l)) {
      if (!build)
        return {left};
      guards.push_back(isOr != negated ? notOf(left) : left);
    }
  }
  if (!isContractSink(u))
    llvm::append_range(guards, contractGuards(u, build, known));
  return guards;
}

// A call is checked against the callee's contract, not its body: its
// preconditions are goals, and its postconditions are assumed about a
// fresh result.
bool Encoder::stepCall(mlir::func::CallOp call) {
  auto callee = calleeOf(call);
  // `=` on a generic's type parameter is equality in its sort (ADR 0043).
  if (callee && callee->hasAttr("pia.generic_eq")) {
    Value a = term(call.getOperand(0)), b = term(call.getOperand(1));
    if (!a || !b)
      return false;
    env_[call.getResult(0)] = eq(a, b);
    return true;
  }
  // `size_of t` over sorts is a call of `pia.size_of<t>` (#1513): a
  // constant named `pia_sz…`, so that solve::sharedSizes can give the
  // bit-blaster the size itself at every use, which shares its dividers
  // and multipliers, while int-blasting keeps a copy per use (#1573).
  if (callee && callee->hasAttr("pia.generic_size") &&
      call.getNumOperands() == 0 && call.getNumResults() == 1)
    if (auto it = mlir::dyn_cast<IntType>(call.getResult(0).getType()))
      if (Value app = abstractCall(callee, {})) {
        Value v = create<mlir::smt::DeclareFunOp>(
            bvType(), b_.getStringAttr(cat("pia_sz", nextName_++)));
        assertTerm(inRange(v, it));
        env_[call.getResult(0)] = v;
        bothRuns_.insert(v);
        assume(eq(v, app));
        return true;
      }
  bool hasBody = callee && !callee.isExternal();
  // A theory's step has no body: its guard is in a lemma beside it.
  auto stated = callee && !call->hasAttr("pia.guard_asked")
                    ? guardOf(callee)
                    : mlir::func::FuncOp();
  if (!stated && hasBody)
    stated = callee;
  llvm::SaveAndRestore<Operation *> asked(askedOf_, call.getOperation());
  noteHolders(call);
  // The views this call's arguments make are shared by its own
  // precondition and postcondition, and with contracts and spec
  // functions over the same slice (viewArray).
  struct ViewScope {
    Encoder &e;
    Operation *call;
    bool spec;
    ~ViewScope() {
      e.viewCall_ = call;
      e.viewSpec_ = spec;
    }
  } viewScope{*this, viewCall_, viewSpec_};
  viewCall_ = call.getOperation();
  viewSpec_ = spec_.contains(call.getOperation()) ||
              (callee && callee->hasAttr(PiaDialect::getSpecAttrName()));
  // A call in a contract is needed only under its guard, so its
  // precondition is a goal, and its postconditions facts, only there.
  // That holds for a call IRGen made for a contract even when it is not
  // specification, such as a call to an ordinary function with a
  // precondition: `ok m p && more m p` reads `more m p` only where
  // `ok m p` holds (#1367).
  // A spec function's body has its own guards (specBodyGuard, #973).
  auto encloser = call->getParentOfType<mlir::func::FuncOp>();
  bool inSpecBody =
      encloser && encloser->hasAttr(PiaDialect::getSpecAttrName());
  bool inContract = spec_.contains(call.getOperation()) ||
                    (call->hasAttr("pia.in_contract") && !inSpecBody);
  Value guard = inContract ? contractGuard(call.getOperation()) : Value();
  // A call that is code rather than specification, such as `n % d` once
  // it is lowered to a call, has its facts assumed where its
  // precondition holds rather than under the guard: the callee's
  // contract says as much, and it keeps the facts as strong as they were
  // before the guard, where the precondition was assumed everywhere
  // (#1367). The precondition must be known to stand in for the guard.
  bool byPre = guard && !spec_.contains(call.getOperation());
  Value preHolds, unproved;
  Demand pre;
  pre.call = true;
  const bool where = stated && asksWhere(stated);
  const auto placed = where ? placesAsked(stated) : llvm::DenseSet<Value>();
  if (stated) {
    mlir::Block &entry = stated.getBody().front();
    for (unsigned i = 0; i < call.getNumOperands(); ++i) {
      Value formal = entry.getArgument(i), actual = call.getOperand(i);
      if (mlir::isa<IntType, SliceType>(actual.getType()) &&
          maybeOutside(actual)) {
        pre.computed.insert(formal);
        if (cannotContradict(callee))
          pre.loose.insert(formal);
        // A spec function's callers unfold its calls by the ranges, and
        // so does its own proof.
        else if (Value path = isSpecFunction(fn_) ? Value() : typedOn(actual)) {
          pre.onPath.insert(formal);
          pre.path = path;
        }
      }
      if (mlir::isa<ArrayType, SliceType>(actual.getType())) {
        pre.arrays[formal] = calleeArray(actual);
        pre.lengths[formal] = lengths_.lookup(actual);
        if (auto at = bytesAt(actual, views_); at.first)
          pre.alias[formal] = at;
        if (placed.contains(formal))
          pre.place[formal] = startOf(actual, views_);
        if (holdsSlices(actual.getType())) {
          if (Value lens = calleeInner(actual))
            pre.inner[formal] = lens;
        } else if (testsMoved(callee, i)) {
          if (Value held = calleeHeld(actual))
            pre.inner[formal] = held;
        }
      } else {
        pre.values[formal] = term(actual);
      }
    }
    for (auto r : entry.getOps<contract::RequiresOp>()) {
      if (r->hasAttr("pia.of_rec") && recsKept(r.getPredicate(), call))
        continue;
      // A precondition the verifier cannot encode is an unknown bool:
      // the goal fails, and assuming it later assumes nothing.
      Value p = demand(r.getPredicate(), pre);
      if (!p) {
        p = declare(boolType(), "", false);
        byPre = false;
      } else if (byPre) {
        preHolds = preHolds ? andOf(preHolds, p) : p;
      }
      // A record's invariant (ADR 0074) of an element read from a
      // buffer: a buffer holds only values of its element type, each
      // proved to meet the invariant where it was built, as a load
      // assumes an element's range. Assumed, so a contract may apply a
      // spec function to `xs.[k]` (#1504). An element moved out of its slot
      // left its slices empty there, and may not meet it (#2060). A spec
      // function may be applied to such a slot all the same: what is known
      // of its result is known where its precondition holds.
      llvm::SmallVector<LoadOp> owned;
      if (r->hasAttr("pia.invariant") &&
          readsOnlyLoads(r, call, entry, &owned)) {
        Value full, known = p;
        for (LoadOp slice : owned)
          if (Value some = slotFull(slice))
            full = full ? orOf(full, some) : some;
        if (full)
          known = implies(full, p);
        if (owned.empty() || full)
          assertTerm(guard ? implies(guard, known) : known);
        if (!owned.empty() && isSpecFunction(callee) &&
            !callee->hasAttr("pia.lemma")) {
          unproved = unproved ? andOf(unproved, p) : p;
          p = full ? known : boolConst(true);
        }
      }
      if (guard)
        p = implies(guard, p);
      goal(ObligationKind::requires_, call,
           cat("the precondition of '", shownCallee(call.getCallee()),
               "' holds"),
           p, false);
      if (done_)
        return false;
    }
  }
  if (hasBody && !inContract && !call->hasAttr("pia.in_ghost") &&
      !tellsNoMore(call, callee, pre))
    return false;
  // Facts hold under the guard, or for a call that is code, where its
  // precondition does (byPre), which a call without one always does.
  Value factGuard = !hasBody ? guard : byPre ? preHolds : guard;
  if (unproved)
    factGuard = factGuard ? andOf(factGuard, unproved) : unproved;
  // Neither says that the arguments are in their types, which the
  // callee's proof took from them. In code the path does, by the goals
  // of the arithmetic on it; a contract's has none (#1843).
  if (inContract && hasBody && !pre.computed.empty()) {
    Value in = argsInRange(callee.getBody().front(), pre);
    factGuard = factGuard ? andOf(factGuard, in) : in;
  }
  // Without a measure, recursion on a recursive value is structural
  // (ADR 0047, section 3): the call terminates when its first argument
  // of a recursive type is a component of the parameter, of smaller
  // depth, as a name a `match` binds below the top is.
  std::optional<unsigned> structural;
  if (hasBody && callee == fn_ && !measureOf(fn_))
    for (unsigned i = 0; i < fn_.getNumArguments(); ++i)
      if (mlir::isa<RecType>(fn_.getArgument(i).getType())) {
        structural = i;
        break;
      }
  if (structural) {
    auto rt = mlir::cast<RecType>(fn_.getArgument(*structural).getType());
    Value now = term(fn_.getArgument(*structural));
    Value next = term(call.getOperand(*structural));
    Value t = now && next ? decreasesTerm(recMeasure("depth", now, rt),
                                          recMeasure("depth", next, rt))
                          : Value();
    goal(ObligationKind::decreases, call,
         cat("the recursion terminates: '", argName(*structural),
             "' is smaller in each recursive call"),
         t ? t : declare(boolType(), "", false), false);
    if (done_)
      return false;
  } else if (hasBody && callee == fn_ && !measureOf(fn_)) {
    skipped(ObligationKind::decreases, call, "the recursion terminates",
            cat("'", call.getCallee().str(), "' has no 'decreases' measure"));
  }
  if (hasBody && callee == fn_)
    if (auto m = measureOf(fn_)) {
      // Recursion terminates when each recursive call makes the measure
      // smaller, and it never goes below zero.
      Value now = term(m->getMeasure());
      Value next = demand(m->getMeasure(), pre);
      goal(ObligationKind::decreases, call,
           cat("the measure of '", call.getCallee().str(), "' decreases"),
           decreasesTerm(now, next), false);
      if (done_)
        return false;
    }
  // Mutual recursion: the callee may call back into this function,
  // so its contract can be assumed here only if the cycle ends. It does
  // when every function in the cycle has a measure and each call within
  // the cycle lands on a smaller one: the callee's measure at the
  // arguments is below this function's at entry, and not negative.
  if (hasBody && callee != fn_ && sameRecursiveGroup(fn_, callee)) {
    auto mine = measureOf(fn_), theirs = measureOf(callee);
    bool steps = false;
    callee.walk([&](GeneratorOp) { steps = true; });
    if (steps) {
      // The frame would hold a frame of its own.
      skipped(ObligationKind::decreases, call, "the recursion terminates",
              cat("the generator '", callee.getSymName().str(),
                  "' runs itself, which a generator cannot"));
    } else if (!mine || !theirs) {
      std::string missing =
          (!mine ? fn_.getSymName() : callee.getSymName()).str();
      skipped(ObligationKind::decreases, call, "the recursion terminates",
              cat("'", fn_.getSymName().str(), "' and '",
                  callee.getSymName().str(), "' call each other, and '",
                  missing, "' has no 'decreases' measure"));
    } else {
      Value now = term(mine->getMeasure());
      Value next = demand(theirs->getMeasure(), pre);
      goal(ObligationKind::decreases, call,
           cat("the measure of '", callee.getSymName().str(),
               "' at the call is below the measure of '",
               fn_.getSymName().str(), "'"),
           decreasesTerm(now, next), false);
      if (done_)
        return false;
    }
  }
  // What a call gives as public is the same in two runs that are told the
  // same: what the callee tells is, by the goal above.
  auto open =
      call->getAttrOfType<mlir::DenseBoolArrayAttr>("pia.public_results");
  auto isPublic = [&](Value r) {
    unsigned k = mlir::cast<mlir::OpResult>(r).getResultNumber();
    return open && k < open.size() && open[k];
  };
  for (Value r : call.getResults()) {
    // A buffer returned by value is a fresh array, with its length.
    if (mlir::isa<ArrayType, SliceType>(r.getType())) {
      Type sort = sortOf(r.getType());
      if (!sort)
        continue;
      arrays_[r] = declare(sort, "", false);
      if (isPublic(r))
        bothRuns_.insert(arrays_[r]);
      // A buffer lent as `out` holds nothing yet.
      if (callee && callee->hasAttr("pia.out_result"))
        outFresh_.insert(r);
      if (holdsSlices(r.getType()))
        innerLengths_[r] =
            callee && callee->hasAttr("pia.out_result")
                ? emptyLengths()
                : declare(mlir::smt::ArrayType::get(ctx_, bvType(), bvType()),
                          "", false);
      if (auto a = mlir::dyn_cast<ArrayType>(r.getType())) {
        lengths_[r] = bv(APInt(64, a.getLength()));
      } else if (Value of =
                     sharedLength(r, call.getResults(),
                                  callee ? callee->getAttr("pia.result_lengths")
                                         : nullptr)) {
        // The field buffers of a slice of records have one length (#2001).
        lengths_[r] = of;
      } else {
        Value len = declare(bvType(), "", false);
        assertTerm(inRange(len, indexRange()));
        lengths_[r] = len;
        bothRuns_.insert(len);
      }
      walkFacedView(call, r);
      continue;
    }
    if (auto v = havocFor(r)) {
      env_[r] = *v;
      if (isPublic(r))
        bothRuns_.insert(*v);
    }
  }
  // A theory's abstract function is uninterpreted; a record result is
  // one function per field (#1393).
  if (isAbstract(callee) && call.getNumResults() > 0) {
    llvm::SmallVector<Value> args;
    for (Value a : call.getOperands()) {
      if (mlir::isa<ArrayType, SliceType>(a.getType())) {
        args.push_back(calleeArray(a));
        args.push_back(lengths_.lookup(a));
        if (holdsSlices(a.getType()))
          args.push_back(calleeInner(a));
      } else {
        args.push_back(term(a));
      }
    }
    for (unsigned k = 0; k < call.getNumResults(); ++k) {
      Value res = call.getResult(k);
      abstractResult(
          callee, args, k,
          {env_.lookup(res), arrays_.lookup(res), lengths_.lookup(res)},
          [&](Value fact) { assume(fact); });
    }
  }
  // A spec function's result is its definition applied to the arguments,
  // and so is a pure function's, so a call in code and one in a contract
  // agree.
  if (hasBody &&
      (isSpecFunction(callee) || definesValue(callee) || contractOnly(callee) ||
       (inContract && definesFields(callee) && ensurePureSpecFun(callee)))) {
    for (unsigned k = 0; k < call.getNumResults(); ++k) {
      Demand args = pre;
      Value app = specCall(callee, k, args);
      Value r = env_.lookup(call.getResult(k));
      // A fixed array result is its fresh array (ADR 0088, section 5).
      if (mlir::isa<ArrayType>(call.getResult(k).getType()))
        r = arrays_.lookup(call.getResult(k));
      // Under `if`s that yield values only, on every path: the result is
      // a fresh value only code on the call's path reads, and the
      // application has its range everywhere. Guarded, a goal that adds
      // up calls under `if`s would split cases over every guard before
      // it saw that two such sums are the same terms. Under a statement
      // `if` or a loop it stays guarded, as the branch's other facts are.
      // So it does where an argument may be outside its type and the
      // application is the callee's body, a term with no range of its
      // own (#1843).
      if (app && r && app.getType() == r.getType()) {
        Value same = eq(r, app);
        bool body = !isSpecFunction(callee) && !contractOnly(callee);
        if (body && !pre.computed.empty())
          assume(factGuard ? implies(factGuard, same) : same);
        else if (statementGuards_ == 0)
          assertTerm(same);
        else
          assume(same);
        // A goal on the result may show what one on the application may.
        if (Value g = goalVersion_.lookup(app))
          setGoalVersion(r, orShown(r, andOf(same, g)));
        if (unshown_.contains(app))
          unshown_.insert(r);
      }
    }
  } else if (hasBody && !call->hasAttr("pia.unsafe") &&
             isPureFunction(callee)) {
    llvm::SmallVector<Value> results;
    for (Value r : call.getResults())
      results.push_back(env_.lookup(r));
    bindPureCall(callee, pre, results, factGuard);
  }
  for (unsigned i = 0; i < call.getNumOperands(); ++i) {
    Value actual = call.getOperand(i), root = rootOf(actual);
    // What a call writes but hands back no value for is forgotten, here and in
    // each buffer that the one chosen may be (#2180).
    if (callWrites(call, i) && chosen_.contains(root) && !onlyLends(call, i))
      refuseChosenWrite(call);
    if (!callWrites(call, i) || !arrays_.count(root))
      continue;
    Value before = arrays_[root];
    Value off = views_.lookup(actual), len = lengths_.lookup(actual);
    keepAliases_ = !aliasOf_.empty() && !callStores(call, i);
    if (actual != root && off && len)
      forgetRange(root, off, len);
    else
      havocArray(root);
    keepAliases_ = false;
    // A spec function with a footprint keeps its value across the call
    // where the callee's ensures keep the footprint's cells.
    Derived d;
    d.old = before;
    d.byCall = true;
    derived_[arrays_[root]] = d;
  }
  noteReturned(call, callee);
  if (!hasBody)
    return true;
  Demand post = pre;
  post.memo.clear();
  post.oldArrays = pre.arrays;
  post.oldInner = pre.inner;
  // The faces the precondition read are memory before the call: after
  // it, a face is the walk's again.
  llvm::SmallVector<Value> stale;
  for (auto &[k, arr] : post.arrays)
    if (faces_.count(k))
      stale.push_back(k);
  for (Value k : stale)
    post.arrays.erase(k);
  mlir::Block &entry = callee.getBody().front();
  for (unsigned i = 0; i < call.getNumOperands(); ++i)
    if (mlir::isa<ArrayType, SliceType>(call.getOperand(i).getType())) {
      post.arrays[entry.getArgument(i)] = calleeArray(call.getOperand(i));
      if (holdsSlices(call.getOperand(i).getType())) {
        if (Value lens = calleeInner(call.getOperand(i)))
          post.inner[entry.getArgument(i)] = lens;
      } else if (testsMoved(callee, i)) {
        if (Value held = calleeHeld(call.getOperand(i)))
          post.inner[entry.getArgument(i)] = held;
      }
    }
  // The values the callee returns, each with the call's first result that
  // is it: one returned twice, as `{ b = n; c = n }` returns `n`, makes
  // two results that are equal (#1747).
  llvm::DenseMap<Value, Value> returned;
  callee.walk([&](mlir::func::ReturnOp ret) {
    for (auto [formal, actual] :
         llvm::zip(ret.getOperands(), call.getResults())) {
      if (Value first = returned.lookup(formal)) {
        sameResult(first, actual);
        continue;
      }
      if (mlir::isa<ArrayType, SliceType>(formal.getType())) {
        // A buffer parameter returned as it is: the result is the
        // argument's array. Otherwise the callee's `result` is the
        // fresh array.
        auto arg = mlir::dyn_cast<mlir::BlockArgument>(formal);
        if (arg && arg.getOwner() == &entry && post.arrays.lookup(formal)) {
          arrays_[actual] = post.arrays.lookup(formal);
          if (Value len = lengths_.lookup(call.getOperand(arg.getArgNumber())))
            lengths_[actual] = len;
          if (Value lens = post.inner.lookup(formal))
            innerLengths_[actual] = lens;
          if (Value at = post.place.lookup(formal))
            assume(eq(startOf(actual, views_), at));
        } else {
          if (where)
            post.place[formal] = startOf(actual, views_);
          post.arrays[formal] = arrays_.lookup(actual);
          post.lengths[formal] = lengths_.lookup(actual);
          if (Value lens = innerLengths_.lookup(actual))
            post.inner[formal] = lens;
          else if (!holdsSlices(actual.getType()) && testsAnySlot(callee))
            // Its slot states are fresh, as its contents are, and the
            // callee's postconditions say what they are: a fresh
            // lease's slots moved out (#1141).
            post.inner[formal] = heldOf(actual);
          returned[formal] = actual;
          // Known, so the callee's body is not encoded for it: `result`
          // is the call's array, not what the body built. Buffers are
          // not terms, so the term is a placeholder.
          post.values[formal] = bv(0);
        }
        continue;
      }
      Value result = env_.lookup(actual);
      // A parameter returned as it is already stands for the argument,
      // which the result then equals.
      if (auto known = pre.values.find(formal); known != pre.values.end()) {
        if (result && known->second) {
          Value same = eq(result, known->second);
          assume(factGuard ? implies(factGuard, same) : same);
        }
        continue;
      }
      returned[formal] = actual;
      post.values[formal] = result;
    }
  });
  bool assumed = false;
  callee.walk([&](contract::EnsuresOp e) {
    if (Value p = demand(e.getPredicate(), post)) {
      labelPremise(assume(factGuard ? implies(factGuard, p) : p),
                   cat("contract ", callee.getSymName().str()));
      assumed = true;
    }
  });
  // What the query rests on beyond the function's own code (ADR 0098):
  // a callee's contract is as good as the callee's proof.
  if (assumed && !llvm::is_contained(sentContracts_, callee.getSymName()))
    sentContracts_.push_back(callee.getSymName().str());
  return true;
}

// The goal that a call tells no more of this function's secrets than its own
// `tells` clauses say (ADR 0104, section 2).
bool Encoder::tellsNoMore(mlir::func::CallOp call, mlir::func::FuncOp callee,
                          Demand &pre) {
  std::vector<Told> told;
  for (auto t : callee.getBody().front().getOps<contract::TellsOp>()) {
    if (t->hasAttr("pia.each")) {
      // `[e for i < n]`: a buffer whose elements are what the clause says.
      Value all = t.getValues()[0];
      Type sort = sortOf(all.getType());
      Value count = demand(t.getValues()[1], pre);
      if (!sort || !count) {
        told.push_back({Value(), Value(), {}});
        continue;
      }
      pre.arrays[all] = declare(sort, "", false);
      pre.lengths[all] = count;
      if (Value says = demand(t.getValues()[2], pre))
        assume(says);
      told.push_back({pre.arrays[all], count, {}});
      continue;
    }
    for (Value v : t.getValues()) {
      if (mlir::isa<ArrayType, SliceType>(v.getType()))
        told.push_back({pre.arrays.lookup(v), pre.lengths.lookup(v), {}});
      else
        told.push_back({demand(v, pre), Value(), {}});
    }
  }
  if (told.empty())
    return true;
  const std::string name = shownCallee(call.getCallee());
  const bool says = !fn_.getBody().front().getOps<contract::TellsOp>().empty();
  toldGoal(call,
           says ? cat("'", name, "' tells no more than this function's 'tells'")
                : cat("what '", name,
                      "' tells is the same whatever the secrets are, as this "
                      "function has no 'tells'"),
           std::move(told));
  return !done_;
}

// The operand a call result is the new value of, for a slice in an
// `inout` argument, or null. The results for `inout` parameters come
// after the function's own, in the parameters' order.
Value Encoder::threadedFrom(mlir::func::CallOp call, unsigned result) {
  mlir::func::FuncOp callee = calleeOf(call);
  if (!callee)
    return {};
  unsigned after = call.getNumResults() - result;
  for (unsigned k = call.getNumOperands(); k-- > 0;)
    if (callee.getArgAttr(k, "pia.threaded") && --after == 0)
      return call.getOperand(k).getType() == call.getResult(result).getType()
                 ? call.getOperand(k)
                 : Value();
  return {};
}

// The buffer that `v` is the new value of, through the calls, loops and `if`s
// that each gave it back; `v` itself where there is none, or where an `if`
// chose between two.
Value Encoder::threadedOrigin(Value v) {
  while (auto r = mlir::dyn_cast<mlir::OpResult>(v)) {
    const unsigned i = r.getResultNumber();
    Value from;
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(r.getOwner())) {
      from = threadedFrom(call, i);
    } else if (auto ifOp = mlir::dyn_cast<mlir::scf::IfOp>(r.getOwner())) {
      if (ifOp.getElseRegion().empty())
        break;
      Value t = threadedOrigin(ifOp.thenYield().getOperand(i));
      if (t == threadedOrigin(ifOp.elseYield().getOperand(i)))
        from = t;
    } else if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(r.getOwner())) {
      if (threadedOrigin(loop.getYieldedValues()[i]) ==
          loop.getRegionIterArg(i))
        from = loop.getInitArgs()[i];
    } else if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(r.getOwner())) {
      // What leaves the loop is what its condition passes on, and the body
      // gives that back to the next test.
      Value out = threadedOrigin(loop.getConditionOp().getArgs()[i]);
      auto arg = mlir::dyn_cast<mlir::BlockArgument>(out);
      if (arg && arg.getOwner() == loop.getBeforeBody()) {
        const unsigned k = arg.getArgNumber();
        auto back = mlir::dyn_cast<mlir::BlockArgument>(
            threadedOrigin(loop.getYieldOp().getOperand(k)));
        if (back && back.getOwner() == loop.getAfterBody() &&
            threadedOrigin(
                loop.getConditionOp().getArgs()[back.getArgNumber()]) == arg)
          from = loop.getInits()[k];
      }
    }
    if (!from)
      break;
    v = from;
  }
  return v;
}

// Records that a slice of an `inout` argument may be, after the call, the
// one it was before. A slice lent from another argument is kept apart
// from it by the loan's own rules (HavocOthersOp).
void Encoder::noteReturned(mlir::func::CallOp call, mlir::func::FuncOp callee) {
  for (auto [i, r] : llvm::enumerate(call.getResults())) {
    if (!mlir::isa<SliceType>(r.getType()))
      continue;
    aliasOf_.erase(r);
    Value from = threadedFrom(call, i);
    if (!from)
      continue;
    bool same = false;
    if (!callee.isExternal())
      if (auto ret = mlir::dyn_cast<mlir::func::ReturnOp>(
              callee.getBody().front().getTerminator()))
        if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(ret.getOperand(i)))
          same = call.getOperand(arg.getArgNumber()) == from;
    noteAlias(r, same ? boolConst(true) : Value(), from, /*exact=*/same, call);
  }
}

// Two results of a call that are one value the callee returned: equal
// terms, or buffers with the same contents.
void Encoder::sameResult(Value first, Value second) {
  if (!mlir::isa<ArrayType, SliceType>(first.getType())) {
    Value a = env_.lookup(first), b = env_.lookup(second);
    if (a && b)
      assume(eq(b, a));
    return;
  }
  if (Value arr = arrays_.lookup(first))
    arrays_[second] = arr;
  if (Value len = lengths_.lookup(first))
    lengths_[second] = len;
  if (Value inner = innerLengths_.lookup(first))
    innerLengths_[second] = inner;
}

// Whether a postcondition of `f` reads a buffer's elements, or calls
// something that might: only then does the memory a call to it sees
// matter to what the walk assumed of its result.
bool Encoder::ensuresReadMemory(mlir::func::FuncOp f) {
  if (!f || f.isExternal())
    return true;
  auto [it, fresh] = ensuresReadMemory_.try_emplace(f.getOperation(), false);
  if (!fresh)
    return it->second;
  bool reads = false;
  llvm::SmallPtrSet<Operation *, 16> seen;
  std::function<void(Value)> visit = [&](Value v) {
    Operation *def = v.getDefiningOp();
    if (!def || reads || !seen.insert(def).second)
      return;
    if (mlir::isa<LoadOp, mlir::func::CallOp>(def) || def->getNumRegions()) {
      reads = true;
      return;
    }
    for (Value o : def->getOperands())
      visit(o);
  };
  f.walk([&](contract::EnsuresOp e) { visit(e.getPredicate()); });
  ensuresReadMemory_[f.getOperation()] = reads;
  return reads;
}

mlir::func::FuncOp Encoder::funcNamed(mlir::StringAttr name) {
  if (auto f = scan_.function(name))
    return f;
  // Not in the scan's index, which was made before this query: look in
  // the module itself, once per name.
  if (auto hit = callees_.find(name); hit != callees_.end())
    return hit->second;
  auto f = module_.lookupSymbol<mlir::func::FuncOp>(name);
  callees_[name] = f;
  return f;
}

// A named cost `cost of g` (ADR 0128, rung A) is opaque in a function
// whose own bound names it, which reasons by the name alone; elsewhere
// its definition, g's bound, is a fact.
bool Encoder::namesCost(mlir::func::FuncOp callee) {
  if (!fn_ || !callee->hasAttr("pia.cost_name"))
    return false;
  auto names = fn_->getAttrOfType<mlir::ArrayAttr>("pia.names_cost");
  return names && llvm::is_contained(names, callee.getSymNameAttr());
}

bool Encoder::hasSpecDecl(mlir::func::FuncOp f) {
  return isSpecFunction(f) || isAbstract(f) || definesValue(f) ||
         contractOnly(f);
}

// Side-effect-free check matching sortOf(), so checking purity does not
// record unused sorts or datatypes in the query.
bool Encoder::canEncodeType(Type t) {
  if (mlir::isa<IntType, mlir::IndexType, UnboundedIntType, RealType, SortType,
                NamesType, RecType, mlir::FloatType, mlir::FunctionType>(t) ||
      t.isInteger(1))
    return true;
  if (auto r = mlir::dyn_cast<RecordType>(t))
    return r.getFieldTypes().empty();
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return canEncodeType(a.getElementType());
  if (auto s = mlir::dyn_cast<SliceType>(t))
    return canEncodeType(s.getElementType());
  return false;
}

// An ordinary function in this module that takes no mutable, atomic or
// dynamic parameters, returns no buffers, and transitively performs no
// atomic, foreign, unsafe, address or imported side-effecting operations, nor
// calls code it cannot see through a reference or a box, is
// deterministic: repeated calls on equal arguments return equal values
// (#375).
bool Encoder::isPureFunction(mlir::func::FuncOp f) {
  if (!f || f.isExternal() || f->hasAttr(PiaDialect::getLemmaAttrName()) ||
      f->hasAttr(PiaDialect::getImportAttrName()) || f->hasAttr("pia.extern") ||
      f->hasAttr("pia.proxy") || f->hasAttr("pia.generic_eq") ||
      f->hasAttr("pia.out_result") || f.getNumResults() == 0)
    return false;
  if (f->hasAttr("pia.generic_proof") &&
      !(fn_ && fn_->hasAttr("pia.generic_proof")))
    return false;
  if (auto m = f->getAttrOfType<mlir::StringAttr>("pia.model")) {
    auto here = fn_->getAttrOfType<mlir::StringAttr>("pia.model");
    if (!here)
      here = fn_->getAttrOfType<mlir::StringAttr>("pia.target");
    if (!here || here != m)
      return false;
  }
  for (Type r : f.getFunctionType().getResults())
    if (mlir::isa<ArrayType, SliceType>(r) || !canEncodeType(r))
      return false;
  for (unsigned i = 0; i < f.getNumArguments(); ++i) {
    auto mods = f.getArgAttrOfType<mlir::StringAttr>(
        i, PiaDialect::getModifiersAttrName());
    if (mods && (sema::hasModifier(mods.getValue(), "out") ||
                 sema::hasModifier(mods.getValue(), "inout") ||
                 sema::hasModifier(mods.getValue(), "mutable")))
      return false;
    if (f.getArgAttr(i, "pia.may_write"))
      return false;
    if (!canEncodeType(f.getFunctionType().getInput(i)))
      return false;
  }
  if (auto it = pureFunction_.find(f.getOperation()); it != pureFunction_.end())
    return it->second;
  llvm::SmallVector<mlir::func::FuncOp> worklist{f};
  llvm::DenseSet<Operation *> visited;
  visited.insert(f.getOperation());
  bool ok = true;
  while (!worklist.empty() && ok) {
    mlir::func::FuncOp cur = worklist.pop_back_val();
    bool curTerminates =
        measureOf(cur).has_value() ||
        llvm::any_of(cur.getFunctionType().getInputs(),
                     [](Type t) { return mlir::isa<RecType>(t); });
    cur.walk([&](Operation *op) {
      if (!ok)
        return;
      if (mayVary(op) || mlir::isa<ForeignOp, ViewOp, LoanOp, ShareOp,
                                   ArbitraryOp, AddressOp, AtAddressOp>(op)) {
        ok = false;
        return;
      }
      if (auto w = mlir::dyn_cast<mlir::scf::WhileOp>(op)) {
        bool hasMeasure = false;
        w.walk([&](contract::DecreasesOp) { hasMeasure = true; });
        if (!hasMeasure)
          ok = false;
        return;
      }
      auto c = mlir::dyn_cast<mlir::func::CallOp>(op);
      if (!c)
        return;
      if (c->hasAttr("pia.unsafe")) {
        ok = false;
        return;
      }
      mlir::func::FuncOp callee = calleeOf(c);
      if (!callee) {
        ok = false;
        return;
      }
      if (callee == cur) {
        if (!curTerminates)
          ok = false;
        return;
      }
      // An imported lemma or spec function (`pia.import_ghost`) has no
      // effect either, but its caller stays out: a pure function's calls
      // become applications of a function over all their arguments, and
      // over a record of buffers that costs far more than the facts it
      // adds (#1223). A loop condition that calls one is walked again
      // after the loop instead (stepWhile, #1201).
      if (callee->hasAttr(PiaDialect::getLemmaAttrName()) ||
          callee->hasAttr("pia.generic_eq") || isSpecFunction(callee) ||
          isAbstract(callee) || contractOnly(callee))
        return;
      if (callee.isExternal() || callee->hasAttr("pia.extern") ||
          callee->hasAttr("pia.proxy") ||
          callee->hasAttr(PiaDialect::getImportAttrName())) {
        ok = false;
        return;
      }
      if (visited.insert(callee.getOperation()).second)
        worklist.push_back(callee);
    });
  }
  pureFunction_[f.getOperation()] = ok;
  return ok;
}

bool Encoder::flatSpecArgs(mlir::func::FuncOp callee, const Demand &args,
                           llvm::SmallVectorImpl<Value> &flat) {
  mlir::Block &entry = callee.getBody().front();
  for (mlir::BlockArgument a : entry.getArguments()) {
    if (mlir::isa<ArrayType, SliceType>(a.getType())) {
      Value arr = args.arrays.lookup(a), len = args.lengths.lookup(a);
      if (!arr || !len)
        return false;
      flat.append({arr, len});
      // A buffer of slices: its elements' lengths too (ADR 0048), so
      // calls with different ones are different applications.
      if (holdsSlices(a.getType())) {
        Value lens = args.inner.lookup(a);
        if (!lens)
          return false;
        flat.push_back(lens);
      } else if (testsMoved(callee, a.getArgNumber())) {
        // A buffer whose slots it tests: their states too, so a call
        // after a slot is moved out of is another application.
        Value held = args.inner.lookup(a);
        if (!held)
          return false;
        flat.push_back(held);
      }
      continue;
    }
    Value v = args.values.lookup(a);
    if (!v)
      return false;
    flat.push_back(v);
  }
  return true;
}

Value Encoder::applySpecFun(mlir::func::FuncOp callee, unsigned k,
                            llvm::ArrayRef<Value> flat) {
  llvm::SmallVector<Value> *funs = specFunsOf(callee);
  if (!funs || k >= funs->size())
    return Value();
  Type rt = callee.getFunctionType().getResult(k);
  Value fun = (*funs)[k];
  return flat.empty() ? fun
                      : create<mlir::smt::ApplyFuncOp>(sortOf(rt), fun,
                                                       mlir::ValueRange(flat));
}

// Lazily declares one uninterpreted function per result for a pure function
// and promotes its recorded first call, so single calls add no SMT overhead
// (#375).
bool Encoder::ensurePureSpecFun(mlir::func::FuncOp callee) {
  if (specFunsOf(callee))
    return true;
  if (!isPureFunction(callee))
    return false;
  {
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToStart(solverBlock_);
    llvm::SmallVector<Type> domain;
    for (auto [i, t] : llvm::enumerate(callee.getFunctionType().getInputs())) {
      Type sort = sortOf(t);
      if (!sort)
        return false;
      domain.push_back(sort);
      if (mlir::isa<ArrayType, SliceType>(t))
        domain.push_back(bvType());
      if (holdsSlices(t) ||
          (mlir::isa<ArrayType, SliceType>(t) && testsMoved(callee, i)))
        domain.push_back(mlir::smt::ArrayType::get(ctx_, bvType(), bvType()));
    }
    llvm::SmallVector<Value> funs;
    for (Type r : callee.getFunctionType().getResults()) {
      Type sort = sortOf(r);
      if (!sort)
        return false;
      Type ft = domain.empty()
                    ? sort
                    : mlir::smt::SMTFuncType::get(ctx_, domain, sort);
      funs.push_back(declareSpec(callee, funs.size(), ft));
    }
    if (funs.empty())
      return false;
    specFuns_[callee.getOperation()] = std::move(funs);
  }
  if (auto it = firstPureCall_.find(callee.getOperation());
      it != firstPureCall_.end()) {
    FirstPureCall first = std::move(it->second);
    firstPureCall_.erase(it);
    OpBuilder::InsertionGuard guard(b_);
    if (first.after)
      b_.setInsertionPointAfter(first.after);
    else
      b_.setInsertionPointToEnd(solverBlock_);
    llvm::SaveAndRestore<Operation *> at(step_, first.step);
    emitPureCallEqs(callee, first.args, first.results, first.pc);
  }
  return true;
}

void Encoder::emitPureCallEqs(mlir::func::FuncOp callee, const Demand &args,
                              llvm::ArrayRef<Value> results,
                              llvm::ArrayRef<Value> pc) {
  llvm::SmallVector<Value> flat;
  if (!flatSpecArgs(callee, args, flat))
    return;
  Value cond;
  if (!pc.empty()) {
    cond = pc[0];
    for (size_t i = 1; i < pc.size(); ++i)
      cond = andOf(cond, pc[i]);
  }
  for (unsigned k = 0; k < results.size(); ++k) {
    if (!results[k])
      continue;
    Value app = applySpecFun(callee, k, flat);
    if (!app)
      continue;
    Value fact = eq(results[k], app);
    assertTerm(cond ? implies(cond, fact) : fact);
  }
}

void Encoder::bindPureCall(mlir::func::FuncOp callee, const Demand &args,
                           llvm::ArrayRef<Value> results, Value guard) {
  llvm::SmallVector<Value> pc(pc_.begin(), pc_.end());
  if (guard)
    pc.push_back(guard);
  if (specFunsOf(callee)) {
    emitPureCallEqs(callee, args, results, pc);
    return;
  }
  if (!firstPureCall_.count(callee.getOperation())) {
    FirstPureCall first;
    first.args = args;
    first.results.assign(results.begin(), results.end());
    first.pc = std::move(pc);
    first.after = solverBlock_->empty() ? nullptr : &solverBlock_->back();
    first.step = step_;
    firstPureCall_[callee.getOperation()] = std::move(first);
    return;
  }
  if (!ensurePureSpecFun(callee))
    return;
  emitPureCallEqs(callee, args, results, pc);
}

// An ordinary function whose body is a definition: a scalar result, or a
// record of them, scalar parameters, and a body of arithmetic, comparisons and
// pure `if`s, with no call, loop, buffer or abort. It always returns, with
// exactly the value its body computes, so a call to it in a contract may
// be unfolded like a spec function's (guarded, as one is, by its
// precondition). This is what lets a generic's contract, such as
// `ensures result = (if less b a then b else a)`, mean something at its
// callers once `less` is a concrete function.
bool Encoder::definesValue(mlir::func::FuncOp f) {
  // An imported function's body is only its contract (contractOnly).
  if (!f || f.isExternal() || isSpecFunction(f) || isAbstract(f) ||
      f->hasAttr("pia.lemma") || f.getNumResults() != 1 ||
      f->hasAttr(PiaDialect::getImportAttrName()))
    return false;
  auto scalar = [](Type t) { return mlir::isa<IntType>(t) || t.isInteger(1); };
  if (!scalar(f.getFunctionType().getResult(0))) {
    // A spec-only result, such as an allocator's `held m : Alloc.heap`
    // (ADR 0041), read from a record whose other fields may be buffers.
    if (!mlir::isa<UnboundedIntType, RealType, SortType, NamesType>(
            f.getFunctionType().getResult(0)))
      return false;
    return projectsValue(f);
  }
  for (auto [i, t] : llvm::enumerate(f.getFunctionType().getInputs()))
    if (!scalar(t) && !mlir::isa<mlir::FloatType>(t) &&
        !(i == 0 && closureParam(f, t)))
      return false;
  return pureScalar(f, definesValue_, &scan_.functions);
}

// The same for a function that returns a record of scalars, one result per
// field (#2276). Only a contract's call of one is unfolded: code's is known by
// the function's contract, and is the same application as the contract's.
// Unfolded in code too, the default points of a JSON reader's dead branch took
// its proof from two seconds to all the memory there was.
bool Encoder::definesFields(mlir::func::FuncOp f) {
  return f && f.getNumResults() > 1 && returnsScalars(f) && isPureFunction(f) &&
         pureScalar(f, definesValue_, &scan_.functions);
}

// A function with a spec-only result whose body only computes on its
// parameters, without a call, a loop, an abort or a memory access, as
// `held (m : bump) : Alloc.heap = m.h` does.
bool Encoder::projectsValue(mlir::func::FuncOp f) {
  for (Type t : f.getFunctionType().getInputs())
    if (!mlir::isa<IntType, UnboundedIntType, RealType, SortType, NamesType,
                   ArrayType, SliceType>(t) &&
        !t.isInteger(1))
      return false;
  bool ok = true;
  f.walk([&](Operation *op) {
    if (mlir::isa<mlir::func::CallOp, mlir::scf::ForOp, mlir::scf::WhileOp,
                  AbortOp, LoadOp, StoreOp>(op) ||
        mayVary(op))
      ok = false;
    for (Type t : op->getResultTypes())
      if (mlir::isa<ArrayType, SliceType>(t))
        ok = false;
  });
  return ok;
}

// `f a` for an abstract `f`: the uninterpreted function applied, with
// its result type's range, and nothing else. A record result is
// scalarized into one result per field, each its own function of the
// arguments, so two calls with the same arguments return the same
// record (#1393).
Value Encoder::abstractCall(mlir::func::FuncOp callee,
                            llvm::ArrayRef<Value> args, unsigned k) {
  llvm::SmallVector<Value> *funs = specFunsOf(callee);
  if (!funs || k >= callee.getNumResults() || k >= funs->size())
    return Value();
  for (Value a : args)
    if (!a)
      return Value();
  noteTheoryUse(callee);
  Type rt = callee.getFunctionType().getResult(k);
  Value fun = (*funs)[k];
  Value app = args.empty() ? fun
                           : create<mlir::smt::ApplyFuncOp>(
                                 sortOf(rt), fun, mlir::ValueRange(args));
  if (auto it2 = mlir::dyn_cast<IntType>(rt))
    define(inRange(app, it2));
  // In an `@target(m)` function, a constant of the theory m models is
  // m's value (ADR 0049): the function is compiled only for m's target.
  if (args.empty())
    if (auto def = targetConstant(callee)) {
      Demand none;
      if (Value v = specCall(def, k, none))
        define(eq(app, v));
    }
  return app;
}

// What a constant of a theory is in the model that this function is compiled
// for, or none.
mlir::func::FuncOp Encoder::targetConstant(mlir::func::FuncOp constant) {
  std::string m = targetModelOf(constant);
  if (m.empty())
    return {};
  llvm::StringRef name = constant.getSymName();
  return module_.lookupSymbol<mlir::func::FuncOp>(
      m + name.drop_front(theoryOf(constant).size()).str());
}

// Says what a call of an abstract function gives for result k, a new value:
// what the function is at the arguments.
void Encoder::abstractResult(mlir::func::FuncOp callee,
                             llvm::ArrayRef<Value> args, unsigned k,
                             const Result &made,
                             llvm::function_ref<void(Value)> say) {
  // A fixed array in a record stays the fresh buffer it is.
  if (callee.getNumResults() > 1 &&
      mlir::isa<ArrayType>(callee.getFunctionType().getResult(k)))
    return;
  Value app = abstractCall(callee, args, k);
  if (app && made.value && app.getType() == made.value.getType())
    say(eq(made.value, app));
  // A slice is its fresh contents and length, each the function's.
  if (Value len = abstractLen(callee, args, k)) {
    if (app && made.array && app.getType() == made.array.getType())
      say(eq(made.array, app));
    if (made.length)
      say(eq(made.length, len));
  }
}

// The length of the slice that is `f a`'s result k, for an abstract `f`,
// or null for any other: like its contents, a function of the arguments.
Value Encoder::abstractLen(mlir::func::FuncOp callee,
                           llvm::ArrayRef<Value> args, unsigned k) {
  if (!specFunsOf(callee))
    return Value();
  Value fun = abstractLens_.lookup({callee.getOperation(), k});
  if (!fun)
    return Value();
  for (Value a : args)
    if (!a)
      return Value();
  Value app = args.empty() ? fun
                           : create<mlir::smt::ApplyFuncOp>(
                                 bvType(), fun, mlir::ValueRange(args));
  define(inRange(app, indexRange()));
  return app;
}

// The model of `callee`'s theory that this `@target` function is
// compiled for, or "" outside one. A model's witness copy of a lemma or
// spec function (ADR 0036) stands in that model too: the contracts of
// the ordinary functions it calls still name the theory's constants,
// and a counterexample there must give them the model's values, or it
// is no counterexample to the program (#974).
std::string Encoder::targetModelOf(mlir::func::FuncOp callee) {
  if (!fn_)
    return "";
  auto target = fn_->getAttrOfType<mlir::StringAttr>("pia.target");
  if (!target)
    target = fn_->getAttrOfType<mlir::StringAttr>("pia.model");
  auto modelled = callee->getAttrOfType<mlir::StringAttr>("pia.modelled");
  if (!target || !modelled || target != modelled)
    return "";
  return target.getValue().str();
}

} // namespace pia::verify
