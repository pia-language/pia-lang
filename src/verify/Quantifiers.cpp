// Encoder's methods for quantifiers and axioms.
#include "verify/Encoder.h"

namespace pia::verify {

// The buffer that an `if` of a contract or a spec function's body yields as
// result `i`: the contents and the length of the taken branch's, which reads
// and calls find, with a placeholder value. Null when either is unknown.
Value Encoder::chosenBuffer(mlir::scf::IfOp ifOp, unsigned i, Value c,
                            Demand &d) {
  // Code's own `if` may have been written through since, as only the walk
  // knows.
  Value v = ifOp.getResult(i);
  if (!ifOp->hasAttr("pia.in_contract"))
    return d.arrays.count(v) ? bv(0) : Value();
  Value from[] = {ifOp.thenYield().getOperand(i),
                  ifOp.elseYield().getOperand(i)};
  Value arr[2], len[2], inner[2];
  for (int k : {0, 1}) {
    std::tie(arr[k], len[k]) = bufferArg(from[k], d);
    if (!arr[k] || !len[k])
      return Value();
    inner[k] = innerArg(from[k], d, len[k]);
  }
  if (arr[0].getType() != arr[1].getType())
    return Value();
  // The lengths of a buffer of slices' elements, or which slots of one of
  // linear elements are full: of both branches or of neither.
  if (bool(inner[0]) != bool(inner[1]) ||
      (!inner[0] && holdsSlices(v.getType())))
    return Value();
  d.arrays[v] = ite(c, arr[0], arr[1]);
  d.lengths[v] = ite(c, len[0], len[1]);
  if (inner[0])
    d.inner[v] = ite(c, inner[0], inner[1]);
  // One whose length a contract computed may have one outside its type.
  for (Value b : from) {
    while (auto o = b.getDefiningOp<contract::OldOp>())
      b = o.getValue();
    if (b.getDefiningOp<SliceOp>() || d.computed.contains(b))
      d.computed.insert(v);
  }
  return bv(0); // a placeholder: buffers are not terms
}

Value Encoder::demand(Value v, Demand &d) {
  struct Scope {
    Demand *&cur, *prev;
    ~Scope() { cur = prev; }
  } scope{cur_, cur_};
  cur_ = &d;
  if (Value t = d.values.lookup(v))
    return t;
  if (Value t = d.memo.lookup(v))
    return t;
  // A record with no fields has one value: the closure of a lambda that
  // captures nothing is the same whatever made it (ADR 0044).
  if (auto r = mlir::dyn_cast<RecordType>(v.getType()))
    if (r.getFieldTypes().empty() &&
        !(fn_ && fn_->hasAttr("pia.generic_proof"))) {
      std::string key = r.getName().str();
      auto it = unitValues_.find(key);
      if (it == unitValues_.end())
        it = unitValues_.emplace(key, declare(sortOf(r), "", false)).first;
      return it->second;
    }
  if (d.envOutside) {
    Operation *def = v.getDefiningOp();
    mlir::Region *r = v.getParentRegion();
    bool inside = def ? d.envOutside->isAncestor(def)
                      : d.envOutside->isProperAncestor(r->getParentOp()) ||
                            r->getParentOp() == d.envOutside;
    if (!inside)
      return env_.lookup(v);
  }
  Operation *op = v.getDefiningOp();
  if (!op)
    return d.envForBlockArgs ? env_.lookup(v) : Value();
  // The state that a wrapper binds is what it held then, not one more.
  if (mlir::isa<StateOp>(op))
    return env_.lookup(v);
  Value result;
  if (auto old = mlir::dyn_cast<contract::OldOp>(op);
      old && d.oldArrays && mlir::isa<ArrayType, SliceType>(v.getType()) &&
      old.getValue() == rootOf(old.getValue()) &&
      d.oldArrays->lookup(old.getValue())) {
    // `old xs` of a whole buffer: its memory before, which a load through
    // it reads, with its length, which a slice keeps. A record's slice
    // field is a parameter of its own once records are scalarized, so
    // `old g.st.slot` in a callee's `ensures` is one of these, at a call
    // as in the callee's own proof (#1304).
    Value inner = old.getValue();
    d.arrays[v] = d.oldArrays->lookup(inner);
    Value len = d.lengths.lookup(inner);
    if (!len)
      len = lengths_.lookup(inner);
    if (len)
      d.lengths[v] = len;
    if (holdsSlices(v.getType()))
      if (Value lens = d.oldInner ? d.oldInner->lookup(inner)
                                  : entryInner_.lookup(inner))
        d.inner[v] = lens;
    result = bv(0); // a placeholder: buffers are not terms
  } else if (auto old = mlir::dyn_cast<contract::OldOp>(op)) {
    Demand inner = d;
    inner.memo.clear();
    if (d.oldArrays) {
      inner.arrays = *d.oldArrays;
      inner.inner = d.oldInner ? *d.oldInner : entryInner_;
      inner.before = true;
    }
    result = demand(old.getValue(), inner);
    // `old xs.[i]` of a slice element: its contents and length, as the
    // load found them in the entry memory, are the old value's. They
    // were recorded in `inner`, a copy, so without this the old slice
    // had none, and each read of it became an unknown that did not
    // depend on i (#1500).
    if (result && mlir::isa<ArrayType, SliceType>(v.getType())) {
      Value in = old.getValue();
      if (Value arr = inner.arrays.lookup(in))
        d.arrays[v] = arr;
      if (Value len = inner.lengths.lookup(in))
        d.lengths[v] = len;
      if (Value lens = inner.inner.lookup(in))
        d.inner[v] = lens;
      if (Value off = inner.views.lookup(in))
        d.views[v] = off;
    }
  } else if (auto w = mlir::dyn_cast<contract::WritableOp>(op)) {
    result = writableTerm(w, /*stepped=*/false, d.oldArrays.has_value());
  } else if (mlir::isa<contract::ForallOp, contract::ExistsOp>(op)) {
    result = quantifier(op, d);
  } else if (auto ifOp = mlir::dyn_cast<mlir::scf::IfOp>(op)) {
    Value c = demand(ifOp.getCondition(), d);
    auto thenY = mlir::cast<mlir::scf::YieldOp>(
        ifOp.getThenRegion().front().getTerminator());
    auto elseY = mlir::cast<mlir::scf::YieldOp>(
        ifOp.getElseRegion().front().getTerminator());
    unsigned i = mlir::cast<mlir::OpResult>(v).getResultNumber();
    if (mlir::isa<ArrayType, SliceType>(v.getType())) {
      if (c)
        result = chosenBuffer(ifOp, i, c, d);
    } else {
      Value t = demand(thenY.getOperand(i), d);
      Value e = demand(elseY.getOperand(i), d);
      if (c && t && e)
        result = ite(c, t, e);
    }
  } else if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
             call && calleeOf(call) &&
             calleeOf(call)->hasAttr("pia.generic_eq")) {
    Value a = demand(call.getOperand(0), d), b = demand(call.getOperand(1), d);
    if (a && b)
      result = eq(a, b);
  } else if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
             call && isAbstract(calleeOf(call))) {
    // A buffer is its contents and its length, as the abstract
    // function's domain has it.
    llvm::SmallVector<Value> args;
    for (Value a : call.getOperands()) {
      if (mlir::isa<ArrayType, SliceType>(a.getType())) {
        auto [arr, len] = bufferArg(a, d);
        args.push_back(arr);
        args.push_back(len);
        if (holdsSlices(a.getType()))
          args.push_back(innerArg(a, d, len));
      } else {
        args.push_back(demand(a, d));
      }
    }
    unsigned k = mlir::cast<mlir::OpResult>(v).getResultNumber();
    if (call.getNumResults() == 1 || !mlir::isa<ArrayType>(v.getType()))
      result = abstractCall(calleeOf(call), args, k);
    // A slice result is a buffer: its contents and its length, which
    // later reads and `len` find, with a placeholder value (#1368).
    if (Value len = abstractLen(calleeOf(call), args, k);
        len && result && mlir::isa<mlir::smt::ArrayType>(result.getType())) {
      d.arrays[v] = result;
      d.lengths[v] = len;
      result = bv(0);
    }
  } else if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
             call &&
             (result = inlineFacedView(
                  call, mlir::cast<mlir::OpResult>(v).getResultNumber(), d))) {
  } else if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
             call && !call->hasAttr("pia.unsafe") &&
             (isSpecFunction(calleeOf(call)) || definesValue(calleeOf(call)) ||
              contractOnly(calleeOf(call)) ||
              (isPureFunction(calleeOf(call)) &&
               !steppedOldCall(call, v, d)))) {
    result = demandSpecCall(call,
                            mlir::cast<mlir::OpResult>(v).getResultNumber(), d);
    // A fixed array returned by a spec function (ADR 0088, section 5):
    // the call's term is the array, which indexing and later calls find
    // among the arrays; the value is a placeholder, as for any buffer.
    if (auto at = mlir::dyn_cast<ArrayType>(v.getType());
        result && at && mlir::isa<mlir::smt::ArrayType>(result.getType())) {
      d.arrays[v] = result;
      d.lengths[v] = bv(static_cast<int64_t>(at.getLength()));
      if (Value lens = innerOfCall_.lookup(result))
        d.inner[v] = lens;
      result = bv(0);
    }
  } else if (auto a = mlir::dyn_cast<ArrayOfOp>(op)) {
    llvm::SmallVector<Value> elements, lens;
    for (Value e : a.getElements()) {
      if (mlir::isa<ArrayType, SliceType>(e.getType())) {
        auto [arr, len] = bufferArg(e, d);
        elements.push_back(arr);
        lens.push_back(len);
      } else {
        elements.push_back(demand(e, d));
        lens.push_back(Value());
      }
    }
    if (computedArray(a, elements, lens, d.arrays, d.lengths, d.inner))
      result = bv(0); // a placeholder: buffers are not terms
  } else {
    llvm::SmallVector<Value> operands;
    for (Value o : op->getOperands())
      operands.push_back(demand(o, d));
    llvm::SmallVector<Value> results;
    if (semantics(op, operands, d.arrays, d.lengths, d.views, results,
                  &d.inner))
      result = results[mlir::cast<mlir::OpResult>(v).getResultNumber()];
  }
  // Under `old`, a call the walk has already stepped, with its contract
  // assumed, is that value: its operands are the entry values there too,
  // unless it reads a buffer, whose memory `old` reads from entry.
  if (!result)
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
      if (steppedOldCall(call, v, d))
        result = env_.lookup(v);
  if (!result)
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
      result =
          effectCall(call, mlir::cast<mlir::OpResult>(v).getResultNumber(), d);
  if (!result) {
    // A call or an op the verifier does not model: any value of its type,
    // or, inside a quantifier, of its type at each value of the bound
    // variables it reads.
    ++unknowns_;
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
        call && calleeOf(call) && isSpecFunction(calleeOf(call)))
      lostSpecCall_ = true;
    if (quantifierDepth_ > 0)
      result = boundUnknown(op, v, d);
    if (!result) {
      auto h = havoc(v.getType());
      if (!h)
        return Value();
      result = *h;
    }
  }
  // A call in a quantifier's body keeps its source text on its term, so
  // a counterexample to the quantifier can name its value (#1264).
  if (auto text = op->getAttrOfType<mlir::StringAttr>("pia.text"))
    if (Operation *t = result.getDefiningOp();
        t && quantifierDepth_ > 0 && t->getNumRegions() == 0 &&
        !t->hasTrait<mlir::OpTrait::ConstantLike>())
      t->setAttr("pia.text", text);
  d.memo[v] = result;
  return result;
}

// Whether every parameter that the precondition `r` reads is in
// `loaded` (#1504).
bool Encoder::readsOnly(contract::RequiresOp r, mlir::Block &entry,
                        const llvm::DenseSet<Value> &loaded) {
  llvm::SmallVector<Value> work{r.getPredicate()};
  llvm::SmallPtrSet<Operation *, 16> seen;
  bool any = false;
  while (!work.empty()) {
    Value v = work.pop_back_val();
    if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
      if (arg.getOwner() != &entry)
        continue;
      if (!loaded.contains(arg))
        return false;
      any = true;
      continue;
    }
    Operation *def = v.getDefiningOp();
    if (!def || !seen.insert(def).second)
      continue;
    for (Value o : def->getOperands())
      work.push_back(o);
  }
  return any;
}

// Whether every argument that the precondition `r` of the callee reads
// is an element loaded from a buffer, now or on entry (`old`): the
// values a record invariant may be assumed of (#1504).
bool Encoder::readsOnlyLoads(contract::RequiresOp r, mlir::func::CallOp call,
                             mlir::Block &entry,
                             llvm::SmallVectorImpl<LoadOp> *owned) {
  llvm::SmallVector<Value> work{r.getPredicate()};
  llvm::SmallPtrSet<Operation *, 16> seen;
  llvm::SmallPtrSet<Value, 4> seenArgs;
  bool any = false;
  while (!work.empty()) {
    Value v = work.pop_back_val();
    if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
      if (arg.getOwner() != &entry)
        continue;
      Value actual = call.getOperand(arg.getArgNumber());
      while (auto o = actual.getDefiningOp<contract::OldOp>())
        actual = o.getValue();
      auto load = actual.getDefiningOp<LoadOp>();
      if (!load)
        return false;
      if (owned && load->hasAttr("pia.owns") &&
          mlir::isa<SliceType>(load.getType()) && seenArgs.insert(arg).second)
        owned->push_back(load);
      any = true;
      continue;
    }
    Operation *def = v.getDefiningOp();
    if (!def || !seen.insert(def).second)
      continue;
    for (Value o : def->getOperands())
      work.push_back(o);
  }
  return any;
}

// An op the verifier does not model, inside a quantifier's body, whose
// operands read the bound variables: a fresh function of every bound
// variable in scope that it reads, so each instance has a value of its
// own (#1304). A fresh constant, declared outside, would say that every
// instance holds the one same value, which no contract promised: assumed
// at a call, a callee's `forall (h in ..). mask_at (old s) h = ...` then
// made every mask equal and proved false goals (#1287). The function's
// range holds at every argument, asserted once at the top of the query.
// An op that reads no bound variable gets no value here, and its havoc
// constant is sound, since it is one value.
Value Encoder::boundUnknown(Operation *op, Value v, Demand &d) {
  Type sort = sortOf(v.getType());
  if (!sort)
    return Value();
  // The bound variables the operands' terms read, through any nested
  // quantifier in them too. Buffers are left out: their contents are
  // arrays, not terms, and their placeholders read nothing.
  llvm::DenseSet<Value> read;
  llvm::SmallPtrSet<Operation *, 32> seen;
  llvm::SmallVector<Value> work;
  // A buffer operand reads the bound variables that pick it: `xs.[i]`,
  // a slice element, is a different buffer at each i, so a read of it
  // is a function of i too. Leaving them out made every instance one
  // value, as for an unknown slice under `old` (#1500).
  llvm::SmallVector<Value> buffers;
  llvm::SmallPtrSet<Operation *, 16> picked;
  for (Value o : op->getOperands()) {
    if (mlir::isa<ArrayType, SliceType>(o.getType())) {
      buffers.push_back(o);
      continue;
    }
    if (Value t = demand(o, d))
      work.push_back(t);
  }
  while (!buffers.empty()) {
    Operation *def = buffers.pop_back_val().getDefiningOp();
    if (!def || !picked.insert(def).second)
      continue;
    for (Value o : def->getOperands()) {
      if (mlir::isa<ArrayType, SliceType>(o.getType()))
        buffers.push_back(o);
      else if (Value t = demand(o, d))
        work.push_back(t);
    }
  }
  while (!work.empty()) {
    Value t = work.pop_back_val();
    if (mlir::isa<mlir::BlockArgument>(t)) {
      if (llvm::is_contained(boundVars_, t))
        read.insert(t);
      continue;
    }
    Operation *def = t.getDefiningOp();
    if (!def || !seen.insert(def).second)
      continue;
    def->walk([&](Operation *in) {
      for (Value x : in->getOperands())
        work.push_back(x);
    });
  }
  if (read.empty())
    return Value();
  // In the order they were bound, outermost first, so the function's
  // arguments do not depend on the walk.
  llvm::SmallVector<Value> args;
  for (Value x : boundVars_)
    if (read.contains(x))
      args.push_back(x);
  llvm::SmallVector<Type> domain;
  for (Value a : args)
    domain.push_back(a.getType());
  IntType range;
  if (auto it = mlir::dyn_cast<IntType>(v.getType()))
    range = it;
  else if (mlir::isa<mlir::IndexType>(v.getType()))
    range = indexRange();
  Value f;
  {
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToStart(solverBlock_);
    f = create<mlir::smt::DeclareFunOp>(
        mlir::smt::SMTFuncType::get(ctx_, domain, sort),
        b_.getStringAttr(cat("pia_", nextName_++)));
    if (range) {
      auto all = create<mlir::smt::ForallOp>(
          mlir::TypeRange(domain),
          [&](OpBuilder &ob, Location, mlir::ValueRange xs) -> Value {
            OpBuilder::InsertionGuard inner(b_);
            b_.setInsertionPoint(ob.getInsertionBlock(),
                                 ob.getInsertionPoint());
            return inRange(create<mlir::smt::ApplyFuncOp>(sort, f, xs), range);
          });
      markOrigin(all, kFromData);
      assertTerm(all.getResult());
    }
  }
  return create<mlir::smt::ApplyFuncOp>(sort, f, mlir::ValueRange(args));
}

// Binds a quantifier's variables to its body's arguments. A fixed array
// (a bound array, or an array field of a bound record once its leaves are
// split) is an SMT array: indexing finds it among the arrays, with its
// length fixed by its type (#1336).
void Encoder::bindQuantified(Demand &d, mlir::Block &body,
                             mlir::ValueRange vars, Value &range) {
  for (auto [arg, var] : llvm::zip(body.getArguments(), vars)) {
    d.values[arg] = var;
    if (auto it = mlir::dyn_cast<IntType>(arg.getType()))
      range = andOf(range, inRange(var, it));
    if (auto rt = mlir::dyn_cast<RecType>(arg.getType());
        rt && recQuantified(rt))
      range = andOf(range, recOk(var, rt));
    auto at = mlir::dyn_cast<ArrayType>(arg.getType());
    if (at && mlir::isa<mlir::smt::ArrayType>(var.getType())) {
      d.arrays[arg] = var;
      d.lengths[arg] = bv(static_cast<int64_t>(at.getLength()));
      // Its elements are in range too, or the quantifier would be over
      // arrays that the type does not have (#2210).
      if (mlir::isa<IntType, RecType>(at.getElementType()))
        range = andOf(
            range, elementsInRange(var, at.getLength(), at.getElementType()));
    }
  }
}

// Each of the first `length` elements of `array` is a value of `type`, an
// integer type or a recursive one.
Value Encoder::elementsInRange(Value array, uint64_t length, Type type) {
  auto rt = mlir::dyn_cast<RecType>(type);
  if (rt && !recQuantified(rt))
    return boolConst(true);
  auto holds = [&](Value at) {
    Value x = create<mlir::smt::ArraySelectOp>(sortOf(type), array, at);
    return rt ? recOk(x, rt) : inRange(x, mlir::cast<IntType>(type));
  };
  if (length <= 16) {
    Value all = boolConst(true);
    for (uint64_t i = 0; i < length; ++i)
      all = andOf(all, holds(bv(static_cast<int64_t>(i))));
    return all;
  }
  auto build = [&](OpBuilder &ob, Location, mlir::ValueRange vars) -> Value {
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
    Value inBounds = cmp(mlir::smt::BVCmpPredicate::ult, vars[0],
                         bv(static_cast<int64_t>(length)));
    return implies(inBounds, holds(vars[0]));
  };
  return create<mlir::smt::ForallOp>(mlir::TypeRange{bvType()}, build);
}

// `forall (x in lo..hi). p` and `exists`, as SMT quantifiers over the
// bound variable's type.
Value Encoder::quantifier(Operation *op, Demand &outer) {
  bool isForall = mlir::isa<contract::ForallOp>(op);
  mlir::Block &body = op->getRegion(0).front();
  llvm::SmallVector<Type> sorts;
  for (mlir::BlockArgument a : body.getArguments()) {
    Type s = sortOf(a.getType());
    if (!s)
      return Value();
    sorts.push_back(s);
  }
  bool failed = false, hadDefs = false;
  Value goalBody, plain;
  bool unshown = false; // its body has one of unshown_
  auto build = [&](OpBuilder &ob, Location, mlir::ValueRange vars) -> Value {
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
    ++quantifierDepth_;
    // Values outside the quantifier come from where the outer encoding
    // takes them: env_ in the walk, or a substitution in a loop's or a
    // callee's contract.
    Demand d = outer;
    d.memo.clear();
    Value range = boolConst(true);
    bindQuantified(d, body, vars, range);
    BoundScope scope(boundVars_, vars);
    auto yield = mlir::cast<contract::YieldOp>(body.getTerminator());
    size_t mark = pendingDefs_.size();
    mlir::Block *savedLoadBlock = bodyLoadBlock_;
    size_t loadMark = bodyLoadRanges_.size();
    bodyLoadBlock_ = ob.getInsertionBlock();
    Value p = demand(yield.getPredicate(), d);
    bodyLoadBlock_ = savedLoadBlock;
    if (!p) {
      failed = true;
      p = boolConst(true);
    }
    llvm::SmallVector<Value> loads(bodyLoadRanges_.begin() + loadMark,
                                   bodyLoadRanges_.end());
    bodyLoadRanges_.resize(loadMark);
    // Spec definitions instantiated at the bound variables hold for every
    // value of them, so they join the range as hypotheses. A nested
    // quantifier's definitions, which are themselves a `forall`, do not:
    // as a hypothesis the solver would have to prove that `forall` before
    // it could use the body. They reach the solver through this
    // quantifier's definitions alone, below.
    hadDefs = hadDefs || pendingDefs_.size() > mark;
    for (size_t k = mark; k < pendingDefs_.size(); ++k) {
      Value def = pendingDefs_[k];
      if (!nestedDefs_.erase(def)) {
        range = andOf(range, def);
        continue;
      }
      eraseTerm(def.getDefiningOp());
    }
    pendingDefs_.resize(mark);
    --quantifierDepth_;
    if (!isForall)
      return andOf(range, p);
    plain = implies(range, p);
    // The goal version: its elements in range, and any `forall` in its
    // body the goal version too. Built beside the plain body, and kept
    // only in the goal version's copy of it.
    if (!failed) {
      unshown = hasUnshown(p);
      Value g = goalTerm(p);
      if (!loads.empty() || g != p) {
        Value inRanges = boolConst(true);
        for (Value l : loads)
          inRanges = andOf(inRanges, l);
        goalBody = implies(range, implies(inRanges, g));
      }
    }
    return plain;
  };
  Operation *q =
      isForall ? create<mlir::smt::ForallOp>(mlir::TypeRange(sorts), build)
                     .getOperation()
               : create<mlir::smt::ExistsOp>(mlir::TypeRange(sorts), build)
                     .getOperation();
  markOrigin(q, writtenIn(op));
  if (failed) {
    // The caller treats the quantifier as an unknown bool.
    eraseTerm(q);
    return Value();
  }
  // Over the absolute index where the body applies functions at an
  // offset one, so that a goal naming the cell another way can match it
  // (#1511). Before the goal version is cloned, which then has it too.
  reindexOffsets(q, unfoldedFuns_);
  if (auto binder = op->getAttrOfType<mlir::StringAttr>("pia.binder"))
    q->setAttr("pia.binder", binder);
  if (goalBody) {
    mlir::IRMapping copied;
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointAfter(q);
    Operation *g = b_.clone(*q, copied);
    g->getRegion(0).front().getTerminator()->setOperand(
        0, copied.lookup(goalBody));
    dropFrom(copied.lookup(plain));
    dropFrom(goalBody);
    setGoalVersion(q->getResult(0), g->getResult(0));
  }
  if (unshown)
    unshown_.insert(q->getResult(0));
  // The definitions are facts for every value of the bound variables,
  // whatever the quantifier's polarity, so they are also asserted on
  // their own: as hypotheses alone, an assumed `forall` whose body calls
  // an imported `same` would say nothing until the solver proved its
  // contract at each element, which it cannot (Pia.Core.Algo.Modify's
  // replace at u8). A quantifier nested in another, as `forall (i in ..)
  // (j in ..)` is, hands its definitions to the enclosing one, which
  // asserts them under all the bound variables (#718); otherwise the
  // solver could pick a `same` that breaks its definition at every `j`
  // and make the assumed `forall` say nothing.
  if (hadDefs) {
    bool again = false;
    auto defsOnly = [&](OpBuilder &ob, Location,
                        mlir::ValueRange vars) -> Value {
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
      ++quantifierDepth_;
      Demand d = outer;
      d.memo.clear();
      Value range = boolConst(true);
      bindQuantified(d, body, vars, range);
      BoundScope scope(boundVars_, vars);
      auto yield = mlir::cast<contract::YieldOp>(body.getTerminator());
      size_t mark = pendingDefs_.size();
      if (!demand(yield.getPredicate(), d))
        again = true;
      Value defs = boolConst(true);
      for (size_t k = mark; k < pendingDefs_.size(); ++k) {
        nestedDefs_.erase(pendingDefs_[k]);
        defs = andOf(defs, pendingDefs_[k]);
      }
      pendingDefs_.resize(mark);
      --quantifierDepth_;
      return implies(range, defs);
    };
    auto facts = create<mlir::smt::ForallOp>(mlir::TypeRange(sorts), defsOnly);
    markOrigin(facts, writtenIn(op));
    if (again) {
      eraseTerm(facts);
    } else {
      reindexOffsets(facts, unfoldedFuns_);
      if (quantifierDepth_ > 0)
        nestedDefs_.insert(facts.getResult());
      define(facts.getResult());
    }
  }
  return q->getResult(0);
}

// An axiom, `forall params. requires ==> ensures`, asserted before the
// negated goal under its name, once per trigger, each with its pattern.
void Encoder::assertAxiom(mlir::func::FuncOp axiom,
                          const AxiomTriggers &triggers) {
  OpBuilder::InsertionGuard guard(b_);
  b_.setInsertionPoint(goalAssert_);
  mlir::Block &entry = axiom.getBody().front();
  std::string name = axiom.getSymName().str();
  sentAxioms_.push_back(name);
  auto fact = [&](Demand &d) -> Value {
    Value pre = boolConst(true), post = boolConst(true);
    for (auto r : entry.getOps<contract::RequiresOp>()) {
      Value p = demand(r.getPredicate(), d);
      if (!p)
        return Value();
      pre = andOf(pre, p);
    }
    for (auto e : entry.getOps<contract::EnsuresOp>()) {
      Value p = demand(e.getPredicate(), d);
      if (!p)
        return Value();
      post = andOf(post, p);
    }
    return implies(pre, post);
  };
  auto named = [&](Value t, unsigned k) {
    auto a = create<mlir::smt::AssertOp>(t);
    std::string label = name;
    if (k > 0)
      label += cat("#", k + 1);
    a->setAttr("pia.axiom", b_.getStringAttr(label));
  };
  if (entry.getNumArguments() == 0) {
    Demand d;
    unsigned before = unknowns_;
    if (Value t = fact(d); t && unknowns_ == before)
      named(t, 0);
    else
      lostAxiom_ = true;
    return;
  }
  // A buffer parameter is two bound variables, its contents and its
  // length, as a spec function takes it; a trigger names the buffer only
  // as a theory function's argument, so it binds both.
  llvm::SmallVector<Type> sorts;
  llvm::SmallVector<std::string> names;
  for (mlir::BlockArgument a : entry.getArguments()) {
    Type so = holdsSlices(a.getType()) ? Type() : sortOf(a.getType());
    if (!so) {
      lostAxiom_ = true;
      return;
    }
    sorts.push_back(so);
    auto n = mlir::dyn_cast<mlir::NameLoc>(a.getLoc());
    // A name a quote made fresh, `c#3`, or a primed one, `x'`, is not an
    // SMT-LIB symbol: such characters become `_`.
    std::string name = n ? n.getName().str() : "x";
    for (char &ch : name)
      if (!std::isalnum(static_cast<unsigned char>(ch)) && ch != '_')
        ch = '_';
    names.push_back(name);
    if (mlir::isa<ArrayType, SliceType>(a.getType())) {
      sorts.push_back(bvType());
      names.push_back(cat(name, "_len"));
      quantifiesBuffers_ = true;
    }
  }
  llvm::SmallVector<llvm::StringRef> nameRefs(names.begin(), names.end());
  // Binds the axiom's parameters to the quantifier's variables.
  auto bind = [&](Demand &d, mlir::ValueRange vars) {
    unsigned i = 0;
    for (mlir::BlockArgument arg : entry.getArguments()) {
      if (mlir::isa<ArrayType, SliceType>(arg.getType())) {
        d.arrays[arg] = vars[i];
        d.lengths[arg] = vars[i + 1];
        axiomArrays_.insert(vars[i]);
        i += 2;
        continue;
      }
      d.values[arg] = vars[i++];
    }
  };
  for (size_t k = 0; k < triggers.triggers.size(); ++k) {
    const Trigger &trigger = triggers.triggers[k];
    bool failed = false;
    unsigned before = unknowns_;
    auto body = [&](OpBuilder &ob, Location, mlir::ValueRange vars) -> Value {
      OpBuilder::InsertionGuard g(b_);
      b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
      ++quantifierDepth_;
      Demand d;
      bind(d, vars);
      Value range = boolConst(true);
      for (mlir::BlockArgument arg : entry.getArguments()) {
        if (auto it = mlir::dyn_cast<IntType>(arg.getType()))
          range = andOf(range, inRange(d.values.lookup(arg), it));
        if (auto rt = mlir::dyn_cast<RecType>(arg.getType());
            rt && recQuantified(rt))
          range = andOf(range, recOk(d.values.lookup(arg), rt));
        if (mlir::isa<ArrayType, SliceType>(arg.getType()))
          range = andOf(range, inRange(d.lengths.lookup(arg), indexRange()));
      }
      size_t mark = pendingDefs_.size();
      Value p = fact(d);
      if (!p) {
        failed = true;
        p = boolConst(true);
      }
      // Facts about the terms in the axiom, such as the range of
      // `in_w f`, hold for every value, so they join the conclusion. As
      // hypotheses they would weaken the axiom for terms whose range the
      // query never states, such as `out_w (residual a)`.
      Value facts = boolConst(true);
      for (size_t i = mark; i < pendingDefs_.size(); ++i) {
        nestedDefs_.erase(pendingDefs_[i]);
        facts = andOf(facts, pendingDefs_[i]);
      }
      pendingDefs_.resize(mark);
      --quantifierDepth_;
      return implies(range, andOf(facts, p));
    };
    llvm::SmallVector<Value> patternTerms;
    auto patterns = [&](OpBuilder &ob, Location,
                        mlir::ValueRange vars) -> mlir::ValueRange {
      OpBuilder::InsertionGuard g(b_);
      b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
      ++quantifierDepth_;
      Demand d;
      bind(d, vars);
      size_t mark = pendingDefs_.size();
      for (Value t : trigger.terms) {
        Value v = demand(t, d);
        if (!v)
          failed = true;
        else
          patternTerms.push_back(v);
      }
      for (size_t i = mark; i < pendingDefs_.size(); ++i)
        nestedDefs_.erase(pendingDefs_[i]);
      pendingDefs_.resize(mark); // facts made while building the terms
      --quantifierDepth_;
      return mlir::ValueRange(patternTerms);
    };
    auto q = create<mlir::smt::ForallOp>(
        mlir::TypeRange(sorts), body, llvm::ArrayRef<llvm::StringRef>(nameRefs),
        patterns);
    markOrigin(q, kFromLaw);
    if (failed || unknowns_ != before) {
      eraseTerm(q);
      lostAxiom_ = true;
      continue;
    }
    named(q.getResult(), static_cast<unsigned>(k));
  }
}

// Whether `op` only feeds a contract, in this function or in the callee
// whose contract a call encodes.
bool Encoder::isSpecOp(Operation *op) {
  auto f = op->getParentOfType<mlir::func::FuncOp>();
  if (!f || f == fn_)
    return spec_.contains(op);
  auto it = calleeSpec_.find(f);
  if (it == calleeSpec_.end())
    it = calleeSpec_.try_emplace(f, specOps(f, &scan_.functions)).first;
  return it->second.contains(op);
}

} // namespace pia::verify
