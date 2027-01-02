// Encoder's methods for one op at a time.
#include "verify/Encoder.h"

namespace pia::verify {

// Whether `with name` reveals the function `sym`: the function itself,
// or an instance of it, `name<k>` in a generic proof or `name<u32>` at a
// type, since `with` names the generic and a body calls its instances.
bool Encoder::reveals(llvm::StringRef name, llvm::StringRef sym) {
  return sym == name || (sym.starts_with(name) && sym.size() > name.size() &&
                         sym[name.size()] == '<');
}

// Encodes the ops of `block` in order. Returns false once the target
// goal has been reached. `yields` receives an scf.yield's operands.
bool Encoder::walkBlock(mlir::Block &block,
                        llvm::SmallVectorImpl<Value> *yields) {
  // The reveals made in this block end with it (ADR 0063).
  blockReveals_.push_back(0);
  struct EndReveals {
    Encoder &e;
    ~EndReveals() {
      for (unsigned i = 0; i < e.blockReveals_.back(); ++i)
        e.revealed_.pop_back();
      e.blockReveals_.pop_back();
    }
  } endReveals{*this};
  for (Operation &op : block) {
    if (auto y = mlir::dyn_cast<mlir::scf::YieldOp>(op)) {
      if (yields)
        for (Value v : y.getOperands())
          yields->push_back(term(v));
      continue;
    }
    // A while loop's condition, then the values it passes on.
    if (auto c = mlir::dyn_cast<mlir::scf::ConditionOp>(op)) {
      if (yields) {
        yields->push_back(term(c.getCondition()));
        for (Value v : c.getArgs())
          yields->push_back(term(v));
      }
      continue;
    }
    llvm::SaveAndRestore<Operation *> at(step_, &op);
    if (!step(&op))
      return false;
    if (done_)
      return false;
  }
  return true;
}

// The guard of an op in a spec function's body: see contractGuard.
Value Encoder::specBodyGuard(Operation *op) {
  if (op->getNumResults() == 0)
    return Value();
  auto f = op->getParentOfType<mlir::func::FuncOp>();
  if (!f || !f->hasAttr(PiaDialect::getSpecAttrName()))
    return Value();
  return contractGuard(op, guards_);
}

bool Encoder::step(Operation *op) {
  using P = mlir::smt::BVCmpPredicate;
  bool spec = spec_.contains(op);

  // A spec function's body is built as a contract is, with `&&`, `||`
  // and `==>` as eager logic (IRGen's genLogicChain), so an op on the
  // right of one is needed only under that operator's guard, as the
  // short-circuit `scf.if` of ordinary code would give it (#973).
  GuardScope guarded(*this, !spec ? specBodyGuard(op) : Value());

  // `with f` (ADR 0063): f's definition is a fact for its calls from
  // here to the end of the scope, and for the calls met before.
  if (auto r = mlir::dyn_cast<contract::RevealOp>(op)) {
    llvm::StringRef name = r.getCallee();
    // The end of `with f in e`.
    if (r->hasAttr("pia.end")) {
      auto at = llvm::find(llvm::reverse(revealed_), name);
      if (at != revealed_.rend()) {
        revealed_.erase(std::next(at).base());
        if (!blockReveals_.empty() && blockReveals_.back() > 0)
          --blockReveals_.back();
      }
      return true;
    }
    // `with f, g` reveals both before either unfolds, so that a call
    // of g inside f's body, under a quantifier there, is unfolded too:
    // only calls outside every quantifier wait for a later reveal.
    if (skipReveals_.erase(op))
      return true;
    llvm::SmallVector<llvm::StringRef> names{name};
    for (Operation *next = op->getNextNode(); next;
         next = next->getNextNode()) {
      auto more = mlir::dyn_cast<contract::RevealOp>(next);
      if (!more || more->hasAttr("pia.end"))
        break;
      names.push_back(more.getCallee());
      skipReveals_.insert(next);
    }
    if (blockReveals_.empty())
      blockReveals_.push_back(0);
    for (llvm::StringRef n : names) {
      revealed_.push_back(n);
      ++blockReveals_.back();
    }
    std::vector<Hidden> hidden = std::move(hiddenCalls_);
    hiddenCalls_.clear();
    knownCalls_.clear();
    for (Hidden &h : hidden) {
      if (!llvm::any_of(names, [&](llvm::StringRef n) {
            return reveals(n, h.callee.getSymName());
          })) {
        hiddenCalls_.push_back(std::move(h));
        continue;
      }
      if (Value again = specCall(h.callee, h.k, h.args))
        define(eq(h.app, again));
    }
    return true;
  }

  if (auto ret = mlir::dyn_cast<mlir::func::ReturnOp>(op)) {
    // What a function that `@secret(f)` names gives is public.
    std::vector<Told> given;
    for (auto [i, v] : llvm::enumerate(ret.getOperands()))
      if (fn_.getResultAttr(i, "pia.told"))
        given.push_back(toldOf(v));
    if (!given.empty())
      toldGoal(op, "what it makes public is no more than its 'tells'",
               std::move(given));
    return true;
  }
  if (auto a = mlir::dyn_cast<ArbitraryOp>(op);
      a && mlir::isa<SliceType>(a.getType())) {
    if (Type sort = sortOf(a.getType())) {
      arrays_[a] = declare(sort, "", false);
      lengths_[a] = declare(bvType(), "", false);
      assertTerm(inRange(lengths_[a], indexRange()));
    }
    return true;
  }
  if (auto t = mlir::dyn_cast<contract::TellsOp>(op)) {
    if (t->hasAttr("pia.each")) {
      // Its elements are those of a buffer that nothing else names.
      assume(term(t.getValues()[2]));
      ownTells_.push_back(
          {arrays_.lookup(t.getValues()[0]), term(t.getValues()[1]), {}, op});
      return true;
    }
    for (Value v : t.getValues()) {
      ownTells_.push_back(toldOf(v));
      ownTells_.back().by = op;
    }
    return true;
  }

  if (auto r = mlir::dyn_cast<contract::RequiresOp>(op)) {
    assume(term(r.getPredicate()));
    return true;
  }
  if (auto a = mlir::dyn_cast<contract::AssumeOp>(op)) {
    // A fact IRGen derives from the language's rules, such as that a box
    // just made is full, is no premise anyone trusts.
    if (a->hasAttr("pia.derived")) {
      assume(term(a.getPredicate()));
      return true;
    }
    // An `assume` is trusted (ADR 0023). Its assertion is tracked like
    // an axiom's, `assume file:line:col`, so that the unsat core says
    // which goals rest on it; `#k` keeps two encodings of it apart.
    Operation *as = assume(term(a.getPredicate()));
    std::string label = cat("assume ", formatLoc(op->getLoc()));
    sentAssumes_.push_back(label);
    label += cat("#", sentAssumes_.size());
    as->setAttr("pia.axiom", b_.getStringAttr(label));
    return true;
  }
  if (auto w = mlir::dyn_cast<contract::WritableOp>(op)) {
    env_[w.getResult()] = writableTerm(w, /*stepped=*/true, false);
    return true;
  }
  if (auto p = mlir::dyn_cast<contract::PlacedOp>(op)) {
    Value here = pathCondition();
    holders_[p.getEvent()] = {here, here};
    return true;
  }
  // Checked by running, never proved or assumed (ADR 0101, section 3).
  if (mlir::isa<contract::CheckOp, contract::ShowOp>(op))
    return true;
  // A row that met the condition when it ran meets it in the proof. One
  // that did not may only have run out of steps.
  if (auto h = mlir::dyn_cast<contract::HoldsOp>(op)) {
    Value met = declare(boolType(), "");
    assume(implies(met, term(h.getPredicate())));
    env_[h.getResult()] = met;
    return true;
  }
  if (auto e = mlir::dyn_cast<contract::EnsuresOp>(op)) {
    if (e->hasAttr("pia.of_rec") && recsKept(e.getPredicate()))
      return true;
    // A lemma of a model check says which axiom it proves (ADR 0036).
    // And a function of a type that refines a theory, which of the
    // theory's it implements (ADR 0102, section 5).
    auto claim = e->getAttrOfType<mlir::StringAttr>("pia.claim");
    if (!claim)
      claim = fn_->getAttrOfType<mlir::StringAttr>("pia.obligation");
    goal(ObligationKind::ensures, op,
         claim ? claim.getValue().str() : "the postcondition holds",
         term(e.getPredicate()), false);
    return true;
  }
  if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op);
      h && h->hasAttr("pia.from_start")) {
    // At the start of a spread's iteration: the cells it owns hold what
    // they held before the loop.
    using P = mlir::smt::BVCmpPredicate;
    Value root = rootOf(h.getBuffer());
    Value cur = arrays_.lookup(root), before = spreadBefore_.lookup(root);
    Value len = lengths_.lookup(root);
    Value iv = term(h.getIv());
    std::optional<Shares> shares = sharesOf(h);
    if (!cur || !before || !len || !iv || !shares)
      return true;
    shares->nameTile(*this, iv);
    auto at = mlir::cast<mlir::smt::ArrayType>(cur.getType());
    Value keep = forallIndex([&](Value c) {
      Value in = andOf(cmp(P::sge, c, bv(0)), cmp(P::slt, c, len));
      Value own = andIf(shares->inView(*this, c), shares->owns(*this, c, iv));
      return implies(
          andOf(in, own),
          eq(create<mlir::smt::ArraySelectOp>(at.getRangeType(), cur, c),
             create<mlir::smt::ArraySelectOp>(at.getRangeType(), before, c)));
    });
    Operation *made = assume(keep);
    if (shares->tiled())
      definitions_.emplace_back(cur, made);
    if (shares->whole())
      derived_[cur] = {before, Value(), shares->owner, iv};
    return true;
  }
  if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op);
      h && h->hasAttr("pia.written")) {
    if (chosen_.contains(rootOf(h.getBuffer())))
      refuseChosenWrite(op);
    writtenByLambda(h.getBuffer(),
                    h->hasAttr("pia.filled") ? Value() : h.getIv());
    return true;
  }
  if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op);
      h && h->hasAttr("pia.lent")) {
    if (wroteNothing(h))
      return true;
    // A loan whose lender a `@keeps` call may have written: its storage
    // is kept, so its length stands, but every element is unknown (ADR
    // 0103, step 2).
    Value root = rootOf(h.getBuffer());
    // The bytes that a call was lent by their address (ADR 0148).
    if (h->hasAttr("pia.range") && arrays_.count(root)) {
      Value off = views_.lookup(h.getBuffer()),
            len = lengths_.lookup(h.getBuffer());
      if (h.getBuffer() != root && off && len)
        forgetRange(root, off, len);
      else
        havocArray(root);
      return true;
    }
    // What the slices in a buffer's elements view was written (#1715):
    // the slices stand, with their lengths, and their contents are
    // unknown. A field buffer that holds no slices is as it was.
    if (h->hasAttr("pia.cells")) {
      Value arr = arrays_.lookup(root);
      auto at = arr ? mlir::dyn_cast<mlir::smt::ArrayType>(arr.getType())
                    : mlir::smt::ArrayType();
      if (at && mlir::isa<mlir::smt::ArrayType>(at.getRangeType()))
        setArray(root, declare(arr.getType(), "", false));
      return true;
    }
    // A lender written through a view of one of its faces: the store or
    // call already forgot exactly what overlaps (ADR 0130).
    if (Value by = h.getOwner()) {
      Value w = rootOf(by);
      if (bytesOf(w) == bytesOf(root) &&
          (faces_.count(w) || faces_.count(root) ||
           facesOfBytes_.count(bytesOf(root))))
        return true;
    }
    if (passedOn(h))
      return true;
    // Every name of such a loan has an op of its own, and what the call
    // handed back holds what its contract says, so no alias changes.
    if (arrays_.count(root)) {
      Value was = arrays_[root], inner = innerLengths_.lookup(root);
      Value now = declare(was.getType(), "", false);
      // Nothing was written of it where the part that was is apart from the
      // one it lies in.
      Value apart = h->hasAttr("pia.unless_apart") ? term(h.getIv()) : Value();
      writeArray(root, apart ? ite(apart, was, now) : now);
      forgetInner(root);
      if (apart && inner)
        innerLengths_[root] = ite(apart, inner, innerLengths_[root]);
    }
    return true;
  }
  if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op);
      h && h->hasAttr("pia.unless_ok")) {
    // After a for loop placed on the GPU: every cell of a buffer it
    // writes is unknown unless the run succeeded, `iv` (ADR 0068,
    // section 5).
    Value root = rootOf(h.getBuffer());
    Value old = arrays_.lookup(root);
    Value ok = term(h.getIv());
    if (!old || !ok) {
      havocArray(root);
      return true;
    }
    Value fresh = declare(old.getType(), "", false);
    setArray(root, ite(ok, old, fresh));
    return true;
  }
  if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op)) {
    // The cells of a spread's buffer that other iterations own take
    // unknown values (ADR 0060): forall c, if the iteration owns c,
    // the new contents at c are the old. In a body it is a collective, at
    // which every iteration waits: accesses before it race with none after
    // it, and its results are no iteration's own, so what follows is not
    // explained with a copy of the iteration (raceWitness).
    using P = mlir::smt::BVCmpPredicate;
    accesses_.clear();
    if (Value v = term(h.getIv()))
      spreadStart_.erase(v);
    Value root = rootOf(h.getBuffer());
    Value old = arrays_.lookup(root), len = lengths_.lookup(root);
    Value iv = term(h.getIv());
    std::optional<Shares> shares = sharesOf(h);
    if (!old || !len || !iv || !shares) {
      havocArray(root); // every cell unknown: sound, and stronger
      return true;
    }
    shares->nameTile(*this, iv);
    auto at = mlir::cast<mlir::smt::ArrayType>(old.getType());
    Value fresh = declare(at, "", false);
    Value keep = forallIndex([&](Value c) {
      Value in = andOf(cmp(P::sge, c, bv(0)), cmp(P::slt, c, len));
      // A cell outside the view written is no iteration's through it.
      Value own = shares->owns(*this, c, iv);
      if (Value inView = shares->inView(*this, c))
        own = orOf(notOf(inView), own);
      return implies(
          andOf(in, own),
          eq(create<mlir::smt::ArraySelectOp>(at.getRangeType(), fresh, c),
             create<mlir::smt::ArraySelectOp>(at.getRangeType(), old, c)));
    });
    Operation *made = assume(keep);
    if (shares->tiled())
      definitions_.emplace_back(fresh, made);
    if (shares->whole())
      derived_[fresh] = {old, Value(), shares->owner, iv};
    setArray(root, fresh);
    return true;
  }
  if (auto a = mlir::dyn_cast<contract::AssertOp>(op)) {
    if (a->hasAttr("pia.of_rec") && recsKept(a.getPredicate()))
      return true;
    // A contract lemma's assertion says whose precondition it checks.
    auto claim = fn_->getAttrOfType<mlir::StringAttr>("pia.assert_claim");
    // A spread's ownership goal names its own claim (ADR 0060).
    if (auto own = a->getAttrOfType<mlir::StringAttr>("pia.claim"))
      claim = own;
    recordAccess(a);
    // One that only asks holds of nothing after it: it is no part of the
    // program, and a false one would prove those that follow.
    llvm::SaveAndRestore<Value> asks(
        assumeAs_, a->hasAttr("pia.asks") ? boolConst(true) : assumeAs_);
    goal(ObligationKind::assert_, op,
         claim ? claim.getValue().str() : "the assertion holds",
         term(a.getPredicate()), false);
    return true;
  }
  if (auto o = mlir::dyn_cast<contract::ObligationOp>(op)) {
    // A cost bound's goal names its own claim (ADR 0062).
    auto claim = o->getAttrOfType<mlir::StringAttr>("pia.claim");
    goal(o.getKind(), op,
         claim ? claim.getValue().str() : "the obligation holds",
         term(o.getGoal()), false);
    return true;
  }
  // A measure is checked by the loop or the recursive call it belongs to.
  if (mlir::isa<contract::DecreasesOp>(op))
    return true;
  // Inside an iteration, the invariant is assumed. The loop proves it on
  // entry and after each iteration.
  if (auto inv = mlir::dyn_cast<contract::InvariantOp>(op)) {
    if (Value p = term(inv.getPredicate()))
      assumeInvariant(inv, p);
    return true;
  }

  if (auto ifOp = mlir::dyn_cast<mlir::scf::IfOp>(op))
    return stepIf(ifOp);
  if (auto forOp = mlir::dyn_cast<mlir::scf::ForOp>(op))
    return stepFor(forOp);
  if (auto w = mlir::dyn_cast<mlir::scf::WhileOp>(op))
    return stepWhile(w);
  if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
    return stepCall(call);

  // A copy makes dst's elements src's: arrays are values.
  if (auto copy = mlir::dyn_cast<CopyOp>(op)) {
    Value root = rootOf(copy.getDst());
    if (chosen_.contains(root)) {
      refuseChosenWrite(op);
      return true;
    }
    Value src = arrays_.lookup(rootOf(copy.getSrc()));
    // A face's array is indexed by byte, not by element (ADR 0130).
    if (faces_.count(root) || faces_.count(rootOf(copy.getSrc())))
      src = Value();
    if (src && arrays_.count(root))
      setArray(root, src);
    else if (arrays_.count(root))
      havocArray(root);
    // A buffer of slices copies its elements' lengths with their
    // contents (ADR 0048), or, if they are not known, has any.
    if (src && !holdsSlices(copy.getDst().getType())) {
      // Elements that own no slices bring their slots' states (#1141).
      innerLengths_[root] = heldOf(rootOf(copy.getSrc()));
    } else if (Value inner = innerLengths_.lookup(root)) {
      Value from = innerLengths_.lookup(rootOf(copy.getSrc()));
      innerLengths_[root] =
          src && from ? from : declare(inner.getType(), "", false);
    }
    return true;
  }
  if (auto store = mlir::dyn_cast<StoreOp>(op)) {
    Value idx = term(store.getIndex());
    Value len = lengths_.lookup(store.getBuffer());
    Value root = rootOf(store.getBuffer());
    if (chosen_.contains(root)) {
      refuseChosenWrite(op);
      return true;
    }
    Value arr = arrays_.lookup(root);
    Value at = elementIndex(store.getBuffer(), idx, views_);
    if (!idx || !len || !arr || !at)
      return true;
    boundsGoal(op, "the index is within bounds",
               andOf(cmp(P::sge, idx, bv(0)), cmp(P::slt, idx, len)),
               indexByIntervals(store.getBuffer(), store.getIndex()),
               {{"index", idx}, {"length", len}});
    // A linear element read as a value leaves its slot, which must have
    // held it; a whole one stored goes where one was moved out (#1227).
    // The first field's store keeps the slot's state.
    if (movesOwner(store) && !boundsShared(op)) {
      Value held = heldOf(root);
      Value cell = create<mlir::smt::ArraySelectOp>(held, at);
      bool fills = store->hasAttr("pia.fills");
      if (fills)
        heldBeforeFill_[op] = cell;
      goal(ObligationKind::emptyslot, op,
           fills ? "the slot it fills was moved out of"
                 : "the element is in its slot",
           fills ? eq(cell, bv(0)) : notOf(eq(cell, bv(0))), false);
      innerLengths_[root] = create<mlir::smt::ArrayStoreOp>(
          held.getType(), held, at, bv(fills ? 1 : 0));
      slotsChanged(root);
    }
    // Replacing an element of a buffer of slices stores the slice's
    // contents and its length (ADR 0048).
    if (mlir::isa<SliceType>(store.getValue().getType())) {
      // An element moved out keeps its contents, which the moved value
      // may still read through, and owns none of them (ADR 0048,
      // section 6).
      if (store->hasAttr("pia.moved_out")) {
        if (Value inner = innerLengths_.lookup(root))
          innerLengths_[root] = create<mlir::smt::ArrayStoreOp>(
              inner.getType(), inner, at, bv(0));
        slotsChanged(root);
        return true;
      }
      Value sv = calleeArray(store.getValue());
      Value slen = heldTo(lengths_.lookup(store.getValue()), store.getValue(),
                          indexRange());
      Value inner = innerLengths_.lookup(root);
      // A box stored into a buffer goes where no box is: the element
      // written over must own nothing (ADR 0048, section 6).
      if (inner && store->hasAttr("pia.fills")) {
        // A slot that was moved out of owns nothing: moving an element
        // out empties its slices, and only a whole element, which
        // must go where one was moved out, fills them again. So where
        // the element's first store keeps its slot's state, that state
        // says this slice is empty (#1141).
        if (Value before = slotBeforeFill(store, at))
          assume(
              implies(eq(before, bv(0)),
                      eq(create<mlir::smt::ArraySelectOp>(inner, at), bv(0))));
        goal(ObligationKind::emptyslot, op,
             "the element written over owns nothing",
             eq(create<mlir::smt::ArraySelectOp>(inner, at), bv(0)), false);
      }
      if (sv && slen && inner) {
        setArray(root,
                 create<mlir::smt::ArrayStoreOp>(arr.getType(), arr, at, sv));
        innerLengths_[root] =
            create<mlir::smt::ArrayStoreOp>(inner.getType(), inner, at, slen);
      } else {
        havocArray(root);
      }
      return true;
    }
    // A fixed array stored into a buffer of them: its contents, or, if
    // they are not known, any.
    if (mlir::isa<ArrayType>(store.getValue().getType())) {
      if (Value sv = calleeArray(store.getValue()))
        setArray(root,
                 create<mlir::smt::ArrayStoreOp>(arr.getType(), arr, at, sv));
      else
        havocArray(root);
      return true;
    }
    Value v = term(store.getValue());
    if (auto it = mlir::dyn_cast<IntType>(store.getValue().getType()))
      v = heldTo(v, store.getValue(), it);
    if (v) {
      Value stored = create<mlir::smt::ArrayStoreOp>(arr.getType(), arr, at, v);
      derived_[stored] = {arr, at, Value(), Value()};
      // A store to bytes, or through a face, says which bytes it wrote:
      // only what overlaps them is forgotten (ADR 0130).
      Value bytes = root;
      unsigned size = 1;
      if (auto f = faces_.find(root); f != faces_.end()) {
        bytes = f->second.bytes;
        size = f->second.size;
      }
      bool faced = bytes != root || facesOfBytes_.count(root);
      preciseWrite_ = faced;
      setArray(root, stored);
      preciseWrite_ = false;
      if (faced)
        forgetOverlap(bytes, root, at, size);
    }
    return true;
  }

  // Goals raised by value-producing code ops, checked on their operands.
  if (!spec && !insideQuantifier(op)) {
    if (auto m = arithMode(op)) {
      Value a = term(op->getOperand(0)), c = term(op->getOperand(1));
      if (a && c) {
        if (mlir::isa<DivOp, RemOp>(op)) {
          Interval d = valueRange(op->getOperand(1));
          APInt zero(kRangeBits, 0);
          bool nonzero = zero.slt(d.first) || d.second.slt(zero);
          goal(ObligationKind::nonzero, op, "the divisor is not zero",
               notOf(eq(c, bv(0))), nonzero);
        }
        if (mlir::isa<ShlOp, ShrOp>(op)) {
          Interval d = valueRange(op->getOperand(1));
          APInt w(kRangeBits, shiftWidth(op));
          bool inWidth = !d.first.isNegative() && d.second.slt(w);
          goal(ObligationKind::shift, op, shiftClaim(op),
               andOf(cmp(P::sge, c, bv(0)),
                     cmp(P::slt, c, bv(static_cast<int64_t>(shiftWidth(op))))),
               inWidth, {{"amount", c}});
        }
        if (*m == OverflowMode::proof && !mlir::isa<RemOp>(op)) {
          Value exact = exactArith(op, a, c);
          auto rt = mlir::cast<IntType>(op->getResult(0).getType());
          goal(ObligationKind::nooverflow, op, overflowClaim(op),
               inRange(exact, rt), arithByIntervals(op), {{"result", exact}});
        }
      }
    }
    // A rotation's amount is in width, as a shift's is.
    if (mlir::isa<RotlOp, RotrOp>(op)) {
      if (Value c = term(op->getOperand(1))) {
        Interval d = valueRange(op->getOperand(1));
        APInt w(kRangeBits, shiftWidth(op));
        bool inWidth = !d.first.isNegative() && d.second.slt(w);
        goal(ObligationKind::shift, op, shiftClaim(op),
             andOf(cmp(P::sge, c, bv(0)),
                   cmp(P::slt, c, bv(static_cast<int64_t>(shiftWidth(op))))),
             inWidth, {{"amount", c}});
      }
    }
    if (auto d = mlir::dyn_cast<ExactDivOp>(op)) {
      if (Value c = term(d.getRhs())) {
        auto k = d.getRhs().getDefiningOp<ExactConstantOp>();
        bool constant = k && k.getValue() != "0";
        goal(ObligationKind::nonzero, op, "the divisor is not zero",
             notOf(eq(c, exactConst("0", true))), constant);
      }
    }
    if (auto cv = mlir::dyn_cast<ConvertOp>(op)) {
      if (cv.getOverflow() == OverflowMode::proof && !cv.isWidening())
        if (Value x = term(cv.getInput()))
          goal(ObligationKind::nooverflow, op,
               cat("the value fits in ", sema::typeName(cv.getType())),
               inRange(x, cv.getType()), false, {{"value", x}});
    }
    if (auto fi = mlir::dyn_cast<FloatToIntOp>(op)) {
      if (Value x = term(fi.getInput()))
        goal(ObligationKind::nooverflow, op, floatFitsClaim(fi),
             floatFits(x, fi.getInput().getType(), fi.getType()), false, {});
    }
    if (auto ti = mlir::dyn_cast<ToIndexOp>(op)) {
      if (ti.getInput().getType().isSigned() && !ti.getLoopBound())
        if (Value x = term(ti.getInput()))
          goal(ObligationKind::nooverflow, op, "the index is not negative",
               cmp(P::sge, x, bv(0)), false, {{"index", x}});
    }
    if (auto fi = mlir::dyn_cast<FromIndexOp>(op)) {
      if (!fi.getType().contains(APInt::getMaxValue(64).zext(kBoundWidth)))
        if (Value x = term(fi.getInput()))
          goal(ObligationKind::nooverflow, op,
               cat("the index fits in ", sema::typeName(fi.getType())),
               inRange(x, fi.getType()), false, {{"index", x}});
    }
    if (auto ld = mlir::dyn_cast<LoadOp>(op)) {
      Value idx = term(ld.getIndex());
      Value len = lengths_.lookup(ld.getBuffer());
      if (idx && len)
        boundsGoal(op, "the index is within bounds",
                   andOf(cmp(P::sge, idx, bv(0)), cmp(P::slt, idx, len)),
                   indexByIntervals(ld.getBuffer(), ld.getIndex()),
                   {{"index", idx}, {"length", len}});
    }
    // The empty view IRGen leaves in an element moved out of a buffer
    // (`pia.emptied`, ADR 0048 section 6) is within any slice.
    if (auto sl = mlir::dyn_cast<SliceOp>(op);
        sl && !sl->hasAttr("pia.emptied")) {
      Value lo = term(sl.getLo()), hi = term(sl.getHi());
      Value len = lengths_.lookup(sl.getBuffer());
      if (lo && hi && len)
        boundsGoal(op, "the slice is within bounds",
                   andOf(andOf(cmp(P::sge, lo, bv(0)), cmp(P::sle, lo, hi)),
                         cmp(P::sle, hi, len)),
                   false, {{"start", lo}, {"end", hi}, {"length", len}});
    }
    if (mlir::isa<AbortOp>(op))
      goal(ObligationKind::assert_, op, "'abort' is never reached",
           boolConst(false), false);
  }

  if (auto old = mlir::dyn_cast<contract::OldOp>(op)) {
    // `old xs` of a whole slice, passed to a spec function: the slice's
    // memory on entry, with its length, which a slice keeps.
    if (mlir::isa<SliceType, ArrayType>(old.getType())) {
      Value inner = old.getValue();
      if (inner == rootOf(inner))
        if (Value arr = entryArrays_.lookup(inner)) {
          arrays_[old.getResult()] = arr;
          if (Value len = lengths_.lookup(inner))
            lengths_[old.getResult()] = len;
          // A buffer of slices reads its elements' lengths on entry
          // too, or a load through `old` would find none (#971).
          if (Value lens = entryInner_.lookup(inner))
            innerLengths_[old.getResult()] = lens;
          return true;
        }
    }
    Demand d;
    d.arrays = entryArrays_;
    d.inner = entryInner_;
    d.lengths = lengths_;
    d.envForBlockArgs = true;
    d.before = true;
    Value v = demand(old.getValue(), d);
    if (v)
      env_[old.getResult()] = v;
    // An array or a slice that lies in a buffer, `old s.[i]`: its contents
    // and length are those the load found on entry (#2037).
    if (v && mlir::isa<SliceType, ArrayType>(old.getType())) {
      if (Value arr = d.arrays.lookup(old.getValue()))
        arrays_[old.getResult()] = arr;
      if (Value len = d.lengths.lookup(old.getValue()))
        lengths_[old.getResult()] = len;
      if (Value off = d.views.lookup(old.getValue()))
        views_[old.getResult()] = off;
    }
    return true;
  }
  if (mlir::isa<contract::ForallOp, contract::ExistsOp>(op)) {
    Demand d;
    d.arrays = arrays_;
    d.lengths = lengths_;
    // `old` inside reads the memory on entry, as it does outside.
    d.oldArrays = entryArrays_;
    d.envOutside = op;
    if (Value v = quantifier(op, d))
      env_[op->getResult(0)] = v;
    else if (auto h = havoc(op->getResult(0).getType()))
      env_[op->getResult(0)] = *h;
    return true;
  }

  // The slice of every iteration's argument to a collective (ADR 0086):
  // a fresh buffer, whose length and own cell IRGen's assumptions give.
  if (auto g = mlir::dyn_cast<ForeignOp>(op); g && g->hasAttr("pia.gather")) {
    Value r = g.getResult(0);
    if (Type sort = sortOf(r.getType())) {
      arrays_[r] = declare(sort, "", false);
      Value len = declare(bvType(), "", false);
      assertTerm(inRange(len, indexRange()));
      lengths_[r] = len;
    }
    return true;
  }

  if (auto a = mlir::dyn_cast<ArrayOfOp>(op)) {
    llvm::SmallVector<Value> elements, lens;
    for (Value e : a.getElements()) {
      const bool buffer = mlir::isa<ArrayType, SliceType>(e.getType());
      elements.push_back(buffer ? calleeArray(e) : term(e));
      lens.push_back(buffer ? lengths_.lookup(e) : Value());
    }
    if (computedArray(a, elements, lens, arrays_, lengths_, innerLengths_)) {
      env_[a.getResult()] = bv(0); // a placeholder: buffers are not terms
      return true;
    }
  }

  // Everything else: compute the results from the operands.
  llvm::SmallVector<Value> operands;
  for (Value v : op->getOperands())
    operands.push_back(term(v));
  llvm::SmallVector<Value> results;
  if (semantics(op, operands, arrays_, lengths_, views_, results)) {
    for (auto [r, t] : llvm::zip(op->getResults(), results))
      env_[r] = t;
    // An entry wrapper binds the module's states before anything runs, so
    // what one holds then is what `old` of it means in the wrapper's contract
    // (ADR 0144, section 2).
    if (mlir::isa<StateOp>(op)) {
      Value state = op->getResult(0);
      entryArrays_[state] = arrays_.lookup(state);
      if (Value lens = innerLengths_.lookup(state))
        entryInner_[state] = lens;
    }
    if (auto ld = mlir::dyn_cast<LoadOp>(op))
      if (auto it = mlir::dyn_cast<IntType>(ld.getType()))
        assertTerm(inRange(results[0], it));
    // What code makes or reads is a value of its type, on its path alone:
    // elsewhere it may hold what no goal checked (#1843).
    if (mlir::isa<LoadOp, RecMakeOp>(op))
      if (auto rt = mlir::dyn_cast<RecType>(op->getResult(0).getType());
          rt && results[0] && recQuantified(rt)) {
        // A contract may make any value, `Range { lo = 7; hi = 3 }`, also in
        // a case that it rules out.
        if (Value fact = recFact(op->getResult(0), results[0])) {
          Value path = pathCondition();
          assertTerm(path ? implies(path, fact) : fact);
        }
      }
    if (auto ld = mlir::dyn_cast<LoadOp>(op);
        ld && ld->hasAttr("pia.owns") && !boundsShared(op) &&
        !mlir::isa<SliceType>(ld.getType()))
      if (Value at = elementIndex(ld.getBuffer(), operands[1], views_))
        heldWhenRead_[op] = create<mlir::smt::ArraySelectOp>(
            heldOf(rootOf(ld.getBuffer())), at);
    // A payload's integers are in their ranges, and its buffers' lengths
    // are lengths, as they were when the value was built.
    // The field buffers of one buffer of records share its length.
    if (auto pl = mlir::dyn_cast<RecPayloadOp>(op)) {
      unsigned tag = 0;
      if (const RecCtor *c =
              recCtor(pl.getInput().getType(), pl.getCtor(), tag))
        if (c->group.size() == pl.getNumResults())
          for (unsigned a = 0; a < pl.getNumResults(); ++a)
            for (unsigned b = a + 1; b < pl.getNumResults(); ++b)
              if (c->group[a] >= 0 && c->group[a] == c->group[b]) {
                Value la = lengths_.lookup(pl.getResult(a));
                Value lb = lengths_.lookup(pl.getResult(b));
                if (la && lb)
                  assertTerm(eq(la, lb));
                break;
              }
    }
    if (auto pl = mlir::dyn_cast<RecPayloadOp>(op))
      for (auto [r, t] : llvm::zip(pl.getResults(), results)) {
        if (auto it = mlir::dyn_cast<IntType>(r.getType()))
          assertTerm(inRange(t, it));
        if (Value len = lengths_.lookup(r))
          assertTerm(inRange(len, indexRange()));
      }
    if (auto tg = mlir::dyn_cast<RecTagOp>(op))
      assertTerm(inRange(results[0], tg.getType()));
    if (auto pl = mlir::dyn_cast<RecPayloadOp>(op); pl && recFacts_) {
      RecType ht = pl.getInput().getType();
      Value x = term(pl.getInput());
      for (auto [r, t] : llvm::zip(pl.getResults(), results)) {
        if (auto ct = mlir::dyn_cast<RecType>(r.getType())) {
          if (x && t)
            recSmaller(t, ct, x, ht, recIs(x, ht, pl.getCtor()));
        } else if (recElement(r.getType()) && x) {
          recHolder_[r] = {x, ht};
        }
      }
    }
    if (auto ld = mlir::dyn_cast<LoadOp>(op); ld && recFacts_)
      if (auto ct = mlir::dyn_cast<RecType>(ld.getType())) {
        Value root = rootOf(ld.getBuffer());
        auto it = recHolder_.find(root);
        Value at = elementIndex(ld.getBuffer(), operands[1], views_);
        Value len = lengths_.lookup(root);
        using P = mlir::smt::BVCmpPredicate;
        if (it != recHolder_.end() && at && len && results[0])
          recSmaller(results[0], ct, it->second.first, it->second.second,
                     andOf(cmp(P::sge, at, bv(0)), cmp(P::slt, at, len)));
      }
    // A buffer put in a value is the array of its handle.
    if (auto mk = mlir::dyn_cast<RecMakeOp>(op))
      for (Value operand : mk.getPayload())
        for (Value arr :
             {arrays_.lookup(operand),
              // Slot states alone (no slices held) stay out of the
              // handle: they are ghost here, and have no handle sort.
              holdsSlices(operand.getType()) ? innerLengths_.lookup(operand)
                                             : Value()})
          if (arr) {
            std::string so = bufSort(arr.getType());
            Value h = recApply(cat(so, ".of"), {arr},
                               mlir::smt::SortType::get(ctx_, so));
            assertTerm(eq(recApply(cat(so, ".at"), {h}, arr.getType()), arr));
          }
  } else {
    for (Value r : op->getResults())
      if (auto v = havocFor(r))
        env_[r] = *v;
  }
  return true;
}

Value Encoder::exactArith(Operation *op, Value a, Value c) {
  if (mlir::isa<AddOp>(op))
    return bvBin("add", a, c);
  if (mlir::isa<SubOp>(op))
    return bvBin("sub", a, c);
  if (mlir::isa<MulOp>(op))
    return bvBin("mul", a, c);
  if (mlir::isa<DivOp>(op))
    return bvBin("sdiv", a, c);
  if (mlir::isa<BAndOp>(op))
    return bvBin("and", a, c);
  if (mlir::isa<BOrOp>(op))
    return bvBin("or", a, c);
  if (mlir::isa<BXorOp>(op))
    return bvBin("xor", a, c);
  if (mlir::isa<ShlOp>(op))
    return bvBin("shl", a, c);
  if (mlir::isa<ShrOp>(op))
    return bvBin("ashr", a, c);
  return bvBin("srem", a, c);
}

} // namespace pia::verify
