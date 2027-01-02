// Encoder's methods for branches, loops and spreads.
#include "verify/Encoder.h"

namespace pia::verify {

// Whether `c` tests a variant's tag, as a `match` arm or an error
// handler does (`#is v C`, which IRGen marks).
bool Encoder::isTagTest(Value c) {
  Operation *op = c.getDefiningOp();
  return op && op->hasAttr("pia.tag_test");
}

// A probe at the start of an arm (#685): the goal `false` under the
// arm's path condition, proved exactly when the arm cannot run.
void Encoder::probeArm(mlir::scf::IfOp ifOp, int arm) {
  goal(ObligationKind::assert_, ifOp.getOperation(), "the arm can run",
       boolConst(false), false, {}, arm);
}

// The questions about the address of an `unsafe view` that no buffer and no
// contract gives (ADR 0148): that it is 0, that it is not a multiple of what
// the elements need, or that the elements end past the last address. Each is
// proved exactly when the view is wrong on every run that gets there.
void Encoder::probePlace(ViewOp view, Value at, Value count) {
  auto asks = view->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.asks");
  if (!asks || !at || !count)
    return;
  uint64_t size = asks[0], align = asks[1];
  using P = mlir::smt::BVCmpPredicate;
  Value some = cmp(P::sgt, count, bv(0));
  Value null = eq(at, bv(0));
  Value uneven = align > 1 ? notOf(eq(bvBin("and", at, bv(align - 1)), bv(0)))
                           : boolConst(false);
  Value wrong = orOf(null, uneven);
  // The first element ends past the last address, or all of them do where
  // their number is a literal.
  APInt end = APInt::getOneBitSet(130, 64);
  APInt bytes = APInt(130, asks[2] < 0 ? 1 : asks[2]) * APInt(130, size);
  if (width_ > 64 && !bytes.isZero() && bytes.ule(end))
    wrong = orOf(wrong, cmp(P::sgt, at, bv(end - bytes)));
  auto ask = [&](Value claim, int which) {
    goal(ObligationKind::assert_, view, "the address is wrong", claim, false,
         {}, which);
  };
  ask(andOf(some, wrong), kHazard);
  ask(boolConst(false), kUnreached);
  ask(null, kNull);
  ask(uneven, kUnaligned);
}

// Whether a branch yields, as another result than `i`, a buffer kept in
// `root`.
bool Encoder::yieldedTwice(mlir::scf::YieldOp y, unsigned i, Value root) {
  for (auto [j, v] : llvm::enumerate(y.getOperands()))
    if (j != i && mlir::isa<ArrayType, SliceType>(v.getType()) &&
        rootOf(v) == root)
      return true;
  return false;
}

bool Encoder::stepIf(mlir::scf::IfOp ifOp) {
  Value c = term(ifOp.getCondition());
  if (!c) {
    for (Value r : ifOp.getResults())
      if (auto v = havocFor(r))
        env_[r] = *v;
    return true;
  }
  auto before = arrays_;
  auto innerBefore = innerLengths_;
  auto writtenBefore = heldWritten_;
  llvm::SmallVector<Value> thenYields, elseYields;
  // A buffer result: each branch's elements and length.
  llvm::SmallVector<std::pair<Value, Value>> thenBufs, elseBufs;
  auto buffers = [&](mlir::Region &r,
                     llvm::SmallVectorImpl<std::pair<Value, Value>> &out) {
    if (r.empty())
      return;
    auto y = mlir::cast<mlir::scf::YieldOp>(r.front().getTerminator());
    for (Value v : y.getOperands())
      out.push_back(mlir::isa<ArrayType, SliceType>(v.getType())
                        ? std::pair{calleeArray(v), lengths_.lookup(v)}
                        : std::pair{Value(), Value()});
  };
  // A statement `if` guards what its branches do; an `if` that yields a
  // value is an expression, whose calls are terms on every path.
  unsigned statement = ifOp.getNumResults() == 0 ? 1 : 0;
  // An `if` in a contract whose branches are code, since one calls a
  // function or compares at a type parameter, is read only under the
  // guards of the `==>`, `&&` and `||` it is the right operand of, as a
  // guarded call is (contractGuard). So its branches' goals, such as an
  // index's bounds, and their facts hold only there (#1346).
  Value guard = ifOp->hasAttr("pia.in_contract") && !spec_.contains(ifOp)
                    ? contractGuard(ifOp.getOperation())
                    : Value();
  struct PopGuard {
    std::vector<Value> &pc;
    bool held;
    ~PopGuard() {
      if (held)
        pc.pop_back();
    }
  } popGuard{pc_, bool(guard)};
  if (guard)
    pc_.push_back(guard);
  statementGuards_ += statement;
  bool arms = probes_ && isTagTest(ifOp.getCondition());
  pc_.push_back(c);
  if (arms)
    probeArm(ifOp, 0);
  bool ok = walkBlock(ifOp.getThenRegion().front(), &thenYields);
  pc_.pop_back();
  statementGuards_ -= statement;
  if (!ok)
    return false;
  buffers(ifOp.getThenRegion(), thenBufs);
  auto thenArrays = arrays_;
  auto thenInner = innerLengths_;
  arrays_ = before;
  innerLengths_ = innerBefore;
  // The else branch starts from the buffers as they were (#1227).
  auto thenWritten = std::move(heldWritten_);
  heldWritten_ = writtenBefore;
  if (!ifOp.getElseRegion().empty()) {
    statementGuards_ += statement;
    pc_.push_back(notOf(c));
    if (arms)
      probeArm(ifOp, 1);
    ok = walkBlock(ifOp.getElseRegion().front(), &elseYields);
    pc_.pop_back();
    statementGuards_ -= statement;
    if (!ok)
      return false;
    buffers(ifOp.getElseRegion(), elseBufs);
  }
  for (auto &[buffer, array] : arrays_) {
    Value t = thenArrays.lookup(buffer);
    if (t && t != array)
      array = ite(c, t, array);
  }
  // A buffer of slices' element lengths, which replacing an element in
  // one branch changes (ADR 0048).
  heldWritten_.insert(thenWritten.begin(), thenWritten.end());
  // A buffer whose slots' state one branch first asked for (#1227) was
  // in its state before the `if` on the other.
  auto heldOnly = [&](Value buffer) {
    return !holdsSlices(buffer.getType()) && !innerBefore.count(buffer);
  };
  // Only the buffers whose lengths the branches left apart are merged, in
  // program order: sorting every buffer at every `if` grew with the square
  // of the buffers a function holds, such as its default heaps (#2160).
  llvm::SmallVector<Value> apart;
  for (auto &[buffer, lens] : innerLengths_)
    if (thenInner.lookup(buffer) != lens)
      apart.push_back(buffer);
  for (Value buffer : inProgramOrder(apart)) {
    Value &lens = innerLengths_[buffer];
    Value t = thenInner.lookup(buffer);
    if (!t && heldOnly(buffer))
      t = heldBaseline(buffer, writtenBefore);
    if (t && t != lens)
      lens = ite(c, t, lens);
  }
  // A buffer the then branch made, such as a cast's view or an `out`
  // result, keeps its element lengths, which only that branch reaches,
  // so the branch's yield still says its elements are empty.
  for (Value buffer : inProgramOrder(thenInner))
    if (Value t = thenInner.lookup(buffer);
        !innerBefore.count(buffer) && !innerLengths_.count(buffer))
      innerLengths_[buffer] =
          heldOnly(buffer) ? ite(c, t, heldBaseline(buffer, writtenBefore)) : t;
  for (unsigned i = 0; i < ifOp.getNumResults(); ++i) {
    Value r = ifOp.getResult(i);
    if (mlir::isa<ArrayType, SliceType>(r.getType())) {
      // Both branches yield the same bytes: the result is those bytes,
      // with the faces they have (ADR 0130). Other buffers keep their
      // own root, which proofs that pass through such `if`s rely on.
      auto sl = mlir::dyn_cast<SliceType>(r.getType());
      auto byte = sl ? mlir::dyn_cast<IntType>(sl.getElementType()) : IntType();
      if (byte && byte.getStorageWidth() == 8 &&
          !ifOp.getElseRegion().empty()) {
        Value ty = ifOp.thenYield().getOperand(i);
        Value ey = ifOp.elseYield().getOperand(i);
        if (ty == rootBuffer(ty) && ey == rootBuffer(ey) &&
            rootBuf(ty) == rootBuf(ey) && !chosen_.contains(rootBuf(ty))) {
          Value root = rootBuf(ty);
          sameAs_[r] = root;
          if (Value len = lengths_.lookup(root))
            lengths_[r] = len;
          if (Value lens = innerLengths_.lookup(root))
            innerLengths_[r] = lens;
          env_[r] = bv(0); // a placeholder: buffers are not terms
          continue;
        }
      }
      // Either branch's buffer: its own root, whose elements are those of
      // the branch taken. A write through it would not reach the buffer
      // it views, so writes are refused (`chosen_`).
      auto [ta, tl] =
          i < thenBufs.size() ? thenBufs[i] : std::pair<Value, Value>{};
      auto [ea, el] =
          i < elseBufs.size() ? elseBufs[i] : std::pair<Value, Value>{};
      Type sort = sortOf(r.getType());
      // A branch that yields a buffer it does not know, such as the
      // payload leaves of an `Err` where the other branch builds an
      // `Ok`, yields any buffer, but the other branch's stays known
      // under its condition (#957).
      auto anyBuffer = [&](Value &a, Value &l) {
        a = declare(sort, "", false);
        l = declare(bvType(), "", false);
        assertTerm(inRange(l, indexRange()));
      };
      if (sort && ta && tl && !(ea && el))
        anyBuffer(ea, el);
      else if (sort && ea && el && !(ta && tl))
        anyBuffer(ta, tl);
      if (ta && tl && ea && el) {
        arrays_[r] = ite(c, ta, ea);
        lengths_[r] = ite(c, tl, el);
      } else if (sort) {
        arrays_[r] = declare(sort, "", false);
        Value len = declare(bvType(), "", false);
        assertTerm(inRange(len, indexRange()));
        lengths_[r] = len;
      }
      if (holdsSlices(r.getType())) {
        Value tn = i < thenBufs.size() && thenBufs[i].first
                       ? calleeInner(ifOp.thenYield().getOperand(i))
                       : Value();
        Value en = i < elseBufs.size() && elseBufs[i].first
                       ? calleeInner(ifOp.elseYield().getOperand(i))
                       : Value();
        auto anyLens = [&] {
          return declare(mlir::smt::ArrayType::get(ctx_, bvType(), bvType()),
                         "", false);
        };
        innerLengths_[r] =
            tn || en ? ite(c, tn ? tn : anyLens(), en ? en : anyLens())
                     : anyLens();
      } else if (i < thenBufs.size() && thenBufs[i].first &&
                 i < elseBufs.size() && elseBufs[i].first) {
        // Which slots of linear elements are full, from the branch taken,
        // when either branch knows (#1227).
        Value ty = ifOp.thenYield().getOperand(i);
        Value ey = ifOp.elseYield().getOperand(i);
        if (innerLengths_.count(rootOf(ty)) || innerLengths_.count(rootOf(ey)))
          innerLengths_[r] = ite(c, calleeHeld(ty), calleeHeld(ey));
      }
      // A fixed array is written as the branch's own, which it may still
      // be (#1769). So is a slice of an `inout` record that each branch left
      // as it was or gave to a call (#2620): either way it is that record's,
      // and the aliases noted below pass a write of it on to what it was.
      if ((mlir::isa<SliceType>(r.getType()) || holdsSlices(r.getType())) &&
          (ifOp.getElseRegion().empty() ||
           threadedOrigin(ifOp.thenYield().getOperand(i)) !=
               threadedOrigin(ifOp.elseYield().getOperand(i))))
        chosen_.insert(r);
      env_[r] = bv(0); // a placeholder: buffers are not terms
      aliasOf_.erase(r);
      if (!ifOp.getElseRegion().empty()) {
        Value notC = notOf(c);
        for (bool then : {true, false}) {
          Value from =
              (then ? ifOp.thenYield() : ifOp.elseYield()).getOperand(i);
          Value root = rootOf(from);
          // Two results of one buffer are one, though nothing else is
          // it; one that only the then branch knows is kept for them.
          bool twice =
              yieldedTwice(then ? ifOp.thenYield() : ifOp.elseYield(), i, root);
          if (twice && !arrays_.count(root))
            if (Value arr = thenArrays.lookup(root))
              arrays_[root] = arr;
          noteAlias(r, then ? c : notC, from, /*exact=*/true, ifOp, twice);
        }
      }
      continue;
    }
    Value t = i < thenYields.size() ? thenYields[i] : Value();
    Value e = i < elseYields.size() ? elseYields[i] : Value();
    if (t && e)
      env_[ifOp.getResult(i)] = ite(c, t, e);
    else if (auto v = havocFor(ifOp.getResult(i)))
      env_[ifOp.getResult(i)] = *v;
  }
  return true;
}

std::optional<contract::DecreasesOp> Encoder::measureOf(mlir::func::FuncOp f) {
  for (auto m : f.getBody().front().getOps<contract::DecreasesOp>())
    return m;
  return std::nullopt;
}

// Whether two functions are in one cycle of calls (markRecursiveGroups).
bool Encoder::sameRecursiveGroup(mlir::func::FuncOp a, mlir::func::FuncOp b) {
  auto ga = a->getAttrOfType<mlir::IntegerAttr>("pia.recursive_group");
  auto gb = b->getAttrOfType<mlir::IntegerAttr>("pia.recursive_group");
  return ga && gb && ga.getInt() == gb.getInt();
}

// A measure that is not negative now and smaller next time.
Value Encoder::decreasesTerm(Value now, Value next) {
  using P = mlir::smt::BVCmpPredicate;
  if (!now || !next)
    return declare(boolType(), "", false);
  // A measure of the spec-only `int` is an SMT Int (#187); a bit-vector
  // one against it is read as the Int it stands for.
  bool intNow = mlir::isa<mlir::smt::IntType>(now.getType());
  bool intNext = mlir::isa<mlir::smt::IntType>(next.getType());
  if (intNow || intNext) {
    if (!intNow)
      now = bvToInt(now);
    if (!intNext)
      next = bvToInt(next);
    using IP = mlir::smt::IntPredicate;
    return andOf(create<mlir::smt::IntCmpOp>(boolType(), IP::ge, now,
                                             intConst(APInt(64, 0))),
                 create<mlir::smt::IntCmpOp>(boolType(), IP::lt, next, now));
  }
  // Nothing else, such as a `real`, is well-founded: the goal fails.
  if (!mlir::isa<mlir::smt::BitVectorType>(now.getType()) ||
      !mlir::isa<mlir::smt::BitVectorType>(next.getType()))
    return boolConst(false);
  return andOf(cmp(P::sge, now, bv(0)), cmp(P::slt, next, now));
}

// Whether a call may write the buffer it passes as operand `i`.
bool Encoder::callWrites(mlir::func::CallOp call, unsigned i) {
  if (!mlir::isa<ArrayType, SliceType>(call.getOperand(i).getType()))
    return false;
  auto callee = calleeOf(call);
  if (!callee)
    return true;
  // A theory's abstract function has no body, and reads its arguments.
  if (callee.isExternal() && !isAbstract(callee))
    return true;
  // An `unsafe` call may have written any buffer it was given (#55).
  if (call->hasAttr("pia.unsafe"))
    return true;
  auto mods = callee.getArgAttrOfType<mlir::StringAttr>(
      i, PiaDialect::getModifiersAttrName());
  if (mods && (sema::hasModifier(mods.getValue(), "out") ||
               sema::hasModifier(mods.getValue(), "inout")))
    return true;
  // It hands back no new value for any other parameter, so only a store to
  // what one lends counts (#2180).
  return onlyLends(call, i) && calleeStores(call, i);
}

// Whether a call may write its operand `i` though it hands back no new value
// for it, as through a `mutable` parameter that is not `inout`.
bool Encoder::onlyLends(mlir::func::CallOp call, unsigned i) {
  auto callee = calleeOf(call);
  return callee && !call->hasAttr("pia.unsafe") &&
         callee.getArgAttr(i, "pia.may_write");
}

// The tracked buffers that the ops inside `loop` store to or pass to a
// call that may write them.
// The buffers a loop writes. With `heldOnly`, a buffer whose only
// stores move linear elements out of their slots goes there instead:
// such a store is of the value read, so only its slots' states change.
llvm::SmallVector<Value>
Encoder::writtenBuffers(Operation *loop, llvm::DenseSet<Value> *heldOnly) {
  llvm::SetVector<Value> out;
  llvm::SetVector<Value> movedOut;
  llvm::DenseSet<Value> stored;
  loop->walk([&](Operation *op) {
    if (auto st = mlir::dyn_cast<StoreOp>(op)) {
      if (heldOnly && movesOwner(st) && st->hasAttr("pia.moved_out"))
        movedOut.insert(rootOf(st.getBuffer()));
      else
        out.insert(rootOf(st.getBuffer()));
      stored.insert(rootOf(st.getBuffer()));
    }
    if (auto cp = mlir::dyn_cast<CopyOp>(op)) {
      out.insert(rootOf(cp.getDst()));
      stored.insert(rootOf(cp.getDst()));
    }
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
      for (unsigned i = 0; i < call.getNumOperands(); ++i)
        if (callWrites(call, i)) {
          out.insert(rootOf(call.getOperand(i)));
          if (callStores(call, i))
            stored.insert(rootOf(call.getOperand(i)));
        }
    // A collective in a loop of a spread's body lets the other
    // iterations' writes in (ADR 0086), so the loop changes the buffer.
    if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op);
        h && !h->hasAttr("pia.from_start") && !wroteNothing(h) &&
        !passedOn(h)) {
      out.insert(rootOf(h.getBuffer()));
      if (!h->hasAttr("pia.lent") || h->hasAttr("pia.cells") ||
          h->hasAttr("pia.captured"))
        stored.insert(rootOf(h.getBuffer()));
    }
  });
  addSources(loop, out, stored);
  // A write to bytes or through a face writes the others too (ADR 0130).
  for (Value b : llvm::SmallVector<Value>(out.begin(), out.end())) {
    Value bytes = b;
    if (auto f = faces_.find(b); f != faces_.end())
      bytes = f->second.bytes;
    out.insert(bytes);
    for (Value key : facesOfBytes_.lookup(bytes))
      out.insert(key);
  }
  llvm::SmallVector<Value> tracked;
  for (Value b : out)
    if (arrays_.count(b))
      tracked.push_back(b);
  for (Value b : movedOut)
    if (!out.contains(b) && arrays_.count(b))
      heldOnly->insert(b);
  return tracked;
}

// Whether a call may store to the memory of its operand `i`, as far as
// the callee's own code says. An `inout` record is handed back with new
// contents (callWrites) whether or not the callee stores to the slices in
// it: a step of an iterator moves its cursor and only reads its source,
// so another name for that source reads what it did. A callee whose code
// is not here, or is only a contract, may store to it.
bool Encoder::callStores(mlir::func::CallOp call, unsigned i) {
  return callWrites(call, i) && calleeStores(call, i);
}

bool Encoder::calleeStores(mlir::func::CallOp call, unsigned i) {
  return call->hasAttr("pia.unsafe") || storesThrough(calleeOf(call), i);
}

// Whether `h` says that a call may have written the buffer, by another name,
// though the callee's code stores to nothing that it is lent (#2180).
bool Encoder::wroteNothing(contract::HavocOthersOp h) {
  auto by = h->getAttrOfType<mlir::FlatSymbolRefAttr>("pia.written_by");
  mlir::func::FuncOp f = by ? funcNamed(by.getAttr()) : mlir::func::FuncOp();
  if (!f)
    return false;
  for (unsigned i = 0; i < f.getNumArguments(); ++i)
    if (f.getArgAttr(i, "pia.may_write") && storesThrough(f, i))
      return false;
  return true;
}

bool Encoder::storesThrough(mlir::func::FuncOp f, unsigned i) {
  // An array in a frame is the frame's own, a value that a step returns
  // anew, so another name for it reads what it did too.
  if (f && f.getArgAttr(i, "pia.stores_nothing"))
    return false;
  if (!f || f.isExternal() || f->hasAttr(PiaDialect::getImportAttrName()) ||
      f->hasAttr("pia.extern") || f->hasAttr("pia.proxy") ||
      f->hasAttr("pia.reference") || f->hasAttr("pia.requirement"))
    return true;
  // A recursive call, met while its callee is being read, may store. The
  // answers found on the way depend on where the search began, so only
  // the first question's is shared: it is the same in every run.
  bool first = stores_.empty();
  if (first)
    if (std::optional<bool> known = scan_.stores.find({f, i}))
      return *known;
  auto [it, fresh] = stores_.try_emplace({f, i}, true);
  if (!fresh)
    return it->second;
  bool stores = storesTo(f.getArgument(i));
  stores_[{f, i}] = stores;
  if (first) {
    scan_.stores.add({f, i}, stores);
    stores_.clear();
  }
  return stores;
}

// Whether the code that reads `b`, or a view of it, may store to it.
bool Encoder::storesTo(Value b) {
  llvm::DenseSet<Value> seen;
  llvm::SmallVector<Value> todo{b};
  auto follow = [&](mlir::ValueRange values) {
    llvm::copy_if(values, std::back_inserter(todo), [](Value v) {
      return mlir::isa<ArrayType, SliceType>(v.getType());
    });
  };
  while (!todo.empty()) {
    Value v = todo.pop_back_val();
    if (!seen.insert(v).second)
      continue;
    for (mlir::OpOperand &use : v.getUses()) {
      Operation *u = use.getOwner();
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(u)) {
        if (callStores(call, use.getOperandNumber()))
          return true;
        follow(call.getResults());
      } else if (u->hasTrait<mlir::OpTrait::IsTerminator>()) {
        if (Operation *outer = u->getParentOp();
            !mlir::isa<mlir::func::FuncOp>(outer)) {
          follow(outer->getResults());
          for (mlir::Region &region : outer->getRegions())
            follow(region.getArguments());
        }
      } else if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(u)) {
        follow(u->getResults());
        for (mlir::Region &region : u->getRegions())
          follow(region.getArguments());
      } else if (mlir::isa<SliceOp, LoadOp>(u)) {
        // A slice read from an element views memory that was lent with it.
        follow(u->getResults());
      } else if (auto copy = mlir::dyn_cast<CopyOp>(u);
                 copy && copy.getDst() != v) {
        continue; // read
      } else if (!mlir::isa<LenOp, contract::OldOp>(u)) {
        return true; // a store, an address, or an op not known here
      }
    }
  }
  return false;
}

// Adds the buffers from before `loop` that a buffer written in it may be:
// what a loop carries started as one, an `if` yields one of its
// branches', and a call may hand back the slice it was given.
// Only for a buffer in `stored`: one a call hands back without a store to it
// is new, but its memory is as it was (callStores).
void Encoder::addSources(Operation *loop, llvm::SetVector<Value> &out,
                         const llvm::DenseSet<Value> &stored) {
  llvm::SmallVector<Value> todo;
  llvm::copy_if(out, std::back_inserter(todo),
                [&](Value b) { return stored.contains(b); });
  llvm::DenseSet<Value> seen;
  auto add = [&](mlir::ValueRange from) {
    for (Value v : from)
      if (mlir::isa<ArrayType, SliceType>(v.getType()))
        todo.push_back(rootOf(v));
  };
  while (!todo.empty()) {
    Value b = todo.pop_back_val();
    if (!seen.insert(b).second)
      continue;
    if (arrays_.count(b) && !out.contains(b) &&
        (faces_.count(b) || usedAfter(b, loop)))
      out.insert(b);
    if (auto f = faces_.find(b); f != faces_.end()) {
      todo.push_back(f->second.bytes);
      continue;
    }
    if (auto it = aliasOf_.find(b); it != aliasOf_.end())
      for (const Alias &a : it->second)
        todo.append(a.roots.begin(), a.roots.end());
    Operation *def = b.getDefiningOp();
    if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(b))
      def = arg.getOwner()->getParentOp();
    if (auto f = mlir::dyn_cast_or_null<mlir::scf::ForOp>(def)) {
      add(f.getInitArgs());
      add(f.getBody()->getTerminator()->getOperands());
    } else if (auto w = mlir::dyn_cast_or_null<mlir::scf::WhileOp>(def)) {
      add(w.getInits());
      add(w.getConditionOp().getArgs());
      add(w.getYieldOp()->getOperands());
    } else if (auto i = mlir::dyn_cast_or_null<mlir::scf::IfOp>(def)) {
      unsigned k = mlir::cast<mlir::OpResult>(b).getResultNumber();
      add(i.thenYield().getOperand(k));
      if (!i.getElseRegion().empty())
        add(i.elseYield().getOperand(k));
    } else if (auto call = mlir::dyn_cast_or_null<mlir::func::CallOp>(def)) {
      if (mlir::isa<SliceType>(b.getType()))
        if (Value from = threadedFrom(
                call, mlir::cast<mlir::OpResult>(b).getResultNumber()))
          add(from);
    }
  }
}

// Whether the buffer `b`, which `loop` carries or hands on, may be the one it
// started from at place `j`. Its rounds hand each place on to the
// next, so a loop that keeps two apart does not mix them; what it cannot
// follow back to a place may be any (#2180).
bool Encoder::mayStartAs(Value b, unsigned j, Operation *loop) {
  llvm::DenseSet<Value> seen;
  llvm::SmallVector<Value> todo{b};
  auto add = [&](mlir::ValueRange from) {
    for (Value v : from)
      if (mlir::isa<ArrayType, SliceType>(v.getType()))
        todo.push_back(v);
  };
  while (!todo.empty()) {
    Value v = todo.pop_back_val();
    if (!seen.insert(v).second)
      continue;
    auto arg = mlir::dyn_cast<mlir::BlockArgument>(v);
    Operation *def = arg ? arg.getOwner()->getParentOp() : v.getDefiningOp();
    if (!loop->isAncestor(def))
      return true;
    unsigned k = arg ? arg.getArgNumber()
                     : mlir::cast<mlir::OpResult>(v).getResultNumber();
    if (auto f = mlir::dyn_cast<mlir::scf::ForOp>(def)) {
      if (arg)
        k -= f.getNumInductionVars();
      if (def == loop && k == j)
        return true;
      if (def != loop)
        add(f.getInitArgs()[k]);
      add(f.getYieldedValues()[k]);
    } else if (auto w = mlir::dyn_cast<mlir::scf::WhileOp>(def)) {
      if (!arg || arg.getOwner() == w.getAfterBody()) {
        add(w.getConditionOp().getArgs()[k]);
        continue;
      }
      if (def == loop && k == j)
        return true;
      if (def != loop)
        add(w.getInits()[k]);
      add(w.getYieldOp()->getOperand(k));
    } else if (auto i = mlir::dyn_cast<mlir::scf::IfOp>(def)) {
      add(i.thenYield().getOperand(k));
      add(i.elseYield().getOperand(k));
    } else if (auto slice = mlir::dyn_cast<SliceOp>(def)) {
      add(slice.getBuffer());
    } else if (auto call = mlir::dyn_cast<mlir::func::CallOp>(def)) {
      // It may hand back any buffer it was given, or one an element holds.
      for (Value from : call.getOperands())
        if (holdsSlices(from.getType()))
          return true;
      add(call.getOperands());
    } else if (!mlir::isa<EmptyOp>(def)) {
      return true;
    }
  }
  return false;
}

// Records that each buffer in `now`, which `loop` carries or hands on,
// may be one the loop started from.
void Encoder::noteCarried(mlir::ValueRange now, mlir::ValueRange inits,
                          Operation *loop) {
  for (Value b : now)
    if (mlir::isa<ArrayType, SliceType>(b.getType()))
      aliasOf_.erase(b);
  for (auto [j, init] : llvm::enumerate(inits)) {
    if (!mlir::isa<ArrayType, SliceType>(init.getType()))
      continue;
    Value root = rootOf(init);
    bool twice = false;
    for (auto [k, other] : llvm::enumerate(inits))
      twice |= k != j && mlir::isa<ArrayType, SliceType>(other.getType()) &&
               rootOf(other) == root;
    for (Value b : now)
      if (b.getType() == init.getType() && mayStartAs(b, j, loop))
        noteAlias(b, Value(), init, mlir::isa<ArrayType>(b.getType()), loop,
                  twice);
  }
}

void Encoder::havocBuffers(llvm::ArrayRef<Value> buffers,
                           const llvm::DenseSet<Value> &heldOnly) {
  for (Value b : buffers)
    havocArray(b);
  // Their contents stay; which slots are full is any.
  for (Value b : inProgramOrder(heldOnly)) {
    Value held = heldOf(b);
    innerLengths_[b] = declare(held.getType(), "", false);
    slotsChanged(b);
  }
}

// A predicate that cannot be encoded is an unknown bool, so a goal on it
// fails and assuming it assumes nothing.
Value Encoder::demandPredicate(Value p, Demand &d) {
  if (Value t = demand(p, d))
    return t;
  return declare(boolType(), "", false);
}

// How much of its range an element needs: none where it is only tested
// for equality, whose answer its range cannot change; only its lower
// bound, 0, where it is unsigned and only compared, since its upper
// bound matters where arithmetic on it could pass the bit-vector's
// width, as `pos.[k] + 1` can. With both bounds on every element, a B+
// tree precondition (BtreeInsert.pia's routes_by) timed out, and with
// them on equalities Linalg's matmul cost 5x as much.
Value Encoder::elementRange(LoadOp ld, Value x, IntType it) {
  auto compared = [&](bool equality) {
    return llvm::all_of(ld->getUsers(), [&](Operation *u) {
      auto c = mlir::dyn_cast<CmpOp>(u);
      return c && (!equality || c.getPredicate() == CmpPredicate::eq ||
                   c.getPredicate() == CmpPredicate::ne);
    });
  };
  if (compared(true))
    return Value();
  if (it.getLo().isZero() && compared(false))
    return cmp(mlir::smt::BVCmpPredicate::sle, bv(0), x);
  return inRange(x, it);
}

// Whether a load is an argument of a call. A callee's postcondition
// quantifies over its parameter's type, `forall (x : usize). p a x = old
// (p a x)`, so it says nothing of an element out of that range: after an
// iteration, such an element needs its range to meet the frame, where
// one only compared or computed with is bounded by the invariant assumed
// before the iteration (#1111).
bool Encoder::feedsCall(LoadOp ld) {
  return llvm::any_of(ld->getUsers(), [](Operation *u) {
    return mlir::isa<mlir::func::CallOp>(u);
  });
}

// Erases an op of the query, and forgets the goal versions in it or of
// it, so that no later op at the same address finds a stale one.
void Encoder::eraseTerm(Operation *op) {
  op->walk([&](Operation *in) {
    for (Value r : in->getResults()) {
      if (Value g = goalVersion_.lookup(r)) {
        plainVersion_.erase(g);
        goalVersion_.erase(r);
      }
      if (Value q = plainVersion_.lookup(r)) {
        goalVersion_.erase(q);
        plainVersion_.erase(r);
      }
      unshown_.erase(r);
    }
  });
  op->erase();
}

// `t` as a goal: each `forall` in it where it is not negated is its goal
// version, and so is each application of a spec function with one in its
// body (showByBody).
Value Encoder::goalTerm(Value t) {
  if (Value g = goalVersion_.lookup(t))
    return g;
  Operation *def = t.getDefiningOp();
  if (auto i = mlir::dyn_cast_or_null<mlir::smt::ImpliesOp>(def)) {
    Value c = goalTerm(i.getRhs());
    return c == i.getRhs() ? t : implies(i.getLhs(), c);
  }
  if (mlir::isa_and_nonnull<mlir::smt::AndOp, mlir::smt::OrOp>(def)) {
    llvm::SmallVector<Value> parts;
    bool changed = false;
    for (Value o : def->getOperands()) {
      parts.push_back(goalTerm(o));
      changed = changed || parts.back() != o;
    }
    if (!changed)
      return t;
    if (mlir::isa<mlir::smt::AndOp>(def))
      return create<mlir::smt::AndOp>(boolType(), parts);
    return create<mlir::smt::OrOp>(boolType(), parts);
  }
  return t;
}

// Whether goalTerm visits a term of `t` that `is` holds of.
bool Encoder::goalHas(Value t, llvm::function_ref<bool(Value)> is) {
  if (is(t))
    return true;
  Operation *def = t.getDefiningOp();
  if (auto i = mlir::dyn_cast_or_null<mlir::smt::ImpliesOp>(def))
    return goalHas(i.getRhs(), is);
  if (mlir::isa_and_nonnull<mlir::smt::AndOp, mlir::smt::OrOp>(def))
    return llvm::any_of(def->getOperands(),
                        [&](Value o) { return goalHas(o, is); });
  return false;
}

bool Encoder::hasUnshown(Value t) const {
  return !unshown_.empty() &&
         goalHas(t, [&](Value v) { return unshown_.contains(v); });
}

// Erases `root`, which nothing uses, and each op of the same block that
// nothing uses once it is gone: the goal version's terms in the plain
// encoding, and the plain ones in the goal version.
void Encoder::dropFrom(Value root) {
  Operation *top = root.getDefiningOp();
  mlir::Block *block = top->getBlock();
  llvm::SmallVector<Operation *> work{top};
  while (!work.empty()) {
    Operation *o = work.pop_back_val();
    if (!o->use_empty())
      continue;
    llvm::SmallVector<Operation *> operands;
    for (Value v : o->getOperands())
      if (Operation *def = v.getDefiningOp();
          def && def->getBlock() == block && !llvm::is_contained(work, def) &&
          !llvm::is_contained(operands, def))
        operands.push_back(def);
    eraseTerm(o);
    work.append(operands);
  }
}

Value Encoder::demandInvariant(Value p, Demand &d, Value &plain) {
  bool saved = clampLoads_;
  int savedDepth = clampDepth_;
  auto savedRanges = std::move(loadRanges_);
  loadRanges_.clear();
  clampLoads_ = true;
  clampDepth_ = quantifierDepth_;
  Value t = demandPredicate(p, d);
  clampLoads_ = saved;
  clampDepth_ = savedDepth;
  plain = t;
  if (t)
    for (Value r : loadRanges_)
      t = implies(r, t);
  loadRanges_ = std::move(savedRanges);
  return t;
}

// The root's cell `c` counted from the view's start and the first tile's.
Value Encoder::fromView(const Shares &s, Value c) {
  for (Value from : {s.start, s.base})
    if (from)
      c = bvBin("sub", c, from);
  return c;
}

// Null when a buffer is not tracked cell by cell, as a cast view is not.
std::optional<Encoder::Shares> Encoder::sharesOf(contract::HavocOthersOp h) {
  Shares out;
  // Where a view starts in its root; null for a whole buffer.
  auto startOf = [&](Value b, Value &start) {
    Value root = rootOf(b);
    if (same(b) == root)
      return true;
    if (!arrays_.count(root) || faces_.count(root))
      return false;
    start = elementIndex(b, bv(0), views_);
    return bool(start);
  };
  if (!startOf(h.getBuffer(), out.start))
    return std::nullopt;
  if (out.start && !(out.len = lengths_.lookup(h.getBuffer())))
    return std::nullopt;
  if (h.getOwner()) {
    out.owner = arrays_.lookup(rootOf(h.getOwner()));
    if (!out.owner || !startOf(h.getOwner(), out.ownerStart))
      return std::nullopt;
  }
  for (auto [given, into] :
       {std::pair{h.getBase(), &out.base}, std::pair{h.getSize(), &out.size},
        std::pair{h.getLead(), &out.lead}})
    if (given && !(*into = term(given)))
      return std::nullopt;
  return out;
}

// After a spread over lo .. hi: an iteration writes only the cells it
// owns, so every cell of a written buffer that no iteration of the range
// owns holds what it held before the loop. Without this, a spread over
// part of a buffer would lose the rest of it (ADR 0068, section 9). The
// spread's own HavocOthersOps at the start of the body name each written
// buffer, or view of one, and its owner array. A buffer written through
// several views keeps the cells that no view gives to an iteration.
void Encoder::keepUnowned(mlir::Block &body, Value lb, Value ub,
                          const llvm::DenseMap<Value, Value> &before) {
  using P = mlir::smt::BVCmpPredicate;
  llvm::MapVector<Value, llvm::SmallVector<std::optional<Shares>>> written;
  for (Operation &op : body) {
    auto h = mlir::dyn_cast<contract::HavocOthersOp>(op);
    if (h && h->hasAttr("pia.from_start"))
      written[rootOf(h.getBuffer())].push_back(sharesOf(h));
  }
  for (const auto &entry : written) {
    Value root = entry.first;
    const auto &views = entry.second;
    Value cur = arrays_.lookup(root), old = before.lookup(root);
    Value len = lengths_.lookup(root);
    if (!cur || !old || !len || llvm::is_contained(views, std::nullopt))
      continue;
    auto at = mlir::cast<mlir::smt::ArrayType>(cur.getType());
    assume(forallIndex([&](Value c) {
      Value in = andOf(cmp(P::sge, c, bv(0)), cmp(P::slt, c, len));
      Value kept = in;
      for (const std::optional<Shares> &view : views) {
        Value owned = view->ownedIn(*this, c, lb, ub);
        kept = andOf(kept, notOf(andIf(view->inView(*this, c), owned)));
      }
      return implies(
          kept,
          eq(create<mlir::smt::ArraySelectOp>(at.getRangeType(), cur, c),
             create<mlir::smt::ArraySelectOp>(at.getRangeType(), old, c)));
    }));
  }
}

// Whether a loop bound can be negative: only a signed `for` bound can.
bool Encoder::mayBeNegative(Value bound) {
  auto t = bound.getDefiningOp<ToIndexOp>();
  if (!t)
    return false;
  return valueRange(t.getInput()).first.isNegative();
}

// The length `b` shares with an earlier one of `group`, whose place
// `shares` gives for each, or null.
Value Encoder::sharedLength(Value b, mlir::ValueRange group,
                            mlir::Attribute shares) {
  auto of = mlir::dyn_cast_or_null<mlir::DenseI64ArrayAttr>(shares);
  if (!of || of.size() != int64_t(group.size()))
    return {};
  size_t i = llvm::find(group, b) - group.begin();
  if (i == group.size() || of[i] < 0)
    return {};
  return lengths_.lookup(group[of[i]]);
}

// A buffer a loop carries is a new one in an arbitrary iteration, whose
// contents and length the invariants say what they know of. A fixed
// array's length is its type's, whatever the body did to it (#1756). The
// field buffers of a slice of records have one length: `shares`, an
// attribute of the loop, names for each of `group` the one whose length it
// has (#2001).
// Whether `v`, an argument or a result of a loop, is the same in two runs of
// the function that are told the same (Gen::markPublic). A while's condition
// may pass on another value than it was given, so what it carries is meant.
bool Encoder::isCarriedPublic(Value v) {
  Operation *loop;
  unsigned k;
  if (auto a = mlir::dyn_cast<mlir::BlockArgument>(v)) {
    loop = a.getOwner()->getParentOp();
    k = a.getArgNumber();
    if (auto l = mlir::dyn_cast<mlir::scf::ForOp>(loop))
      k -= l.getNumInductionVars();
    else if (auto w = mlir::dyn_cast<mlir::scf::WhileOp>(loop);
             !w || a.getOwner() != w.getBeforeBody())
      return false;
  } else {
    loop = v.getDefiningOp();
    k = mlir::cast<mlir::OpResult>(v).getResultNumber();
    if (!mlir::isa<mlir::scf::ForOp>(loop))
      return false;
  }
  auto marks =
      loop->getAttrOfType<mlir::DenseBoolArrayAttr>("pia.public_carried");
  return marks && k < marks.size() && marks[k];
}

// A value of a loop's that is any its type allows, for an arbitrary
// iteration or after the last.
std::optional<Value> Encoder::carriedAny(Value v) {
  std::optional<Value> any = havocFor(v);
  if (any && isCarriedPublic(v))
    bothRuns_.insert(*any);
  return any;
}

void Encoder::freshBuffer(Value b, mlir::ValueRange group,
                          mlir::Attribute shares) {
  Type sort = sortOf(b.getType());
  if (!sort)
    return;
  arrays_[b] = declare(sort, "", false);
  if (isCarriedPublic(b))
    bothRuns_.insert(arrays_[b]);
  if (auto a = mlir::dyn_cast<ArrayType>(b.getType())) {
    lengths_[b] = bv(APInt(64, a.getLength()));
  } else if (Value of = sharedLength(b, group, shares)) {
    lengths_[b] = of;
  } else {
    Value len = declare(bvType(), "", false);
    assertTerm(inRange(len, indexRange()));
    lengths_[b] = len;
    bothRuns_.insert(len);
  }
  if (holdsSlices(b.getType()))
    innerLengths_[b] =
        declare(mlir::smt::ArrayType::get(ctx_, bvType(), bvType()), "", false);
}

bool Encoder::stepFor(mlir::scf::ForOp forOp) {
  using P = mlir::smt::BVCmpPredicate;
  Value lb = term(forOp.getLowerBound()), ub = term(forOp.getUpperBound());
  Value st = term(forOp.getStep());
  llvm::SmallVector<Value> inits;
  // A buffer a loop carries, such as the memory of an allocator it
  // passes on from call to call, has no term: it is tracked by its
  // contents and length, which `at` reads from the value carried.
  auto isBuffer = [](Value v) {
    return mlir::isa<ArrayType, SliceType>(v.getType());
  };
  for (Value v : forOp.getInitArgs()) {
    inits.push_back(term(v));
    if (isBuffer(v) && arrays_.count(v) && lengths_.count(v))
      inits.back() = bv(0); // a placeholder: buffers are not terms
  }
  if (!lb || !ub || !st || llvm::is_contained(inits, Value()))
    return skipLoop(forOp);
  mlir::Block &body = *forOp.getBody();
  auto invariants = loopOps<contract::InvariantOp>(body);
  auto measures = loopOps<contract::DecreasesOp>(body);
  auto stepConst =
      forOp.getStep().getDefiningOp<mlir::arith::ConstantIndexOp>();
  if (!stepConst) {
    bool nonzero = false;
    if (auto t = forOp.getStep().getDefiningOp<ToIndexOp>()) {
      Interval r = valueRange(t.getInput());
      nonzero = r.first.sgt(APInt(kRangeBits, 0)) ||
                r.second.slt(APInt(kRangeBits, 0));
    }
    goal(ObligationKind::nonzero, forOp, "the step is not zero",
         notOf(eq(st, bv(0))), nonzero);
    if (done_)
      return false;
  }
  // The values the body's arguments take at iteration `i`: `carried`
  // are their terms, and `from` the values they come from, whose
  // buffers' contents and lengths a carried buffer has.
  auto at = [&](Value i, llvm::ArrayRef<Value> carried, mlir::ValueRange from) {
    Demand d;
    d.values[forOp.getInductionVar()] = i;
    if (maybeOutsideIndex(forOp.getLowerBound()) ||
        maybeOutsideIndex(forOp.getUpperBound()) ||
        maybeOutsideIndex(forOp.getStep()))
      d.computed.insert(forOp.getInductionVar());
    d.arrays = arrays_;
    d.lengths = lengths_;
    for (auto [arg, v, src] :
         llvm::zip(forOp.getRegionIterArgs(), carried, from)) {
      if (isBuffer(arg)) {
        if (Value a = arrays_.lookup(src))
          d.arrays[arg] = a;
        if (Value l = lengths_.lookup(src))
          d.lengths[arg] = l;
        // A buffer of slices brings its element lengths too, so a spec
        // of it is the same term on entry as before the loop (#965).
        if (Value l = innerLengths_.lookup(src))
          d.inner[arg] = l;
        else if (!holdsSlices(arg.getType()) && arrays_.count(src))
          // Its slots' states, so an invariant that tests them speaks
          // of the value carried, after the loop too (#1141).
          d.inner[arg] = heldOf(src);
        continue;
      }
      if (v) {
        d.values[arg] = v;
        // On a path that does not reach the loop, or its back edge, what
        // is carried may be outside its type (#1843).
        // The invariant is proved, and what it calls is unfolded, on that
        // path: guarded by it, a call of the invariant's is the term the
        // body's own calls are, where the value held to its type is
        // another (#1881). A spec function's proof has no such goals.
        if (maybeOutside(src)) {
          d.computed.insert(arg);
          if (Value path = isSpecFunction(fn_) ? Value() : typedOn(src)) {
            d.onPath.insert(arg);
            d.path = path;
          }
        }
      }
    }
    // `old` inside reads the memory on entry, as it does outside.
    d.oldArrays = entryArrays_;
    d.envOutside = forOp;
    return d;
  };

  for (auto inv : invariants) {
    Demand d = at(lb, inits, forOp.getInitArgs());
    Value plain;
    llvm::SaveAndRestore<Edge> edge(edge_, Edge::Entry);
    Value t = demandInvariant(inv.getPredicate(), d, plain);
    assumeAs_ = plain;
    goal(ObligationKind::invariant, inv, "the loop invariant holds on entry", t,
         false);
    assumeAs_ = {};
    if (done_)
      return false;
  }

  // One arbitrary iteration. Its assumptions hold under a fresh guard, so
  // they say nothing about the code after the loop.
  auto beforeArrays = arrays_;
  // A spread's iteration starts with its own cells as they were before
  // the loop (ADR 0060): no other iteration writes them.
  if (forOp->hasAttr("pia.spread"))
    spreadBefore_ = beforeArrays;
  llvm::DenseSet<Value> heldOnly;
  auto written = writtenBuffers(forOp, &heldOnly);
  // For the core file: what an iteration starts with and leaves.
  LoopTerms says{forOp, {}, {}, {}, {}, {}};
  llvm::SmallVector<Value> firsts, starts, nexts;
  if (trackSteps_) {
    says.path = pathCondition();
    says.enter = lastAssert_;
    firsts = carriedTerms(inits, forOp.getInitArgs(), written);
  }
  Value i = declare(bvType(), "", false);
  // Two runs that are told the same take the same turns: that a secret
  // bounds no loop is what the check of the object says.
  bothRuns_.insert(i);
  if (forOp->hasAttr("pia.spread") && target_ >= 0)
    spreadStart_[i] = i.getDefiningOp();
  Value iteration = andOf(declare(boolType(), "", false),
                          andOf(cmp(P::sle, lb, i), cmp(P::slt, i, ub)));
  if (!stepConst || stepConst.value() != 1)
    iteration =
        andOf(iteration, eq(bvBin("srem", bvBin("sub", i, lb), st), bv(0)));
  pc_.push_back(iteration);
  ++statementGuards_;
  env_[forOp.getInductionVar()] = i;
  for (Value arg : forOp.getRegionIterArgs())
    if (auto v = carriedAny(arg))
      env_[arg] = *v;
  mlir::Attribute carried = forOp->getAttr("pia.carried_lengths");
  for (Value arg : forOp.getRegionIterArgs())
    if (isBuffer(arg))
      freshBuffer(arg, forOp.getRegionIterArgs(), carried);
  noteCarried(forOp.getRegionIterArgs(), forOp.getInitArgs(), forOp);
  havocBuffers(written, heldOnly);
  if (trackSteps_) {
    says.round = pathCondition();
    llvm::SmallVector<Value> now;
    for (Value arg : forOp.getRegionIterArgs())
      now.push_back(env_.lookup(arg));
    starts = carriedTerms(now, forOp.getRegionIterArgs(), written);
  }
  // Recognize unit-step additive float reductions under `@fp(reassoc)`
  // (ADR 0038, step 4): an f32/f64 iter_arg initialized to 0.0 whose only
  // runtime use in the body is `s + term` (or `s - term`) yielded back.
  auto savedReductions = reassocReductions_;
  if (floatReals_ && stepConst && stepConst.value() == 1) {
    Operation *termOp = body.getTerminator();
    bool lbIsZero = false;
    if (auto c = lb.getDefiningOp<mlir::smt::BVConstantOp>())
      lbIsZero = c.getValue().getValue().isZero();
    Value tripCount;
    for (auto [idx, arg] : llvm::enumerate(forOp.getRegionIterArgs())) {
      if (!mlir::isa<mlir::FloatType>(arg.getType()))
        continue;
      auto initC =
          forOp.getInitArgs()[idx].getDefiningOp<mlir::arith::ConstantOp>();
      if (!initC)
        continue;
      auto initF = mlir::dyn_cast<mlir::FloatAttr>(initC.getValue());
      if (!initF || !initF.getValue().isZero())
        continue;
      if (idx >= termOp->getNumOperands())
        continue;
      Value yielded = termOp->getOperand(idx);
      Operation *redOp = yielded.getDefiningOp();
      if (!redOp || redOp->getBlock() != &body || !hasReassoc(redOp) ||
          !mlir::isa<mlir::arith::AddFOp, mlir::arith::SubFOp>(redOp))
        continue;
      unsigned accIdx = 2;
      bool isSub = mlir::isa<mlir::arith::SubFOp>(redOp);
      if (redOp->getOperand(0) == arg)
        accIdx = 0;
      else if (!isSub && redOp->getOperand(1) == arg)
        accIdx = 1;
      else
        continue;
      bool cleanArg = true;
      for (mlir::OpOperand &u : arg.getUses()) {
        if (u.getOwner() == redOp)
          continue;
        if (!isGhostOp(u.getOwner())) {
          cleanArg = false;
          break;
        }
      }
      bool cleanYield = true;
      for (mlir::OpOperand &u : yielded.getUses()) {
        if (u.getOwner() == termOp && u.getOperandNumber() == idx)
          continue;
        if (!isGhostOp(u.getOwner())) {
          cleanYield = false;
          break;
        }
      }
      if (cleanArg && cleanYield) {
        if (!tripCount)
          tripCount = toReal(bvToInt(lbIsZero ? ub : bvBin("sub", ub, lb)));
        reassocReductions_[redOp] = {tripCount, accIdx, isSub};
      }
    }
  }
  llvm::SmallVector<Value> yields;
  bool ok = walkBlock(body, &yields);
  reassocReductions_ = std::move(savedReductions);
  if (ok) {
    if (trackSteps_) {
      nexts =
          carriedTerms(yields, body.getTerminator()->getOperands(), written);
      says.again = lastAssert_;
    }
    Value next = bvBin("add", i, st);
    for (auto inv : invariants) {
      Demand d = at(next, yields, body.getTerminator()->getOperands());
      afterIteration_ = true;
      edge_ = Edge::After;
      goal(ObligationKind::invariant, inv,
           "the loop invariant holds after each iteration",
           demandPredicate(inv.getPredicate(), d), false);
      afterIteration_ = false;
      edge_ = Edge::None;
      if (done_)
        break;
    }
    for (auto m : measures) {
      if (done_)
        break;
      Demand d = at(next, yields, body.getTerminator()->getOperands());
      goal(ObligationKind::decreases, m, "the measure decreases",
           decreasesTerm(term(m.getMeasure()), demand(m.getMeasure(), d)),
           false);
    }
  }
  pc_.pop_back();
  --statementGuards_;
  if (!ok || done_)
    return false;

  // After the loop: `i` has passed `ub` by less than one step, or the
  // loop never ran.
  arrays_ = beforeArrays;
  havocBuffers(written, heldOnly);
  if (forOp->hasAttr("pia.spread"))
    keepUnowned(body, lb, ub, beforeArrays);
  llvm::SmallVector<Value> results;
  for (Value r : forOp.getResults()) {
    if (isBuffer(r))
      freshBuffer(r, forOp.getResults(), carried);
    auto v = carriedAny(r);
    if (v)
      env_[r] = *v;
    results.push_back(v ? *v : Value());
  }
  noteCarried(forOp.getResults(), forOp.getInitArgs(), forOp);
  if (trackSteps_) {
    noteCarriedTerms(says, starts, firsts, nexts,
                     carriedTerms(results, forOp.getResults(), written));
    loops_.push_back(std::move(says));
  }
  Value exit = declare(bvType(), "", false);
  bothRuns_.insert(exit);
  Value ran = cmp(P::slt, lb, ub);
  assume(implies(notOf(ran), eq(exit, lb)));
  // `exit - ub < st` wraps when `ub` is negative and `exit` large, which
  // leaves `exit` unbounded (#888), so a loop whose upper bound can be
  // negative says `exit < ub + st`, which cannot wrap since the bounds
  // fit in 64 bits. Other loops keep the query they had.
  Value past = mayBeNegative(forOp.getUpperBound())
                   ? cmp(P::slt, exit, bvBin("add", ub, st))
                   : cmp(P::slt, bvBin("sub", exit, ub), st);
  assume(implies(ran,
                 andOf(andOf(cmp(P::sge, exit, ub), past),
                       eq(bvBin("srem", bvBin("sub", exit, lb), st), bv(0)))));
  // With a step of one that is `exit = ub`, said outright in a function
  // with a cost bound (ADR 0062): its bounds multiply loop variables, as
  // in `spent iterations <= i * m`, and Z3 bit-blasts two products it
  // cannot tell are equal rather than derive `exit = ub` first. Other
  // functions keep the query they had.
  if (stepConst && stepConst.value() == 1 &&
      (fn_->hasAttr("pia.costs") || floatReals_)) {
    // When the bounds' ranges say the loop cannot run backwards, as in
    // `0..n`, it is `exit = ub` whether or not the loop ran, which Z3
    // substitutes.
    auto range = [](Value index) -> std::optional<Interval> {
      if (auto t = index.getDefiningOp<ToIndexOp>())
        return valueRange(t.getInput());
      return std::nullopt;
    };
    auto lr = range(forOp.getLowerBound()), ur = range(forOp.getUpperBound());
    if (lr && ur && ur->first.sge(lr->second))
      assume(eq(exit, ub));
    else
      assume(implies(ran, eq(exit, ub)));
  }
  for (auto inv : invariants) {
    llvm::SaveAndRestore<Edge> edge(edge_, Edge::Exit);
    Demand d = at(exit, results, forOp.getResults());
    if (Value p = demand(inv.getPredicate(), d))
      assumeInvariant(inv, p);
  }
  return true;
}

// For the core file: the terms of what a loop carries, where its values are
// `from` and have the terms `terms`, and of the contents of the buffers it
// writes. A buffer has two, of its contents and its length.
llvm::SmallVector<Value> Encoder::carriedTerms(llvm::ArrayRef<Value> terms,
                                               mlir::ValueRange from,
                                               llvm::ArrayRef<Value> written) {
  llvm::SmallVector<Value> out;
  for (auto [v, src] : llvm::zip(terms, from))
    if (mlir::isa<ArrayType, SliceType>(src.getType()))
      out.append({arrays_.lookup(src), lengths_.lookup(src)});
    else
      out.append({v, Value()});
  for (Value v : written)
    out.push_back(arrays_.lookup(v));
  return out;
}

// Notes in `says` each value for which an iteration and the code after the
// loop have a constant.
void Encoder::noteCarriedTerms(LoopTerms &says, llvm::ArrayRef<Value> starts,
                               llvm::ArrayRef<Value> firsts,
                               llvm::ArrayRef<Value> nexts,
                               llvm::ArrayRef<Value> ends) {
  auto constant = [](Value v) {
    return v && v.getDefiningOp<mlir::smt::DeclareFunOp>();
  };
  for (auto [at, first, next, left] :
       llvm::zip_equal(starts, firsts, nexts, ends))
    if (constant(at) && constant(left) && first && next)
      says.carried.push_back({at, first, next, left});
}

bool Encoder::stepWhile(mlir::scf::WhileOp w) {
  // A buffer the loop carries, such as a record's lease that the body
  // changes, has no term: it is tracked by its contents and lengths, as
  // in stepFor (#963).
  auto isBuffer = [](Value v) {
    return mlir::isa<ArrayType, SliceType>(v.getType());
  };
  llvm::SmallVector<Value> inits;
  for (Value v : w.getInits()) {
    inits.push_back(term(v));
    if (isBuffer(v) && arrays_.count(v) && lengths_.count(v))
      inits.back() = bv(0); // a placeholder: buffers are not terms
  }
  if (llvm::is_contained(inits, Value()))
    return skipLoop(w);
  mlir::Block &before = w.getBefore().front();
  mlir::Block &after = w.getAfter().front();
  auto cond = mlir::cast<mlir::scf::ConditionOp>(before.getTerminator());
  auto invariants = loopOps<contract::InvariantOp>(before);
  auto measures = loopOps<contract::DecreasesOp>(before);
  // The values of the condition region's arguments: `args` are their
  // terms, and `from` the values they come from, whose buffers'
  // contents and lengths a carried buffer has.
  auto at = [&](llvm::ArrayRef<Value> args, mlir::ValueRange from) {
    Demand d;
    d.arrays = arrays_;
    d.lengths = lengths_;
    for (auto [arg, v, src] : llvm::zip(before.getArguments(), args, from)) {
      if (isBuffer(arg)) {
        if (Value a = arrays_.lookup(src))
          d.arrays[arg] = a;
        if (Value l = lengths_.lookup(src))
          d.lengths[arg] = l;
        if (Value l = innerLengths_.lookup(src))
          d.inner[arg] = l;
        else if (!holdsSlices(arg.getType()) && arrays_.count(src))
          // Its slots' states, so an invariant that tests them speaks
          // of the value carried, after the loop too (#1141).
          d.inner[arg] = heldOf(src);
        continue;
      }
      if (v) {
        d.values[arg] = v;
        // On a path that does not reach the loop, or its back edge, what
        // is carried may be outside its type (#1843).
        // The invariant is proved, and what it calls is unfolded, on that
        // path: guarded by it, a call of the invariant's is the term the
        // body's own calls are, where the value held to its type is
        // another (#1881). A spec function's proof has no such goals.
        if (maybeOutside(src)) {
          d.computed.insert(arg);
          if (Value path = isSpecFunction(fn_) ? Value() : typedOn(src)) {
            d.onPath.insert(arg);
            d.path = path;
          }
        }
      }
    }
    // `old` inside reads the memory on entry, as it does outside.
    d.oldArrays = entryArrays_;
    d.envOutside = w;
    return d;
  };
  // A buffer passed on from `from` to `to` (the condition's arguments to
  // the body's, or to the loop's results) is the same memory.
  auto passOn = [&](Value to, Value from) {
    if (Value a = arrays_.lookup(from))
      arrays_[to] = a;
    if (Value l = lengths_.lookup(from))
      lengths_[to] = l;
    if (Value l = innerLengths_.lookup(from))
      innerLengths_[to] = l;
    else if (!holdsSlices(to.getType()) && arrays_.count(from))
      innerLengths_[to] = heldOf(from);
  };

  for (auto inv : invariants) {
    Demand d = at(inits, w.getInits());
    Value plain;
    llvm::SaveAndRestore<Edge> edge(edge_, Edge::Entry);
    Value t = demandInvariant(inv.getPredicate(), d, plain);
    assumeAs_ = plain;
    goal(ObligationKind::invariant, inv, "the loop invariant holds on entry", t,
         false);
    assumeAs_ = {};
    if (done_)
      return false;
  }

  // One arbitrary iteration: the condition from any state where the
  // invariant holds, then the body when the condition is true.
  auto beforeArrays = arrays_;
  // For the core file: what an iteration starts with, tests and leaves.
  LoopTerms says{w, {}, {}, {}, {}, {}};
  llvm::DenseSet<Value> heldOnly;
  auto written = writtenBuffers(w, &heldOnly);
  llvm::SmallVector<Value> firsts, starts, nexts;
  if (trackSteps_) {
    says.path = pathCondition();
    says.enter = lastAssert_;
    firsts = carriedTerms(inits, w.getInits(), written);
  }
  Value iteration = declare(boolType(), "", false);
  pc_.push_back(iteration);
  ++statementGuards_;
  for (Value arg : before.getArguments())
    if (auto v = carriedAny(arg))
      env_[arg] = *v;
  mlir::Attribute carried = w->getAttr("pia.carried_lengths");
  for (Value arg : before.getArguments())
    if (isBuffer(arg))
      freshBuffer(arg, before.getArguments(), carried);
  noteCarried(before.getArguments(), w.getInits(), w);
  noteCarried(after.getArguments(), w.getInits(), w);
  havocBuffers(written, heldOnly);
  llvm::SmallVector<Value> passed;
  if (trackSteps_) {
    says.round = pathCondition();
    llvm::SmallVector<Value> now;
    for (Value arg : before.getArguments())
      now.push_back(env_.lookup(arg));
    starts = carriedTerms(now, before.getArguments(), written);
  }
  bool ok = walkBlock(before, &passed);
  if (ok) {
    Value c = passed.empty() || !passed[0] ? declare(boolType(), "", false)
                                           : passed[0];
    says.test = c;
    llvm::SmallVector<Value> nows;
    for (auto m : measures)
      nows.push_back(term(m.getMeasure()));
    pc_.push_back(c);
    ++statementGuards_;
    for (auto [k, arg] : llvm::enumerate(after.getArguments())) {
      if (isBuffer(arg)) {
        passOn(arg, cond.getArgs()[k]);
        continue;
      }
      Value v = k + 1 < passed.size() ? passed[k + 1] : Value();
      if (v)
        env_[arg] = v;
      else if (auto h = havocFor(arg))
        env_[arg] = *h;
    }
    llvm::SmallVector<Value> yields;
    ok = walkBlock(after, &yields);
    mlir::ValueRange yielded = after.getTerminator()->getOperands();
    if (ok) {
      if (trackSteps_) {
        nexts = carriedTerms(yields, yielded, written);
        says.again = lastAssert_;
      }
      for (auto inv : invariants) {
        Demand d = at(yields, yielded);
        afterIteration_ = true;
        edge_ = Edge::After;
        goal(ObligationKind::invariant, inv,
             "the loop invariant holds after each iteration",
             demandPredicate(inv.getPredicate(), d), false);
        afterIteration_ = false;
        edge_ = Edge::None;
        if (done_)
          break;
      }
      for (auto [m, now] : llvm::zip(measures, nows)) {
        if (done_)
          break;
        Demand d = at(yields, yielded);
        goal(ObligationKind::decreases, m, "the measure decreases",
             decreasesTerm(now, demand(m.getMeasure(), d)), false);
      }
      // Without a measure, nothing shows that the loop ends.
      if (measures.empty() && !done_)
        skipped(ObligationKind::decreases, w, "the loop terminates",
                "it has no 'decreases' measure");
    }
    pc_.pop_back();
    --statementGuards_;
  }
  pc_.pop_back();
  --statementGuards_;
  if (!ok || done_)
    return false;

  // After the loop: the invariant holds and the condition is false, for
  // some final state.
  arrays_ = beforeArrays;
  havocBuffers(written, heldOnly);
  llvm::SmallVector<Value> finals;
  for (Value arg : before.getArguments()) {
    if (isBuffer(arg))
      freshBuffer(arg, before.getArguments(), carried);
    auto v = carriedAny(arg);
    finals.push_back(v ? *v : Value());
  }
  if (trackSteps_) {
    noteCarriedTerms(says, starts, firsts, nexts,
                     carriedTerms(finals, before.getArguments(), written));
    // The constants in the condition that came after the iteration's own.
    auto *round = iteration.getDefiningOp();
    llvm::SetVector<Value> read;
    read.insert(says.test);
    for (size_t i = 0; i < read.size(); ++i)
      if (auto *op = read[i].getDefiningOp()) {
        read.insert(op->operand_begin(), op->operand_end());
        if (mlir::isa<mlir::smt::DeclareFunOp>(op) &&
            op->getBlock() == round->getBlock() && round->isBeforeInBlock(op) &&
            llvm::none_of(says.carried,
                          [&](const Carried &v) { return v.at == read[i]; }))
          says.made.push_back(read[i]);
      }
    loops_.push_back(std::move(says));
  }
  Demand d = at(finals, before.getArguments());
  // A condition that calls a function with effects, which `demand`
  // cannot apply as a term, is walked again in the final state, so that
  // the calls' postconditions hold of the values that end the loop
  // (#1201). Its goals were proved for any state where the invariant
  // holds, so here they are only assumed.
  llvm::SmallVector<Value> exit;
  if (needsReplay(before)) {
    for (auto [arg, v] : llvm::zip(before.getArguments(), finals))
      if (v && !isBuffer(arg))
        env_[arg] = v;
    bool wasReplay = replay_;
    replay_ = true;
    bool walked = walkBlock(before, &exit);
    replay_ = wasReplay;
    if (!walked)
      return false;
    if (!exit.empty() && exit[0])
      assume(notOf(exit[0]));
  } else {
    for (auto inv : invariants) {
      llvm::SaveAndRestore<Edge> edge(edge_, Edge::Exit);
      if (Value p = demand(inv.getPredicate(), d))
        assumeInvariant(inv, p);
    }
    if (Value c = demand(cond.getCondition(), d))
      assume(notOf(c));
  }
  for (auto [k, rv] :
       llvm::enumerate(llvm::zip(w.getResults(), cond.getArgs()))) {
    auto [r, v] = rv;
    if (isBuffer(r)) {
      // The condition passes a carried buffer on as it is; any other
      // buffer it computes is unknown.
      auto arg = mlir::dyn_cast<mlir::BlockArgument>(v);
      if (arg && arg.getOwner() == &before)
        passOn(r, v);
      else
        freshBuffer(r, w.getResults(), w->getAttr("pia.result_lengths"));
      continue;
    }
    Value t = k + 1 < exit.size() ? exit[k + 1] : demand(v, d);
    if (t)
      env_[r] = t;
    else if (auto h = havocFor(r))
      env_[r] = *h;
  }
  noteCarried(w.getResults(), w.getInits(), w);
  return true;
}

} // namespace pia::verify
