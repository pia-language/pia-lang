// Gen's methods for memory handed out to be written: a slice that a function
// returns, or that a record keeps, as `borrowed(r) mutable` is one the
// function may write (#2077), and a module state that held it gave it up
// (#2074).
#include "irgen/Gen.h"

namespace pia::irgen {

// Whether the type of `field` in `record` lends what it holds for writing.
bool Gen::lendsToWrite(Type record, llvm::StringRef field) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(record);
  if (!rt)
    return false;
  std::string key = cat(rt.getName().split('<').first, ".", field);
  return regionInfo_.lentFields.contains(key) &&
         !regionInfo_.readFields.contains(key) && !readFields_.contains(key);
}

// Whether the last field of `path`, read from a `t`, does.
bool Gen::lendsToWrite(Type t, llvm::ArrayRef<llvm::StringRef> path) {
  Type record;
  for (llvm::StringRef f : path) {
    auto rt = mlir::dyn_cast_or_null<RecordType>(t);
    std::optional<unsigned> i = rt ? rt.fieldIndex(f) : std::nullopt;
    if (!i)
      return false;
    record = t;
    t = rt.getFieldTypes()[*i];
  }
  return record && lendsToWrite(record, path.back());
}

// The slices in `v`, a `t`, that whoever holds it may write: those in fields
// that say so, and with `lent` those in no such field. A value with one owner
// answers for its own, since it is moved and never copied.
void Gen::writableLeaves(Location l, Value v, Type t, bool lent,
                         llvm::SmallVectorImpl<Value> &out,
                         llvm::SmallVectorImpl<mlir::Operation *> &made,
                         unsigned depth) {
  if (mlir::isa<SliceType>(t)) {
    if (lent)
      out.push_back(v);
    return;
  }
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || depth > 8 || hasOneOwner(t) || !holdsSlice(rt))
    return;
  for (auto [i, name] : llvm::enumerate(rt.getFieldNames())) {
    Type ft = rt.getFieldTypes()[i];
    if (rt.isSpecField(i) || rt.isLentField(i) || !holdsSlice(ft))
      continue;
    auto f = create<FieldOp>(l, ft, v, name);
    made.push_back(f);
    writableLeaves(l, f.getResult(), ft,
                   lendsToWrite(rt, name) || (lent && types_.isVariant(rt)),
                   out, made, depth + 1);
  }
}

// The state whose slot the buffer `b` is; null for any other.
BindingPtr Gen::stateAt(Value b) {
  for (const auto &scope : scopes_)
    for (const auto &[name, x] : scope)
      if (x->state && x->entry == b)
        return x;
  return nullptr;
}

// Whether `b` is a parameter whose record this function may only read.
bool Gen::readOnlyRecord(const Binding &b) {
  return b.isParam && b.entry && mlir::isa<RecordType>(b.entry.getType()) &&
         holdsSlice(b.entry.getType()) && !writableValue(b) &&
         !sema::hasModifier(b.modifiers, "mutable") &&
         !sema::hasModifier(b.modifiers, "moved");
}

// The parameter this function may only read whose record the slice `v` is
// from, however it got here: one that a field of it lends for writing is not
// for this function to write (#2079). Null for none.
BindingPtr Gen::readOnlyRecordOf(Value v) {
  std::vector<StorageKey> places;
  placesOf(v, {}, places, /*lentToWrite=*/false);
  for (const StorageKey &k : places)
    for (const auto &scope : scopes_)
      for (const auto &[name, b] : scope)
        if (b->entry == k.first && readOnlyRecord(*b))
          return b;
  return nullptr;
}

// `at` writes through `v`, or gives it to a call that may: none of the slices
// it may write there is from a record this function may only read.
void Gen::writesOwnRecords(const Node &at, Value v) {
  if (contract_ || ghost_ || writingBack_ || !holdsSlice(v.getType()) ||
      llvm::none_of(scopes_, [&](const auto &scope) {
        return llvm::any_of(
            scope, [&](const auto &e) { return readOnlyRecord(*e.second); });
      }))
    return;
  whenGenerated(at, v, [this, &at](Value v) {
    llvm::SmallVector<mlir::Operation *> made;
    llvm::SmallVector<Value> leaves;
    writableLeaves(loc(at), v, v.getType(),
                   /*lent=*/mlir::isa<SliceType>(v.getType()), leaves, made);
    BindingPtr from;
    for (Value leaf : leaves)
      if (!from)
        from = readOnlyRecordOf(leaf);
    eraseDeadFields(made);
    if (!from)
      return true;
    fail(at, cat("this holds a slice of '", from->name,
                 "', which this function borrows read-only, so it cannot be "
                 "written through; take '",
                 from->name, "' 'borrowed mutable'"));
    return false;
  });
}

// Whether this function may write the slice `v`, as far as where it came from
// says; nothing where that does not. What a state or a constant holds as a
// plain `[t]` it may not: nothing says that whoever stored it could write it.
std::optional<bool> Gen::mayWriteSource(Value v, std::set<void *> &followed) {
  bool chosen = false;
  std::vector<StorageKey> keys;
  std::set<std::pair<void *, size_t>> seen;
  sourceKeys(v, {}, keys, chosen, seen);
  auto paramAt = [&](Value entry) -> BindingPtr {
    for (const auto &scope : scopes_)
      for (const auto &[name, b] : scope)
        if (b->isParam && b->entry == entry)
          return b;
    return nullptr;
  };
  auto one = [&](const StorageKey &k) -> std::optional<bool> {
    mlir::Operation *op = k.first.getDefiningOp();
    if (mlir::isa_and_nonnull<ConstArrayOp>(op))
      return false;
    if (mlir::isa_and_nonnull<EmptyOp, RegionOp>(op) ||
        lentToWrite_.contains(k.first) ||
        lendsToWrite(k.first.getType(), k.second))
      return true;
    if (auto load = mlir::dyn_cast_or_null<LoadOp>(op);
        load && stateAt(load.getBuffer()))
      return false;
    if (auto loan = mlir::dyn_cast_or_null<LoanOp>(op))
      return mayWriteSource(loan->getOperand(0), followed);
    if (BindingPtr b = paramAt(k.first))
      return writableValue(*b) || sema::hasModifier(b->modifiers, "mutable");
    // A call that does not say its result may be written gave back what it
    // was given.
    auto call = borrowedFrom_.find(k.first);
    if (call == borrowedFrom_.end() ||
        !followed.insert(k.first.getAsOpaquePointer()).second)
      return std::nullopt;
    std::optional<bool> all;
    for (Value x : std::vector<Value>(call->second)) {
      llvm::SmallVector<mlir::Operation *> made;
      llvm::SmallVector<Value> leaves;
      sliceLeaves(x.getLoc(), x, x.getType(), leaves, made);
      for (Value leaf : leaves)
        if (std::optional<bool> may = mayWriteSource(leaf, followed))
          all = all.value_or(true) && *may;
      eraseDeadFields(made);
    }
    return all;
  };
  std::optional<bool> all;
  bool unknown = false;
  for (const StorageKey &k : keys) {
    std::optional<bool> may = one(k);
    if (may && !*may)
      return false;
    unknown |= !may;
    all = true;
  }
  return unknown ? std::nullopt : all;
}

// Whether this function may write the slice `v`, whose expression says so
// where `named`.
bool Gen::mayHandOut(bool named, Value v) {
  if (readOnlyRecordOf(v))
    return false;
  std::set<void *> followed;
  return mayWriteSource(v, followed).value_or(named);
}

// What a state's slot may hold at `path` when control reaches `at`, as the
// places its buffers came from: what the last store to it left, and before
// that what the function was given. A call or a branch that may write the
// slot may leave there anything it held, but not what it returned: the callee
// proved that its caller may write that and no state holds it, or that its
// caller only reads it.
void Gen::heldInSlot(Value slot, const std::vector<llvm::StringRef> &path,
                     mlir::Operation *at, std::vector<StorageKey> &out,
                     bool lentToWrite) {
  auto uses = [&](mlir::Operation *op) {
    return llvm::is_contained(op->getOperands(), slot) &&
           !mlir::isa<LoadOp>(op);
  };
  // Whether `op`, or one in it, may leave something in the slot.
  auto written = [&](mlir::Operation *op) {
    bool may = uses(op);
    op->walk([&](mlir::Operation *inner) {
      if (inner == op || !uses(inner))
        return;
      may = true;
      if (auto s = mlir::dyn_cast<StoreOp>(inner); s && s.getBuffer() == slot)
        placesOf(s.getValue(), path, out, lentToWrite);
      else if (inner->getNumResults() > 0 &&
               !mlir::isa<mlir::func::CallOp>(inner))
        out.emplace_back(inner->getResult(0), path);
    });
    return may;
  };
  for (; at && !mlir::isa<mlir::func::FuncOp>(at); at = at->getParentOp()) {
    // An earlier iteration may have left what a later part of the body stores.
    if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(at))
      written(at);
    for (mlir::Operation *op = at->getPrevNode(); op; op = op->getPrevNode()) {
      if (auto s = mlir::dyn_cast<StoreOp>(op); s && s.getBuffer() == slot) {
        placesOf(s.getValue(), path, out, lentToWrite);
        return;
      }
      if (written(op) && op->getNumResults() > 0 && op->getNumRegions() == 0 &&
          !mlir::isa<mlir::func::CallOp>(op))
        out.emplace_back(op->getResult(0), path);
    }
  }
  out.emplace_back(slot, path);
}

// Notes what the results of a call of `sig` may hold slices of: `result` those
// of the arguments it borrows from, unless it is fresh, and each argument
// that the call gives a new value those it had and those of its regions.
void Gen::noteBorrowed(const sema::FuncSig &sig, llvm::ArrayRef<Value> operands,
                       Value result, llvm::ArrayRef<Value> threadedTo) {
  auto from = [&](llvm::ArrayRef<std::string> regions, auto names) {
    std::vector<Value> out;
    for (size_t i = 0; i < sig.params.size() && i < operands.size(); ++i) {
      const sema::Param &p = sig.params[i];
      if (!p.spec && p.type && holdsSlice(p.type) &&
          (names(p.name) || llvm::any_of(p.regions, [&](const auto &r) {
             return llvm::is_contained(regions, r);
           })))
        out.push_back(operands[i]);
    }
    return out;
  };
  if (result && sig.result && holdsSlice(sig.result) && !lendsFresh(sig))
    borrowedFrom_[result] = from(sig.resultRegions, [&](const auto &name) {
      return name == sig.resultLender ||
             llvm::is_contained(sig.moreLenders, name);
    });
  for (auto [i, to] : llvm::zip(threaded(sig), threadedTo)) {
    const sema::Param &p = sig.params[i];
    if (!p.type || !holdsSlice(p.type))
      continue;
    std::vector<Value> was = from(p.regions, [&](const auto &name) {
      return name == p.lender ||
             (name == p.name && !sema::hasModifier(p.modifiers, "out"));
    });
    borrowedFrom_[to] = std::move(was);
  }
}

// Where the buffer at `path` of `v` came from, through the slots of states and
// the calls that borrowed it: without `lentToWrite`, but those whose result
// says that it may be written, which is of no argument that may only be read.
void Gen::placesOf(Value v, const std::vector<llvm::StringRef> &path,
                   std::vector<StorageKey> &out, bool lentToWrite) {
  bool chosen = false;
  std::vector<StorageKey> keys;
  std::set<std::pair<void *, size_t>> seen;
  sourceKeys(v, path, keys, chosen, seen);
  for (StorageKey &k : keys) {
    // Each place is followed once: a loop leads back to where it began.
    if (k.first.getDefiningOp<EmptyOp>() || llvm::is_contained(out, k))
      continue;
    out.push_back(k);
    if (auto load = k.first.getDefiningOp<LoadOp>();
        load && stateAt(load.getBuffer()))
      heldInSlot(load.getBuffer(), k.second, load, out, lentToWrite);
    auto call = borrowedFrom_.find(k.first);
    if (call == borrowedFrom_.end() ||
        (notThrough_ && k.first.getDefiningOp() == notThrough_) ||
        (!lentToWrite && lentToWrite_.contains(k.first)))
      continue;
    // Which of an argument's slices it was, the call does not say.
    for (Value x : std::vector<Value>(call->second)) {
      llvm::SmallVector<mlir::Operation *> made;
      llvm::SmallVector<Value> leaves;
      sliceLeaves(x.getLoc(), x, x.getType(), leaves, made);
      for (Value leaf : leaves)
        placesOf(leaf, {}, out, lentToWrite);
      eraseDeadFields(made);
    }
  }
}

// The state that still holds, at the end of the function's body so far, a
// slice at one of `places`: one that it lends for writing, or any with
// `toRead`. Null for none.
BindingPtr Gen::stillHeldBy(const Node &n,
                            const std::vector<StorageKey> &places,
                            const BindingPtr &but, bool toRead) {
  std::vector<BindingPtr> states;
  for (const auto &scope : scopes_)
    for (const auto &[name, x] : scope)
      if (x->state && x != but && x->entry && !llvm::is_contained(states, x))
        states.push_back(x);
  for (const BindingPtr &x : states) {
    Type held = elementType(x->entry.getType());
    if (!held || !holdsSlice(held))
      continue;
    // Read here only to say where its slices are, then erased.
    llvm::SmallVector<mlir::Operation *> made;
    Location l = loc(n);
    auto zero = create<mlir::arith::ConstantIndexOp>(l, 0);
    made.push_back(zero);
    auto now = create<LoadOp>(l, held, x->entry, zero);
    made.push_back(now);
    llvm::SmallVector<Value> leaves;
    if (toRead)
      sliceLeaves(l, now, held, leaves, made);
    else
      writableLeaves(l, now, held, /*lent=*/false, leaves, made);
    bool same = false;
    for (Value v : leaves) {
      std::vector<StorageKey> here;
      placesOf(v, {}, here);
      same |= llvm::any_of(here, [&](const StorageKey &a) {
        return llvm::any_of(places, [&](const StorageKey &b) {
          size_t m = std::min(a.second.size(), b.second.size());
          return a.first == b.first &&
                 std::equal(a.second.begin(), a.second.begin() + m,
                            b.second.begin());
        });
      });
    }
    eraseDeadFields(made);
    if (same)
      return x;
  }
  return nullptr;
}

// What `n` returns to be written is memory this function may write, and no
// state still holds it: the next call would lend it again, and callers take
// two such results to be apart.
bool Gen::checkHandedOut(const Node &n, const TV &result, bool atEnd) {
  handoutsChecked_ += !atEnd;
  const sema::FuncSig &sig = *handsOut_;
  bool lent =
      sig.lentFromRegion && sema::hasModifier(sig.lentModifiers, "mutable");
  llvm::SmallVector<mlir::Operation *> made;
  llvm::SmallVector<Value> leaves;
  // An array is returned as a slice of all of it.
  if (lent && mlir::isa<SliceType>(sig.result) &&
      mlir::isa<ArrayType>(result.type))
    leaves.push_back(result.value);
  writableLeaves(loc(n), result.value, result.type, lent, leaves, made);
  bool ok = true;
  for (Value v : leaves) {
    if (lent && !atEnd && !mayHandOut(writableArgument(n), v)) {
      fail(n, cat("'", itemNameOf(sig), "' returns 'borrowed(",
                  sig.resultRegions[0],
                  ") mutable', which its caller may write, and this is memory "
                  "it may only read; return it as 'borrowed(",
                  sig.resultRegions[0], ")', or keep it in a field declared ",
                  "'borrowed(r) mutable'"));
      ok = false;
      break;
    }
    std::vector<StorageKey> places;
    placesOf(v, {}, places);
    if (BindingPtr s = stillHeldBy(n, places, nullptr, /*toRead=*/true)) {
      fail(n, cat("'", itemNameOf(sig),
                  "' returns a slice that its caller "
                  "may write and that the state '",
                  s->name,
                  "' still holds, so two calls would lend the same memory; "
                  "store another value in '",
                  s->name, "' first"));
      ok = false;
      break;
    }
  }
  // Nor may the caller read what a state may still write: a later call may
  // write it, or lend it to be written, while the caller holds this (#2085).
  leaves.clear();
  if (ok)
    sliceLeaves(loc(n), result.value, result.type, leaves, made);
  std::vector<StorageKey> places;
  for (Value v : leaves)
    placesOf(v, {}, places);
  if (BindingPtr s =
          places.empty() ? nullptr : stillHeldBy(n, places, nullptr)) {
    fail(n, cat("'", itemNameOf(sig), "' returns a view of memory that the ",
                "state '", s->name,
                "' holds to write, so a later call may write it while the "
                "caller reads it; return a copy or an element, or hold the "
                "slice in a field that is not 'mutable'"));
    ok = false;
  }
  eraseDeadFields(made);
  return ok;
}

// A slice that a state lends for writing is in no other place that outlives
// the call: another state, or a record that the caller gets back.
bool Gen::checkStatesApart(const Node &n, const sema::FuncSig &sig,
                           Value result) {
  std::vector<BindingPtr> outlive;
  bool state = false;
  for (const auto &scope : scopes_)
    for (const auto &[name, x] : scope)
      if (x->state && x->entry && !llvm::is_contained(outlive, x)) {
        outlive.push_back(x);
        state = true;
      }
  if (!state)
    return true;
  // A `defer` may store after the result was made.
  if (handsOut_ && result &&
      !checkHandedOut(n, {result, result.getType()}, /*atEnd=*/true))
    return false;
  for (const sema::Param &p : sig.params)
    if (BindingPtr b =
            p.spec || p.isStatic || !writes(p) ? nullptr : lookup(p.name))
      if (b->value && b->type)
        outlive.push_back(b);
  for (const BindingPtr &x : outlive) {
    Location l = loc(n);
    llvm::SmallVector<mlir::Operation *> made;
    Value v = x->value;
    Type t = x->type;
    if (x->state) {
      t = elementType(x->entry.getType());
      if (!t || !holdsSlice(t))
        continue;
      auto zero = create<mlir::arith::ConstantIndexOp>(l, 0);
      auto now = create<LoadOp>(l, t, x->entry, zero);
      made.push_back(zero);
      made.push_back(now);
      v = now;
    }
    llvm::SmallVector<Value> leaves;
    writableLeaves(l, v, t, /*lent=*/false, leaves, made);
    std::vector<StorageKey> places;
    BindingPtr lender;
    for (Value leaf : leaves) {
      placesOf(leaf, {}, places);
      if (!lender)
        lender = readOnlyRecordOf(leaf);
    }
    BindingPtr s =
        places.empty() ? nullptr : stillHeldBy(n, places, x, /*toRead=*/true);
    // One it holds only to read stays as it is for good (#2085).
    bool read = !s;
    if (read) {
      leaves.clear();
      places.clear();
      sliceLeaves(l, v, t, leaves, made);
      for (Value leaf : leaves)
        placesOf(leaf, {}, places);
      s = places.empty() ? nullptr : stillHeldBy(n, places, x);
    }
    eraseDeadFields(made);
    if (lender) {
      fail(n, cat("'", itemNameOf(sig), "' leaves in '", x->name,
                  "' a slice to write that it borrows read-only from '",
                  lender->name, "'; take '", lender->name,
                  "' 'borrowed mutable'"));
      return false;
    }
    if (s) {
      fail(n, cat("'", itemNameOf(sig), "' leaves in '", x->name,
                  read ? "' a view of memory that the state '"
                       : "' a slice to write that the state '",
                  s->name,
                  read ? "' holds to write, so it may change behind it; store "
                         "another value in '"
                       : "' still holds, so both would lend the same memory; "
                         "store another value in '",
                  s->name, "' first"));
      return false;
    }
  }
  return true;
}

// The argument `v` is for a parameter that borrows from `program`, so the
// callee may keep it in a state: no state may still lend it for writing.
void Gen::mayKeep(const Node &a, Value v, const sema::Param &p) {
  bool lent = sema::hasModifier(p.modifiers, "mutable");
  bool named = lent && writableArgument(a);
  noteKept(a, v, p.name, lent || writes(p));
  whenGenerated(a, v, [this, &a, lent, named, name = p.name](Value v) {
    return checkKept(a, v, name, lent, named);
  });
}

bool Gen::checkKept(const Node &a, Value v, llvm::StringRef param, bool lent,
                    bool named) {
  if (lent && mlir::isa<SliceType>(v.getType()) && !mayHandOut(named, v)) {
    fail(a, cat("'", param,
                "' borrows from 'program' memory it may write, "
                "and this is memory that may only be read"));
    return false;
  }
  llvm::SmallVector<mlir::Operation *> made;
  llvm::SmallVector<Value> leaves;
  sliceLeaves(loc(a), v, v.getType(), leaves, made);
  std::vector<StorageKey> places;
  for (Value leaf : leaves)
    placesOf(leaf, {}, places);
  BindingPtr s = places.empty() ? nullptr : stillHeldBy(a, places, nullptr);
  bool read = false;
  if (!s) {
    leaves.clear();
    places.clear();
    writableLeaves(loc(a), v, v.getType(), lent, leaves, made);
    for (Value leaf : leaves)
      placesOf(leaf, {}, places);
    if (!places.empty())
      s = stillHeldBy(a, places, nullptr, /*toRead=*/true);
    read = s != nullptr;
  }
  eraseDeadFields(made);
  if (!s)
    return true;
  fail(a, cat("'", param,
              "' borrows from 'program', so the call may keep this, which the "
              "state '",
              s->name,
              read ? "' holds to read, and lend it to be written; store "
                     "another value in '"
                   : "' holds to write; store another value in '",
              s->name, "' first"));
  return false;
}

// `value`, `v`, is kept in `field` of a `record`: where the field lends it for
// writing, this function may write it.
void Gen::keepsWritable(const Node &value, Value v, Type record,
                        llvm::StringRef field) {
  // A parameter's loan follows the record, and mayWriteLent refuses to write
  // through it: a record may hold a buffer it was lent only to be read by.
  if (contract_ || ghost_ || !mlir::isa<SliceType>(v.getType()) ||
      !lendsToWrite(record, field) || readOnlyLender(value, v.getType()))
    return;
  bool named = writableArgument(value);
  whenGenerated(value, v, [this, &value, record, named, field](Value v) {
    if (mayHandOut(named, v) || readOnlyRecordOf(v))
      return true;
    fail(value, cat("'", field, "' of '", typeName(record),
                    "' is 'mutable', so whoever holds the record may write "
                    "what it borrows, and this is memory that may only be "
                    "read"));
    return false;
  });
}

// Runs `check` on `v` where the code is now, once the whole function is
// generated: what a loop carries is known only at its end.
void Gen::whenGenerated(const Node &n, Value v,
                        std::function<bool(Value)> check) {
  auto here =
      create<mlir::UnrealizedConversionCastOp>(loc(n), b_.getIndexType(), v);
  whenGenerated_.emplace_back(here, std::move(check));
}

bool Gen::runWhenGenerated() {
  bool ok = true;
  for (auto &[here, check] : std::exchange(whenGenerated_, {})) {
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointAfter(here);
    ok = check(here.getOperand(0)) && ok;
    here.erase();
  }
  return ok;
}

} // namespace pia::irgen
