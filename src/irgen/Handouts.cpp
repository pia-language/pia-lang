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

// Whether a call may write the buffer at `path` of a `t` it is given: each that
// is not lent to be read alone where it may change what the `t` holds, as an
// `inout` or a `mutable` parameter's may (#2180), and else only one that is
// lent to be written.
bool Gen::mayWriteAt(Type t, llvm::ArrayRef<llvm::StringRef> path,
                     bool changes) {
  for (llvm::StringRef name : path) {
    auto rt = mlir::cast<RecordType>(t);
    unsigned i = *rt.fieldIndex(name);
    bool lent = lendsToWrite(rt, name);
    if (rt.isLentField(i) && !lent)
      return false;
    changes |= lent;
    t = rt.getFieldTypes()[i];
  }
  return changes;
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

// Whether `b` is a parameter whose record, or whose elements that hold slices,
// this function may only read.
bool Gen::readOnlyRecord(const Binding &b) {
  return b.isParam && b.entry && !b.spec &&
         (mlir::isa<RecordType>(b.entry.getType())
              ? holdsSlice(b.entry.getType())
              : holdsViews(b.entry.getType(), /*shared=*/true)) &&
         !writableValue(b) && !sema::hasModifier(b.modifiers, "mutable") &&
         !sema::hasModifier(b.modifiers, "moved");
}

// The parameter this function may only read whose record the slice `v` is
// from, however it got here: one that a field of it lends for writing is not
// for this function to write (#2079), nor is one that an element of it does
// (#2192). Null for none.
//
// With `plain`, a slice or an array that is the parameter itself counts too:
// put in a `mutable` record, it is still not for this function to write
// (#2594).
BindingPtr Gen::readOnlyRecordOf(Value v, bool plain) {
  std::vector<StorageKey> places;
  placesOf(v, {}, places, /*lentToWrite=*/false);
  // Those from here on were put in an element: a plain slice that this function
  // may only read is no more for writing there.
  std::optional<size_t> stored;
  for (size_t i = 0; i < places.size(); ++i) {
    const Value from = places[i].first;
    // What a lambda only borrows, though its closure is `inout` (#2622).
    if (!places[i].second.empty() && mlir::isa<mlir::BlockArgument>(from) &&
        readCapture(from.getType(), places[i].second.front())) {
      auto capture = std::make_shared<Binding>();
      capture->name = places[i].second.front().str();
      capture->closure = true;
      return capture;
    }
    for (const auto &scope : scopes_)
      for (const auto &[name, b] : scope)
        if (b->entry == from &&
            (readOnlyRecord(*b) ||
             ((plain || (stored && i >= *stored)) && b->isParam && !b->spec &&
              !writableValue(*b) &&
              !sema::hasModifier(b->modifiers, "mutable") &&
              !sema::hasModifier(b->modifiers, "moved"))))
          return b;
    auto load = from.getDefiningOp<LoadOp>();
    if (!load || !load->hasAttr("pia.shared") || stateAt(load.getBuffer()))
      continue;
    placesOf(load.getBuffer(), {}, places, /*lentToWrite=*/false);
    if (!stored)
      stored = places.size();
    heldInElements(load, places[i].second, places);
  }
  return nullptr;
}

// Adds the places that the slice at `path` of the element that `load` reads may
// have come from, by what the function stores in that buffer's elements, or
// gives a call that may.
void Gen::heldInElements(LoadOp load, std::vector<llvm::StringRef> path,
                         std::vector<StorageKey> &out) {
  auto fn = load->getParentOfType<mlir::func::FuncOp>();
  if (!fn)
    return;
  // The places that the buffer may be, and those that were copied to it.
  std::vector<StorageKey> buffers;
  placesOf(load.getBuffer(), {}, buffers, /*lentToWrite=*/true);
  auto same = [&](Value v) {
    if (elementType(v.getType()) != load.getType())
      return false;
    std::vector<StorageKey> its;
    placesOf(v, {}, its, /*lentToWrite=*/true);
    return llvm::any_of(its, [&](const StorageKey &k) {
      return llvm::is_contained(buffers, k);
    });
  };
  for (size_t before = 0; before < buffers.size();) {
    before = buffers.size();
    fn.walk([&](mlir::Operation *op) {
      if (auto s = mlir::dyn_cast<StoreOp>(op)) {
        if (same(s.getBuffer()))
          placesOf(s.getValue(), path, out, /*lentToWrite=*/false);
      } else if (auto c = mlir::dyn_cast<CopyOp>(op)) {
        if (same(c.getDst())) {
          placesOf(c.getSrc(), {}, buffers, /*lentToWrite=*/true);
          placesOf(c.getSrc(), {}, out, /*lentToWrite=*/false);
        }
      } else if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op)) {
        auto it = sigs_.find(call.getCallee().str());
        if (it == sigs_.end())
          return;
        const std::vector<sema::Param> &params = it->second.params;
        for (auto [p, to] : llvm::zip(params, call.getOperands()))
          if (!p.spec && mayWriteThrough(p) && same(to))
            for (auto [q, from] : llvm::zip(params, call.getOperands()))
              if (from != to && !q.spec &&
                  (q.name == p.lender || shareRegion(p, q)))
                placesLent(from, sema::hasModifier(q.modifiers, "mutable"),
                           out);
      }
    });
  }
}

// Adds the places of the slices in `v` that whoever holds it may write.
void Gen::placesLent(Value v, bool lent, std::vector<StorageKey> &out) {
  llvm::SmallVector<mlir::Operation *> made;
  llvm::SmallVector<Value> leaves;
  writableLeaves(v.getLoc(), v, v.getType(), lent, leaves, made);
  for (Value leaf : leaves)
    placesOf(leaf, {}, out, /*lentToWrite=*/false);
  eraseDeadFields(made);
}

// Whether the slice `v` is one that an element of a buffer shares and does not
// lend for writing. No proof of a caller's, or of what else holds the slice,
// would know of the write (#2192).
bool Gen::readOnlyElement(Value v, const std::vector<llvm::StringRef> &path) {
  std::vector<StorageKey> places;
  placesOf(v, path, places, /*lentToWrite=*/false);
  Type t = v.getType();
  for (llvm::StringRef f : path) {
    auto rt = mlir::cast<RecordType>(t);
    t = rt.getFieldTypes()[*rt.fieldIndex(f)];
  }
  const Type element = elementType(t);
  const Type whole = storageKey(v).first.getType();
  return llvm::any_of(places, [&](const StorageKey &k) {
    if (auto load = k.first.getDefiningOp<LoadOp>())
      return load->hasAttr("pia.shared") && !stateAt(load.getBuffer()) &&
             !lendsToWrite(load.getType(), k.second);
    // What a state holds is not an element: mayHandOut has what may be written.
    if (stateAt(k.first))
      return false;
    // What a call gave back of a buffer, and is no part of the buffer itself.
    // Of a record that it gave back, the call does not say which part `v` was:
    // its own field, most likely, and a caller of this function allows for the
    // other (Views::writtenBy).
    Type t = k.first.getType();
    if (t == whole)
      return false;
    for (llvm::StringRef f : k.second) {
      auto rt = mlir::dyn_cast<RecordType>(t);
      std::optional<unsigned> i = rt ? rt.fieldIndex(f) : std::nullopt;
      if (!i)
        return false;
      t = rt.getFieldTypes()[*i];
    }
    return holdsViews(t, /*shared=*/true) && elementType(t) != element &&
           !elementsLendToWrite(t);
  });
}

// `at` writes through `v`, or gives it to a call that may: none of the slices
// it may write there is from a record this function may only read. With
// `moved`, the call may write only what the type of `v` lends for writing.
void Gen::writesOwnRecords(const Node &at, Value v, bool moved) {
  if (contract_ || ghost_ || writingBack_ || !holdsSlice(v.getType()))
    return;
  whenGenerated(at, v, [this, &at, moved](Value v) {
    llvm::SmallVector<mlir::Operation *> made;
    llvm::SmallVector<Value> leaves;
    writableLeaves(loc(at), v, v.getType(),
                   /*lent=*/!moved && mlir::isa<SliceType>(v.getType()), leaves,
                   made);
    BindingPtr from;
    bool element = false;
    for (Value leaf : leaves)
      if (!from)
        from = readOnlyRecordOf(leaf, /*plain=*/true);
    const bool constant = !from && llvm::any_of(leaves, [&](Value leaf) {
      std::vector<StorageKey> places;
      placesOf(leaf, {}, places, /*lentToWrite=*/false);
      return llvm::any_of(
          places, [](const StorageKey &k) { return isConstantData(k.first); });
    });
    eraseDeadFields(made);
    if (constant) {
      fail(at, "this holds a slice of constant data, which cannot be written; "
               "copy it into a 'mutable' local first");
      return false;
    }
    std::vector<access::Path> shared;
    access::Path path;
    sharedPaths(v.getType(), path, shared);
    // A step of a generator writes its frame alone, and nothing it views.
    for (const access::Path &p : shared)
      element |= !from && !isFrame(v.getType()) &&
                 mayWriteAt(v.getType(), p, !moved) && readOnlyElement(v, p);
    if (!from && !element)
      return true;
    if (!from) {
      fail(at, "this holds a slice that an element of a buffer shares, which "
               "is read-only; to write through it, keep it in a field "
               "declared 'borrowed(r) mutable'");
      return false;
    }
    if (from->closure && !from->isParam) {
      fail(at, cat("this holds a slice of '", from->name,
                   "', which this lambda only borrows, so it cannot be "
                   "written through; capture it as '[inout ",
                   from->name, "]'"));
      return false;
    }
    fail(at, cat("this holds a slice of '", from->name,
                 "', which this function borrows read-only, so it cannot be "
                 "written through; take '",
                 from->name, "' 'borrowed mutable'"));
    return false;
  });
}

// Whether a slice that `v` holds, and whoever is given `v` to write may write
// too, is of a capture that this lambda only borrows, `name`.
bool Gen::readCaptureIn(Value v, llvm::SmallVectorImpl<mlir::Operation *> &made,
                        std::string &name, unsigned depth) {
  Type t = v.getType();
  if (!holdsSlice(t) || depth > 8)
    return false;
  if (auto rt = mlir::dyn_cast<RecordType>(t)) {
    for (auto [i, f] : llvm::enumerate(rt.getFieldNames())) {
      Type ft = rt.getFieldTypes()[i];
      if (rt.isSpecField(i) || rt.isLentField(i) || readCapture(rt, f) ||
          !holdsSlice(ft))
        continue;
      auto read = create<FieldOp>(v.getLoc(), ft, v, f);
      made.push_back(read);
      if (readCaptureIn(read.getResult(), made, name, depth + 1))
        return true;
    }
    return false;
  }
  std::vector<StorageKey> places;
  placesOf(v, {}, places, /*lentToWrite=*/false);
  for (const StorageKey &k : places)
    if (!k.second.empty() && mlir::isa<mlir::BlockArgument>(k.first) &&
        readCapture(k.first.getType(), k.second.front())) {
      name = k.second.front().str();
      return true;
    }
  return false;
}

// `at` gives the record `v` to a call that may write its slices: none is of a
// capture that this lambda only borrows (#2622). The lenders of a parameter say
// so of those this function may only read (mayWriteLent), and those of a
// closure do not say which capture it was.
void Gen::writesNoCapture(const Node &at, Value v) {
  if (readCaptures_.empty() || writingBack_ || !holdsSlice(v.getType()))
    return;
  whenGenerated(at, v, [this, &at](Value v) {
    llvm::SmallVector<mlir::Operation *> made;
    std::string name;
    const bool found = readCaptureIn(v, made, name);
    eraseDeadFields(made);
    if (!found)
      return true;
    fail(at, cat("this holds a slice of '", name,
                 "', which this lambda only borrows, and the call may write "
                 "it; capture it as '[inout ",
                 name, "]'"));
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

// What `n` returns to be written is memory this function may write. That no
// state still holds it is checked once the function is generated
// (checkMemory).
bool Gen::checkHandedOut(const Node &n, const TV &result) {
  ++handoutsChecked_;
  const sema::FuncSig &sig = *handsOut_;
  noteReturned(n, result.value);
  if (!sig.lentFromRegion || !sema::hasModifier(sig.lentModifiers, "mutable"))
    return true;
  llvm::SmallVector<mlir::Operation *> made;
  llvm::SmallVector<Value> leaves;
  // An array is returned as a slice of all of it.
  if (mlir::isa<SliceType>(sig.result) && mlir::isa<ArrayType>(result.type))
    leaves.push_back(result.value);
  writableLeaves(loc(n), result.value, result.type, /*lent=*/true, leaves,
                 made);
  bool ok = llvm::all_of(
      leaves, [&](Value v) { return mayHandOut(writableArgument(n), v); });
  eraseDeadFields(made);
  if (!ok)
    fail(n,
         cat("'", itemNameOf(sig), "' returns 'borrowed(", sig.resultRegions[0],
             ") mutable', which its caller may write, and this is memory "
             "it may only read; return it as 'borrowed(",
             sig.resultRegions[0], ")', or keep it in a field declared ",
             "'borrowed(r) mutable'"));
  return ok;
}

// What outlives the call, a state or a record that the caller gets back, lends
// for writing nothing that this function borrows only to read.
bool Gen::checkLeftRecords(const Node &n, const sema::FuncSig &sig) {
  std::vector<BindingPtr> outlive;
  for (const auto &scope : scopes_)
    for (const auto &[name, x] : scope)
      if (x->state && x->entry && !llvm::is_contained(outlive, x))
        outlive.push_back(x);
  if (outlive.empty())
    return true;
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
    BindingPtr lender;
    for (Value leaf : leaves)
      if (!lender)
        lender = readOnlyRecordOf(leaf);
    eraseDeadFields(made);
    if (lender) {
      fail(n, cat("'", itemNameOf(sig), "' leaves in '", x->name,
                  "' a slice to write that it borrows read-only from '",
                  lender->name, "'; take '", lender->name,
                  "' 'borrowed mutable'"));
      return false;
    }
  }
  return true;
}

// The argument `v` is for the parameter `i` of `sig`, which borrows from
// `program`, so the callee may keep it in a state.
void Gen::mayKeep(const Node &a, Value v, const sema::FuncSig &sig,
                  unsigned i) {
  const sema::Param &p = sig.params[i];
  bool lent = sema::hasModifier(p.modifiers, "mutable");
  noteKept(a, v, p.name, lent || writes(p), lent, {sig.name, i});
  if (!lent || !mlir::isa<SliceType>(v.getType()))
    return;
  whenGenerated(
      a, v, [this, &a, named = writableArgument(a), name = p.name](Value v) {
        if (mayHandOut(named, v))
          return true;
        fail(a, cat("'", name,
                    "' borrows from 'program' memory it may write, "
                    "and this is memory that may only be read"));
        return false;
      });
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
