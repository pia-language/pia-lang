// Gen's methods for spread, collectives and the GPU.
#include "irgen/Gen.h"

#include "llvm/ADT/StringSet.h"

namespace pia::irgen {

void Gen::noteSpreadAccess(mlir::Operation *op) {
  if (spread_ && !contract_ && !ghost_)
    spread_->accesses.emplace_back(op, spread_->halo);
}

// The names of buffers the body writes: element by element, or by
// passing them to a call's `out` or `inout` parameter.
void Gen::collectWrittenBuffers(const Node &n, std::set<std::string> &out) {
  if (n.kind == NodeKind::Assign && n.kids[0]->kind == NodeKind::Index &&
      n.kids[0]->kids[0]->kind == NodeKind::Name)
    out.insert(n.kids[0]->kids[0]->text);
  if (n.kind == NodeKind::Apply && n.kids[0]->kind == NodeKind::Name)
    if (auto it = sigs_.find(n.kids[0]->text); it != sigs_.end()) {
      const sema::FuncSig &sig = it->second;
      for (size_t k = 1; k < n.kids.size() && k - 1 < sig.params.size(); ++k)
        if (n.kids[k]->kind == NodeKind::Name &&
            (sema::hasModifier(sig.params[k - 1].modifiers, "out") ||
             sema::hasModifier(sig.params[k - 1].modifiers, "inout")))
          out.insert(n.kids[k]->text);
    }
  for (const syntax::NodePtr &k : n.kids)
    if (k)
      collectWrittenBuffers(*k, out);
}

// A written buffer may only be indexed, or measured with `len`, in a
// spread body: anything else could reach a cell the iteration does not
// own (ADR 0060, section 1).
const Node *Gen::strayUse(const Node &n, const Node *parent,
                          const std::set<std::string> &written) {
  if (n.kind == NodeKind::Name && written.count(n.text)) {
    bool indexed = parent && parent->kind == NodeKind::Index &&
                   parent->kids[0].get() == &n;
    // `len xs`, or `old xs`, which only contracts and lemmas can use.
    bool measured =
        parent && parent->kind == NodeKind::Apply && parent->kids.size() == 2 &&
        parent->kids[1].get() == &n &&
        parent->kids[0]->kind == NodeKind::Name &&
        (parent->kids[0]->text == "len" || parent->kids[0]->text == "old");
    // An argument of a call to a function with a footprint for it, or
    // of a lemma, which is erased; checked at the call.
    bool passed = false;
    if (parent && parent->kind == NodeKind::Apply &&
        parent->kids[0]->kind == NodeKind::Name && parent->kids[0].get() != &n)
      if (auto it = sigs_.find(parent->kids[0]->text); it != sigs_.end()) {
        const sema::FuncSig &sig = it->second;
        size_t at = 0;
        for (size_t k = 1; k < parent->kids.size(); ++k)
          if (parent->kids[k].get() == &n)
            at = k - 1;
        // A lemma is erased, and a spec function is only for contracts
        // and lemmas: neither runs.
        bool lemma = sig.item && (hasFlag(*sig.item, "lemma") ||
                                  hasFlag(*sig.item, "spec"));
        passed = lemma ||
                 llvm::any_of(footprintsOf(sig),
                              [&](const Footprint &f) { return f.buf == at; });
      }
    // A read-only argument, which is checked at the call: the buffer
    // must be published there (ADR 0086).
    if (!passed && parent && parent->kind == NodeKind::Apply &&
        parent->kids[0]->kind == NodeKind::Name &&
        parent->kids[0].get() != &n) {
      size_t at = 0;
      for (size_t k = 1; k < parent->kids.size(); ++k)
        if (parent->kids[k].get() == &n)
          at = k - 1;
      auto set = overloadSet(parent->kids[0]->text);
      passed = !set.empty() && llvm::all_of(set, [&](const sema::FuncSig *f) {
        return !f->isGeneric() && at < f->params.size() &&
               readOnlyParam(f->params[at]);
      });
    }
    // A collective's argument, which publishes the buffer: a collective
    // takes no out or inout parameter, so it reads the buffer once every
    // iteration has written its cells (ADR 0086).
    bool exchanged =
        parent && isCollective(*parent) && parent->kids[0].get() != &n;
    if (!indexed && !measured && !passed && !exchanged)
      return &n;
  }
  // Contracts are erased, so what they read cannot race.
  if (n.kind == NodeKind::Assert || n.kind == NodeKind::Assume)
    return nullptr;
  for (const syntax::NodePtr &k : n.kids)
    if (k)
      if (const Node *bad = strayUse(*k, &n, written))
        return bad;
  return nullptr;
}

// The goal that iteration `i` owns cell `idx` of `buf`, at an access in a
// spread body: `idx = i`, or `owner.[idx] = i` under `@owns(buf, owner)`.
bool Gen::ownedHere(const Node &at, const BindingPtr &buf, Value idx,
                    bool write) {
  if (!spread_ || contract_ || ghost_)
    return true;
  if (!spread_->outside.count(buf.get()) || !spread_->written.count(buf->name))
    return true;
  // After a collective that takes `buf`, every cell is readable and none
  // writable until the next collective (ADR 0086, section 4).
  if (spread_->halo.count(buf->name)) {
    if (!write)
      return true;
    fail(at, cat("'", buf->name,
                 "' was passed to a collective, which published it: "
                 "every iteration may read any of its cells and none may "
                 "write it until the next collective (ADR 0086)"));
    return false;
  }
  Location l = loc(at);
  Value cell;
  std::string by;
  auto owner = spread_->owners.find(buf->name);
  if (owner != spread_->owners.end()) {
    Type et = elementType(owner->second->type);
    cell = create<LoadOp>(l, et, owner->second->value, idx);
    by = cat(owner->second->name, ".[c] = ", spread_->var);
  } else {
    cell = create<FromIndexOp>(l, types_.usize(), idx);
    by = ownedBy(nullptr, tileOfView(buf->value));
  }
  Value ok = owner != spread_->owners.end()
                 ? cmp(l, CmpPredicate::eq, cell, spread_->iv)
                 : inTile(l, cell, tileOfView(buf->value));
  Value reached = owner != spread_->owners.end()
                      ? create<FromIndexOp>(l, types_.usize(), idx)
                      : cell;
  auto a = accessGoal(l, ok, {spread_->iv, reached}, buf->name, write);
  a->setAttr("pia.claim",
             b_.getStringAttr(cat("the iteration owns the cell it ",
                                  std::string(write ? "writes" : "reads"),
                                  " in '", buf->name, "' (", by, ")")));
  spread_->goals.insert(
      {buf->value.getAsOpaquePointer(), idx.getAsOpaquePointer()});
  return true;
}

// The goal `ok` of an access, with the iteration and the cells it
// reaches, which explain it should it fail (#76).
contract::AssertOp Gen::accessGoal(Location l, Value ok,
                                   llvm::ArrayRef<Value> access,
                                   const std::string &name, bool write) {
  auto a = create<contract::AssertOp>(l, ok, access);
  a->setAttr("pia.races", b_.getStringAttr(name));
  a->setAttr("pia.var", b_.getStringAttr(spread_->var));
  if (write)
    a->setAttr("pia.writes", b_.getUnitAttr());
  return a;
}

// Whether `v` was there before the body `in` of a spread, or is a
// parameter of the function with a footprint whose body it is.
bool Gen::before(Value v, mlir::Region &in) {
  if (auto a = mlir::dyn_cast<mlir::BlockArgument>(v))
    if (mlir::isa<mlir::func::FuncOp>(a.getOwner()->getParentOp()))
      return true;
  return !in.isAncestor(v.getParentRegion());
}

// What storage a value's buffers may lie in: every value they can come
// from, by following what each op was given. A result a call made itself,
// such as a vector it returns, is storage of its own.
void Gen::collectStorage(Value v, mlir::Region &in,
                         std::vector<StorageKey> &out, std::set<void *> &seen) {
  v = fieldSource(v);
  if (!holdsStorage(v.getType()) || !seen.insert(v.getAsOpaquePointer()).second)
    return;
  auto add = [&](StorageKey k) {
    if (!llvm::is_contained(out, k))
      out.push_back(std::move(k));
  };
  if (Value src = castSource(v)) {
    collectStorage(src, in, out, seen);
    return;
  }
  if (auto s = v.getDefiningOp<SliceOp>()) {
    collectStorage(s.getBuffer(), in, out, seen);
    return;
  }
  if (auto f = v.getDefiningOp<FieldOp>()) {
    std::vector<StorageKey> base;
    collectStorage(f->getOperand(0), in, base, seen);
    for (StorageKey &k : base) {
      k.second.push_back(f.getField());
      add(std::move(k));
    }
    return;
  }
  // An element that holds slices: what they view is not the buffer's own
  // cells.
  if (auto ld = v.getDefiningOp<LoadOp>()) {
    std::vector<StorageKey> base;
    collectStorage(ld.getBuffer(), in, base, seen);
    for (StorageKey &k : base) {
      k.second.emplace_back("[]");
      add(std::move(k));
    }
    return;
  }
  mlir::Operation *from = v.getDefiningOp();
  if (!from) {
    auto a = mlir::cast<mlir::BlockArgument>(v);
    from = a.getOwner()->getParentOp();
    if (mlir::isa<mlir::func::FuncOp>(from)) {
      add({v, {}});
      return;
    }
  } else {
    add({v, {}});
    // A record that owns its slices and lends none was made whole, and
    // what a call made before the body borrows, its local says
    // (lentFrom).
    if (mlir::isa<mlir::func::CallOp>(from) &&
        (before(v, in) || (ownsSlices(v.getType()) && !mayBorrow(v.getType()))))
      return;
  }
  for (Value x : from->getOperands())
    collectStorage(x, in, out, seen);
  for (mlir::Region &r : from->getRegions())
    for (Block &b : r)
      if (!b.empty() && b.back().hasTrait<mlir::OpTrait::IsTerminator>())
        for (Value x : b.back().getOperands())
          collectStorage(x, in, out, seen);
}

// Whether a value of type `t` holds buffers, itself or in its fields. A
// spec field is erased with its record's proof.
bool Gen::holdsStorage(Type t, unsigned depth) {
  if (!t || depth > 8)
    return false;
  if (mlir::isa<ArrayType, SliceType>(t))
    return true;
  if (auto rt = mlir::dyn_cast<RecordType>(t))
    for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
      if (!rt.isSpecField(i) && holdsStorage(f, depth + 1))
        return true;
  return false;
}

// The buffers a value holds, each read from its fields.
void Gen::storageLeaves(Location l, Value v, llvm::SmallVectorImpl<Value> &out,
                        llvm::SmallVectorImpl<mlir::Operation *> &reads,
                        unsigned depth) {
  if (mlir::isa<ArrayType, SliceType>(v.getType())) {
    out.push_back(v);
    return;
  }
  auto rt = mlir::dyn_cast<RecordType>(v.getType());
  if (!rt || depth > 8)
    return;
  for (auto [i, name] : llvm::enumerate(rt.getFieldNames()))
    if (!rt.isSpecField(i) && holdsStorage(rt.getFieldTypes()[i])) {
      auto f = create<FieldOp>(l, rt.getFieldTypes()[i], v, name);
      reads.push_back(f);
      storageLeaves(l, f, out, reads, depth + 1);
    }
}

// Finds the view an access goes through: its buffer without the slices
// taken in the body, when that was there before it. A field of a record
// from before the body is, and is read again at `start`, ahead of it.
void Gen::placeAccess(SpreadAccess &a, mlir::Region &in, OpBuilder &start,
                      llvm::SmallVectorImpl<mlir::Operation *> &reads) {
  std::set<void *> seen;
  collectStorage(a.buffer, in, a.storage, seen);
  Value v = fieldSource(a.buffer);
  while (!before(v, in)) {
    auto s = v.getDefiningOp<SliceOp>();
    if (!s)
      break;
    a.slices.insert(a.slices.begin(), s);
    v = fieldSource(s.getBuffer());
  }
  if (before(v, in)) {
    a.view = v;
    return;
  }
  llvm::SmallVector<FieldOp> path;
  while (auto f = v.getDefiningOp<FieldOp>()) {
    path.push_back(f);
    v = fieldSource(f->getOperand(0));
  }
  if (path.empty() || !before(v, in))
    return;
  for (FieldOp f : llvm::reverse(path)) {
    mlir::IRMapping map;
    map.map(f->getOperand(0), v);
    reads.push_back(start.clone(*f, map));
    v = reads.back()->getResult(0);
  }
  a.view = v;
}

// Whether two accesses may reach one buffer: some storage in common, or,
// where one is of a buffer whose elements hold slices, what those view.
// `lent` says whether two values from before the body may share storage
// although they are different values.
bool Gen::mayMeet(
    const SpreadAccess &a, const SpreadAccess &b,
    llvm::function_ref<bool(const StorageKey &, const StorageKey &)> lent) {
  for (const StorageKey &x : a.storage)
    for (const StorageKey &y : b.storage) {
      if (x.first != y.first) {
        if (lent(x, y))
          return true;
        continue;
      }
      const auto &p = x.second.size() < y.second.size() ? x : y;
      const auto &q = x.second.size() < y.second.size() ? y : x;
      const SpreadAccess &whole = &p == &x ? a : b;
      if (!std::equal(p.second.begin(), p.second.end(), q.second.begin()))
        continue;
      // A load or store of a slot does not touch what its slices view.
      if (p.second.size() < q.second.size() &&
          q.second[p.second.size()] == "[]" && whole.index)
        continue;
      return true;
    }
  return false;
}

// The local or parameter a value from before the body is, if any.
BindingPtr Gen::bindingOf(Value v) {
  for (const auto &scope : scopes_)
    for (const auto &[name, b] : scope)
      if (b->value && !b->spec && (b->value == v || fieldSource(b->value) == v))
        return b;
  return nullptr;
}

// The locals and parameters whose storage a value from before the body
// may lie in: its own, and all it borrows from or holds, through any
// number of loans. Two buffers one allocator lent are apart, so a region
// is not one of them.
void Gen::lentFrom(Value v, mlir::Region &in, std::set<const Binding *> &out,
                   std::set<void *> &seen) {
  if (!seen.insert(v.getAsOpaquePointer()).second)
    return;
  if (BindingPtr b = bindingOf(v)) {
    lentFrom(b, out);
    return;
  }
  auto call = v.getDefiningOp<mlir::func::CallOp>();
  if (!call)
    return;
  for (Value x : call.getOperands()) {
    std::vector<StorageKey> keys;
    std::set<void *> visited;
    collectStorage(x, in, keys, visited);
    for (const StorageKey &k : keys)
      lentFrom(k.first, in, out, seen);
  }
}

void Gen::lentFrom(const BindingPtr &b, std::set<const Binding *> &out) {
  if (b->region || b->selfLent || !out.insert(b.get()).second)
    return;
  for (const auto *from : {&b->lenders, &b->holds})
    for (const BindingPtr &x : *from)
      lentFrom(x, out);
}

// A buffer's name for an error or a goal: `v`, or `v.data` for a field.
std::string Gen::viewName(Value v) {
  if (BindingPtr b = bindingOf(v))
    return b->name;
  if (auto f = v.getDefiningOp<FieldOp>())
    return cat(viewName(f->getOperand(0)), ".", f.getField().str());
  if (Value root = storageBuffer(v); root && root != v)
    return viewName(root);
  return "a buffer";
}

// Checks what the ops of a spread's body `in` reach, once it is
// generated, or of a function with a footprint. `loop` is the spread, or
// null for a function. Each buffer the body writes that `written` does
// not name is added to `found`, so that the caller forgets what the
// other iterations write in it.
bool Gen::checkSpreadAccesses(
    const Node &n, mlir::Region &in, mlir::Operation *loop,
    std::vector<std::pair<Value, BindingPtr>> *found) {
  // The ops still there: a read that became a borrow took its store back.
  std::set<mlir::Operation *> alive;
  in.walk([&](mlir::Operation *op) { alive.insert(op); });
  auto noted = std::move(spread_->accesses);
  spread_->accesses.clear();
  // What this makes is not code of the body.
  llvm::SaveAndRestore<bool> ghost(ghost_, true);
  OpBuilder::InsertionGuard guard(b_);
  OpBuilder start(&ctx_);
  if (loop)
    start.setInsertionPoint(loop);
  else
    start.setInsertionPointToStart(&in.front());

  auto ownBinding = [&](Value view) -> BindingPtr {
    for (const std::string &name : spread_->written) {
      BindingPtr b = lookup(name);
      if (b && spread_->outside.count(b.get()) && sameView(b->value, view))
        return b;
    }
    return nullptr;
  };
  std::vector<SpreadAccess> all;
  llvm::SmallVector<mlir::Operation *> leaves;
  for (const auto &access : noted) {
    mlir::Operation *op = access.first;
    const std::set<std::string> &halo = access.second;
    if (!alive.count(op) || op->hasAttr("pia.in_contract"))
      continue;
    auto add = [&](Value buffer, Value index, bool write, std::string callee) {
      SpreadAccess a{op, buffer, index, write, false, std::move(callee),
                     {}, {},     {}};
      // Spec state is erased: each iteration's proof has its own.
      if (isSpecState(buffer))
        return;
      placeAccess(a, in, start, leaves);
      // Only storage from before the body is shared.
      if (llvm::none_of(a.storage, [&](const StorageKey &k) {
            return before(k.first, in);
          }))
        return;
      for (const std::string &name : halo)
        if (BindingPtr b = lookup(name); b && sameView(b->value, a.view))
          a.published = true;
      all.push_back(std::move(a));
    };
    if (auto ld = mlir::dyn_cast<LoadOp>(op)) {
      add(ld.getBuffer(), ld.getIndex(), false, "");
    } else if (auto st = mlir::dyn_cast<StoreOp>(op)) {
      add(st.getBuffer(), st.getIndex(), true, "");
    } else if (auto cp = mlir::dyn_cast<CopyOp>(op)) {
      add(cp.getSrc(), Value(), false, "");
      add(cp.getDst(), Value(), true, "");
    } else if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op)) {
      std::string name = call.getCallee().str();
      auto it = sigs_.find(name);
      const sema::FuncSig *sig = it == sigs_.end() ? nullptr : &it->second;
      for (auto [i, x] : llvm::enumerate(call.getOperands())) {
        bool known = sig && i < sig->params.size();
        if (!holdsStorage(x.getType()) || (known && sig->params[i].spec))
          continue;
        b_.setInsertionPoint(op);
        llvm::SmallVector<Value> parts;
        storageLeaves(op->getLoc(), x, parts, leaves);
        for (Value part : parts)
          add(part, Value(), !known || mayWriteThrough(sig->params[i]), name);
      }
    }
  }

  auto lent = [&](const StorageKey &x, const StorageKey &y) {
    std::set<const Binding *> a, b;
    std::set<void *> seen, visited;
    lentFrom(x.first, in, a, seen);
    lentFrom(y.first, in, b, visited);
    return llvm::any_of(a, [&](const Binding *k) { return b.count(k); });
  };
  // What some iteration may write. A function's footprint says so.
  std::vector<const SpreadAccess *> writes;
  for (const SpreadAccess &a : all)
    if (a.write && (loop || (a.view && ownBinding(a.view))))
      writes.push_back(&a);
  if (!loop)
    for (const SpreadAccess &a : all)
      if (a.view && ownBinding(a.view))
        writes.push_back(&a);

  bool ok = true;
  std::set<std::pair<void *, void *>> goals = std::move(spread_->goals);
  std::vector<std::pair<Value, Value>> apart; // pairs of views, once each
  // `v.[i].a <- e` reads the element and writes it back: one goal, for
  // the write.
  std::set<std::pair<void *, void *>> stored;
  for (const SpreadAccess *w : writes)
    if (w->write && w->index)
      stored.insert(
          {w->buffer.getAsOpaquePointer(), w->index.getAsOpaquePointer()});
  for (const SpreadAccess &a : all) {
    Location l = a.op->getLoc();
    auto met = llvm::make_filter_range(
        writes, [&](const SpreadAccess *w) { return mayMeet(a, *w, lent); });
    if (met.empty())
      continue;
    if (a.published && !a.write)
      continue;
    std::string name = viewName(a.view ? a.view : a.buffer);
    if (a.published) {
      fail(n, cat("'", name,
                  "' was passed to a collective, which published it: every "
                  "iteration may read any of its cells and none may write "
                  "it until the next collective (ADR 0086)"));
      ok = false;
      break;
    }
    // Two ways to one buffer: views of it that share no cell, or an
    // error.
    for (const SpreadAccess *w : met) {
      if (a.view && w->view && sameView(a.view, w->view))
        continue;
      if (a.view && w->view &&
          llvm::any_of(apart, [&](const std::pair<Value, Value> &p) {
            return (sameView(p.first, a.view) && sameView(p.second, w->view)) ||
                   (sameView(p.first, w->view) && sameView(p.second, a.view));
          }))
        continue;
      Value x = a.view ? storageBuffer(a.view) : Value();
      Value y = w->view ? storageBuffer(w->view) : Value();
      if (!loop || !x || !y || !sameView(x, y)) {
        failAt(n, l,
               cat(a.callee.empty()
                       ? cat("this ", a.write ? "write" : "read", " of ")
                       : cat("'", a.callee, "' is passed "),
                   a.view ? cat("'", name, "'") : "a buffer",
                   a.view ? "" : " made in this spread's body",
                   a.callee.empty() ? "" : ", which",
                   " may share storage with '",
                   viewName(w->view ? w->view : w->buffer),
                   "', which the spread writes: index the buffer itself, or "
                   "a slice of it, so that the cells each iteration reaches "
                   "can be proved its own (ADR 0060)"));
        ok = false;
        break;
      }
      apart.emplace_back(a.view, w->view);
      b_.setInsertionPoint(loop);
      apartGoal(l, a.view, w->view,
                cat("'", name, "' and '", viewName(w->view),
                    "', which this spread's iterations share, do not "
                    "overlap"),
                "");
    }
    if (!ok)
      break;
    if (!a.view) {
      failAt(n, l,
             "this reaches a buffer the spread writes through a value chosen "
             "or returned in its body, so the cells each iteration reaches "
             "are not known: index the buffer itself, or a slice of it (ADR "
             "0060)");
      ok = false;
      break;
    }
    BindingPtr named = ownBinding(a.view);
    // A buffer passed on by name was checked at the call.
    if (named && !a.callee.empty() && a.slices.empty())
      continue;
    if (!named && spread_->collectives) {
      failAt(n, l,
             cat("a spread with collectives writes '", name,
                 "' in a way that a collective cannot follow yet: write it "
                 "by name, as in 'b.[i] <- v' (ADR 0086)"));
      ok = false;
      break;
    }
    BindingPtr owner = ownerOfView(a.view);
    if (a.write && !named && found && llvm::none_of(*found, [&](const auto &f) {
          return sameView(f.first, a.view);
        }))
      found->emplace_back(a.view, owner);
    if (a.index && !goals
                        .insert({a.buffer.getAsOpaquePointer(),
                                 a.index.getAsOpaquePointer()})
                        .second)
      continue;
    SpreadAccess shown = a;
    shown.write |= a.index && stored.count({a.buffer.getAsOpaquePointer(),
                                            a.index.getAsOpaquePointer()});
    ownedAccess(shown, name, owner);
  }
  // The field reads that turned out to name nothing are not code.
  for (mlir::Operation *f : llvm::reverse(leaves)) {
    bool kept = found && llvm::any_of(*found, [&](const auto &x) {
                  return x.first == f->getResult(0);
                });
    if (f->use_empty() && !kept)
      f->erase();
  }
  return ok;
}

bool Gen::isSpecState(Value v) {
  for (const auto &scope : scopes_)
    for (const auto &[name, b] : scope)
      if (b->spec && b->value && b->value == storageBuffer(v))
        return true;
  return false;
}

// The owner array `@owns` gives a view, or null for the identity.
BindingPtr Gen::ownerOfView(Value view) {
  for (const auto &[name, owner] : spread_->owners)
    if (BindingPtr b = lookup(name); b && sameView(b->value, view))
      return owner;
  return nullptr;
}

// The tile of a view, or null when an iteration owns the cell of its own
// number.
const Gen::SpreadTile *Gen::tileOfView(Value view) {
  return tileOfView(*spread_, view);
}

// Two names may be one buffer, whose cells then have one owner: every
// look for a view's tile gives the same one, whatever name it came by.
const Gen::SpreadTile *Gen::tileOfView(const SpreadScope &sc, Value view) {
  for (const auto &[name, tile] : sc.tiles) {
    Value v = tile.view;
    if (BindingPtr b = v ? nullptr : lookup(name))
      v = b->value;
    if (sameView(v, view))
      return &tile;
  }
  return nullptr;
}

contract::HavocOthersOp Gen::forgetOthers(Location l, Value buffer, Value iv,
                                          const BindingPtr &owner,
                                          const SpreadTile *tile) {
  if (owner || !tile)
    return create<contract::HavocOthersOp>(l, buffer, iv,
                                           owner ? owner->value : Value(),
                                           Value(), Value(), Value());
  return create<contract::HavocOthersOp>(l, buffer, iv, Value(), tile->base,
                                         tile->size, tile->lead);
}

// What a goal says of the cells an iteration owns.
std::string Gen::ownedBy(const BindingPtr &owner, const SpreadTile *tile) {
  if (owner)
    return cat(owner->name, ".[c] = ", spread_->var);
  return tile ? tile->text : cat("c = ", spread_->var);
}

// A tile's first cell and the one after its last.
std::pair<Value, Value> Gen::tileEnds(Location l, const SpreadTile &tile) {
  Type usize = types_.usize();
  auto proof = OverflowModeAttr::get(&ctx_, OverflowMode::proof);
  Value first = create<MulOp>(l, usize, tile.size, spread_->iv, proof);
  if (tile.base)
    first = create<AddOp>(l, usize, tile.base, first, proof);
  return {first, create<AddOp>(l, usize, first, tile.size, proof)};
}

// Whether cell `c` is in the iteration's tile. The differences are only
// of what the other half of the goal says is no smaller, and a tile's
// ends are exact, as a contract's arithmetic is.
Value Gen::inTile(Location l, Value c, const SpreadTile *tile) {
  if (!tile)
    return cmp(l, CmpPredicate::eq, c, spread_->iv);
  Type usize = types_.usize();
  auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
  if (tile->lead)
    return create<mlir::arith::AndIOp>(
        l, cmp(l, CmpPredicate::le, tile->lead, spread_->iv),
        cmp(l, CmpPredicate::eq, c,
            create<SubOp>(l, usize, spread_->iv, tile->lead, wrap)));
  Value at = c;
  if (tile->size) {
    auto [first, end] = tileEnds(l, *tile);
    return create<mlir::arith::AndIOp>(l, cmp(l, CmpPredicate::le, first, c),
                                       cmp(l, CmpPredicate::lt, c, end));
  }
  if (tile->base)
    at = create<SubOp>(l, usize, c, tile->base, wrap);
  Value own = cmp(l, CmpPredicate::eq, at, spread_->iv);
  if (!tile->base)
    return own;
  return create<mlir::arith::AndIOp>(l, cmp(l, CmpPredicate::le, tile->base, c),
                                     own);
}

// A usize from before the spread, which its body cannot change.
BindingPtr Gen::tileName(const Node &n, const SpreadScope &sc) {
  if (n.kind != NodeKind::Name)
    return nullptr;
  BindingPtr b = lookup(n.text);
  return b && sc.outside.count(b.get()) && b->value && !b->isMutable &&
                 !b->spec && b->type == types_.usize()
             ? b
             : nullptr;
}

std::optional<uint64_t> Gen::tileLiteral(const Node &n) {
  uint64_t v = 0;
  if (n.kind != NodeKind::IntLit || llvm::StringRef(n.text).getAsInteger(10, v))
    return std::nullopt;
  return v;
}

// The `+`, `-` or `*` that `n` is, a call of the prelude's function for
// it, and its operands; 0 for anything else.
char Gen::indexOp(const Node &n, const Node *&a, const Node *&c) {
  if (n.kind != NodeKind::Apply || n.kids.size() != 3 ||
      n.kids[0]->kind != NodeKind::Name || n.kids[0]->flags != "prelude")
    return 0;
  a = n.kids[1].get();
  c = n.kids[2].get();
  return llvm::StringSwitch<char>(n.kids[0]->text)
      .Case("add", '+')
      .Case("sub", '-')
      .Case("mul", '*')
      .Default(0);
}

// Adds `n`, or takes it away, to `out`; false when it is no such sum. What
// is neither the variable nor known before the spread, such as an inner
// loop's variable, is left out: the goal says that it stays in the tile.
bool Gen::readIndex(const Node &n, bool add, const SpreadScope &sc,
                    const std::map<std::string, const Node *> &lets,
                    TileIndex &out, unsigned depth) {
  if (depth > 16)
    return false;
  if (n.kind == NodeKind::Name) {
    if (n.text == sc.var) {
      if (!add || out.scaled)
        return false;
      out.scaled = true;
      return true;
    }
    if (auto it = lets.find(n.text); it != lets.end())
      return readIndex(*it->second, add, sc, lets, out, depth + 1);
    if (tileName(n, sc))
      (add ? out.plus : out.minus).insert(n.text);
    return true;
  }
  if (auto v = tileLiteral(n)) {
    if (add)
      out.literal += *v;
    return true;
  }
  const Node *a = nullptr, *c = nullptr;
  char op = indexOp(n, a, c);
  if (op == '+' || op == '-')
    return readIndex(*a, add, sc, lets, out, depth + 1) &&
           readIndex(*c, add == (op == '+'), sc, lets, out, depth + 1);
  if (op == '*')
    for (auto [var, scale] : {std::pair{a, c}, std::pair{c, a}}) {
      if (var->kind != NodeKind::Name || var->text != sc.var)
        continue;
      if (!add || out.scaled || (!tileLiteral(*scale) && !tileName(*scale, sc)))
        return false;
      out.scaled = true;
      out.scale = scale;
      return true;
    }
  return !syntax::containsNode(n, [&](const Node &x) {
    return x.kind == NodeKind::Name && x.text == sc.var;
  });
}

// `g.a.b` as the source writes it, or nothing when `n` is not a name or a
// field of one.
static std::string placeText(const Node &n) {
  if (n.kind == NodeKind::Name)
    return n.text;
  if (n.kind != NodeKind::Field || n.kids.empty())
    return {};
  std::string of = placeText(*n.kids[0]);
  return of.empty() ? of : cat(of, ".", n.text);
}

// The buffer that `n`, a name or a field of one, is at the start of a
// spread, or null when a name in it is bound in the body.
Value Gen::placeView(Location l, const Node &n, SpreadScope &sc) {
  if (n.kind == NodeKind::Name) {
    BindingPtr b = lookup(n.text);
    return b && !b->spec ? b->value : Value();
  }
  Value of = placeView(l, *n.kids[0], sc);
  auto rt = of ? mlir::dyn_cast<RecordType>(of.getType()) : RecordType();
  std::optional<unsigned> i =
      rt ? rt.fieldIndex(n.text) : std::optional<unsigned>();
  if (!i || rt.isSpecField(*i))
    return {};
  sc.tileReads.push_back(
      create<FieldOp>(l, rt.getFieldTypes()[*i], of, b_.getStringAttr(n.text)));
  return sc.tileReads.back()->getResult(0);
}

// The tiles of the buffers a spread's body indexes, read from the indices
// it writes at (#76). `dst.[4 * i + j]` gives tiles of 4, and
// `dst.[i - lo]` cell `i - lo`. This only proposes who owns what: each
// access is a goal, so a wrong guess fails and never lets a race through.
void Gen::findTiles(Location l, const Node &body, SpreadScope &sc) {
  std::map<std::string, const Node *> lets;
  std::map<std::string, std::vector<const Node *>> writes, all;
  std::map<std::string, const Node *> fields; // the buffers that are fields
  std::function<void(const Node &)> scan = [&](const Node &n) {
    if (n.kind == NodeKind::Assert || n.kind == NodeKind::Assume)
      return;
    if (n.kind == NodeKind::LetIn && n.kids.size() > 3 &&
        n.kids[0]->kids.empty())
      lets.emplace(n.text, n.kids[3].get());
    auto indexed = [](const Node &x) {
      return x.kind == NodeKind::Index && x.kids.size() == 2
                 ? placeText(*x.kids[0])
                 : std::string();
    };
    if (std::string of = indexed(n); !of.empty()) {
      const Node *at = n.kids[1].get();
      all[of].push_back(at->kind == NodeKind::Range ? at->kids[0].get() : at);
      if (n.kids[0]->kind == NodeKind::Field)
        fields.emplace(of, n.kids[0].get());
    }
    if (n.kind == NodeKind::Assign)
      if (std::string of = indexed(*n.kids[0]); !of.empty())
        writes[of].push_back(n.kids[0]->kids[1].get());
    for (const syntax::NodePtr &k : n.kids)
      if (k)
        scan(*k);
  };
  scan(body);
  for (const auto &[name, every] : all) {
    if (sc.owners.count(name))
      continue;
    auto w = writes.find(name);
    const auto &indices = w == writes.end() ? every : w->second;
    std::optional<TileIndex> tile;
    auto scaleText = [](const TileIndex &t) {
      return t.scale ? t.scale->text : std::string("1");
    };
    bool ok = true;
    for (const Node *n : indices) {
      TileIndex t;
      ok = ok && readIndex(*n, true, sc, lets, t) && t.scaled;
      if (!ok)
        break;
      if (!tile) {
        tile = t;
        continue;
      }
      ok = scaleText(*tile) == scaleText(t);
      tile->literal = std::min(tile->literal, t.literal);
      // Only what every index adds moves the first tile.
      for (auto part : {&TileIndex::plus, &TileIndex::minus}) {
        std::multiset<std::string> both;
        std::set_intersection(((*tile).*part).begin(), ((*tile).*part).end(),
                              (t.*part).begin(), (t.*part).end(),
                              std::inserter(both, both.begin()));
        (*tile).*part = std::move(both);
      }
    }
    if (!ok || !tile)
      continue;
    SpreadTile out;
    if (auto f = fields.find(name); f != fields.end()) {
      out.view = placeView(l, *f->second, sc);
      if (!out.view || !elementType(out.view.getType()))
        continue;
    }
    if (!tile->minus.empty()) {
      // `i - lo`, one cell for each iteration.
      if (tile->minus.size() > 1 || !tile->plus.empty() || tile->literal ||
          tile->scale)
        continue;
      out.lead = lookup(*tile->minus.begin())->value;
      out.text = cat("c = ", sc.var, " - ", *tile->minus.begin());
      sc.tiles[name] = std::move(out);
      continue;
    }
    Type usize = types_.usize();
    auto constant = [&](uint64_t v) -> Value {
      return create<ConstantOp>(
          l, usize,
          b_.getIntegerAttr(b_.getIntegerType(kWidth), llvm::APInt(kWidth, v)));
    };
    std::string from;
    auto add = [&](Value v, const std::string &text) {
      out.base = out.base ? Value(create<AddOp>(l, usize, out.base, v,
                                                OverflowModeAttr::get(
                                                    &ctx_, OverflowMode::wrap)))
                          : v;
      from = from.empty() ? text : cat(from, " + ", text);
    };
    for (const std::string &p : tile->plus)
      add(lookup(p)->value, p);
    if (tile->literal)
      add(constant(tile->literal), std::to_string(tile->literal));
    if (out.base)
      out.text = cat("c = ", from, " + ", sc.var);
    if (tile->scale) {
      auto v = tileLiteral(*tile->scale);
      if (v && *v == 0)
        continue;
      if (!v || *v != 1) {
        out.size = v ? constant(*v) : lookup(tile->scale->text)->value;
        std::string first = cat(from.empty() ? from : cat(from, " + "),
                                tile->scale->text, " * ", sc.var);
        out.text = cat("c in ", first, " .. ", first, " + ", tile->scale->text);
      }
    }
    if (out.base || out.size)
      sc.tiles[name] = std::move(out);
  }
}

// The goal that the iteration owns every cell of its view that `a`
// reaches.
void Gen::ownedAccess(const SpreadAccess &a, const std::string &name,
                      const BindingPtr &owner) {
  Location l = a.op->getLoc();
  b_.setInsertionPoint(a.op);
  Type usize = types_.usize();
  auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
  // The slices' bounds goals make these sums exact.
  auto plus = [&](Value x, Value y) -> Value {
    return exactWrap(create<AddOp>(l, usize, x, y, wrap));
  };
  auto cell = [&](Value i) -> Value {
    return create<FromIndexOp>(l, usize, i);
  };
  Value from;
  for (SliceOp s : a.slices)
    from = from ? plus(from, cell(s.getLo())) : cell(s.getLo());
  const SpreadTile *tile = owner ? nullptr : tileOfView(a.view);
  std::string by = ownedBy(owner, tile);
  Value ok;
  llvm::SmallVector<Value> access{spread_->iv};
  if (a.index) {
    Value at = from ? plus(from, cell(a.index)) : cell(a.index);
    access.push_back(at);
    ok = owner ? ownedCell(l, at, from ? Value() : a.index, owner)
               : inTile(l, at, tile);
  } else {
    Value len = cell(create<LenOp>(l, b_.getIndexType(), a.buffer));
    if (!from)
      from = cell(create<mlir::arith::ConstantIndexOp>(l, 0));
    Value to = plus(from, len);
    access.append({from, to});
    if (owner) {
      auto all = create<contract::ForallOp>(l, b_.getI1Type());
      all->setAttr("pia.binder", b_.getStringAttr("c"));
      OpBuilder::InsertionGuard guard(b_);
      Block *block = b_.createBlock(&all->getRegion(0), {}, {usize}, {l});
      Value c = block->getArgument(0);
      Value in =
          create<mlir::arith::AndIOp>(l, cmp(l, CmpPredicate::le, from, c),
                                      cmp(l, CmpPredicate::lt, c, to));
      create<contract::YieldOp>(
          l, implies(l, in, ownedCell(l, c, Value(), owner)));
      ok = all->getResult(0);
    } else {
      Value zero = cell(create<mlir::arith::ConstantIndexOp>(l, 0));
      Value one = cell(create<mlir::arith::ConstantIndexOp>(l, 1));
      Value own;
      if (tile && tile->size) {
        auto [first, end] = tileEnds(l, *tile);
        own = create<mlir::arith::AndIOp>(l,
                                          cmp(l, CmpPredicate::le, first, from),
                                          cmp(l, CmpPredicate::le, to, end));
      } else {
        own = create<mlir::arith::AndIOp>(l, cmp(l, CmpPredicate::eq, len, one),
                                          inTile(l, from, tile));
      }
      ok = create<mlir::arith::OrIOp>(l, cmp(l, CmpPredicate::eq, len, zero),
                                      own);
    }
  }
  if (ok.getDefiningOp<contract::ForallOp>())
    b_.setInsertionPoint(a.op);
  auto as = accessGoal(l, ok, access, name, a.write);
  if (!a.callee.empty())
    as->setAttr("pia.passes", b_.getUnitAttr());
  as->setAttr(
      "pia.claim",
      b_.getStringAttr(a.callee.empty()
                           ? cat("the iteration owns the cell it ",
                                 a.write ? "writes" : "reads", " in '", name,
                                 "' (", by, ")")
                           : cat("the iteration owns every cell it passes to '",
                                 a.callee, "' of '", name, "' (", by, ")")));
}

// Whether the iteration owns cell `c`, or `at` as an index.
Value Gen::ownedCell(Location l, Value c, Value at, const BindingPtr &owner) {
  if (owner)
    c = create<LoadOp>(l, elementType(owner->type), owner->value,
                       at ? at : toIndex(l, c));
  return cmp(l, CmpPredicate::eq, c, spread_->iv);
}

// `fail` at the node of `n` that an op was made for.
void Gen::failAt(const Node &n, Location l, const std::string &message) {
  const Node *at = nullptr;
  std::function<void(const Node &)> find = [&](const Node &x) {
    if (!at && loc(x) == l)
      at = &x;
    for (const NodePtr &k : x.kids)
      if (k && !at)
        find(*k);
  };
  find(n);
  fail(at ? *at : n, message);
}

// Whether a value of type `t` holds a function to call: a reference, or
// a box over a concept.
bool Gen::holdsCode(Type t, unsigned depth) {
  if (mlir::isa<mlir::FunctionType>(t))
    return true;
  if (Type e = elementType(t))
    return holdsCode(e, depth);
  auto rt = mlir::dyn_cast<RecordType>(t);
  // Past any type nests by value, it is taken to.
  if (!rt || depth > 16)
    return rt != nullptr;
  return isConceptBox(rt.getName().str()) ||
         llvm::any_of(rt.getFieldTypes(),
                      [&](Type f) { return holdsCode(f, depth + 1); });
}

// A generator's run is its parameters' alone, so that two copies of a
// frame, stepped apart, give the same values (Generators.cpp). Its body may
// only compute: it may not reach a foreign function, whose answers may
// change, or code it cannot see. Module state is refused before, as a
// parameter the frame cannot keep.
void Gen::checkGenerators(const Node &program) {
  module_.walk([&](mlir::func::FuncOp gen) {
    auto sig = sigs_.find(gen.getSymName().str());
    if (sig == sigs_.end() || !sig->second.item ||
        !llvm::StringRef(sig->second.item->flags).contains("generator_body"))
      return;
    std::set<mlir::Operation *> seen;
    std::string foreign;
    bool unseen = false;
    std::function<bool(mlir::Operation *)> reaches =
        [&](mlir::Operation *op) -> bool {
      if (op->hasAttr("pia.in_contract"))
        return false;
      if (mlir::isa<mlir::func::CallIndirectOp, BoxCallOp, BoxDropOp>(op))
        return unseen = true;
      mlir::func::FuncOp f;
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
        f = module_.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
      if (!f || f->hasAttr(PiaDialect::getSpecAttrName()) ||
          f->hasAttr(PiaDialect::getLemmaAttrName()))
        return false;
      auto callee = sigs_.find(f.getSymName().str());
      if (f->hasAttr("pia.extern") || f->hasAttr("pia.one_task") ||
          f->hasAttr("pia.impure")) {
        foreign = callee == sigs_.end() ? f.getSymName().str()
                                        : callee->second.source();
        return true;
      }
      if (f->hasAttr(PiaDialect::getImportAttrName()) &&
          llvm::any_of(f.getArgumentTypes(),
                       [&](Type t) { return holdsCode(t); }))
        return unseen = true;
      if (!seen.insert(f).second)
        return false;
      return f
          .walk([&](mlir::Operation *inner) {
            return reaches(inner) ? mlir::WalkResult::interrupt()
                                  : mlir::WalkResult::advance();
          })
          .wasInterrupted();
    };
    gen.walk([&](mlir::Operation *op) {
      if (!reaches(op))
        return mlir::WalkResult::advance();
      failAt(program, op->getLoc(),
             unseen ? "a generator cannot call through a function reference or "
                      "a box: the function it holds may answer differently "
                      "each time, and two copies of a generator must yield the "
                      "same values"
                    : cat("a generator cannot reach '", foreign,
                          "', which may answer differently each time, since "
                          "two copies of a generator must yield the same "
                          "values; call it first and pass what it gave"));
      return mlir::WalkResult::interrupt();
    });
  });
}

// A foreign function not declared `@threadsafe` may be called from one
// task only (docs/concurrency.md, section 3), so no spread's body may
// reach one, through any number of calls. Nor may it call through a
// reference, whose function is not known here.
void Gen::checkOneTask(const Node &program) {
  struct Reach {
    std::string foreign; // what only one task may call, or empty
    bool reference = false;
    bool imported = false; // `foreign` is another module's function
  };
  // Each function once for a call, so recursion ends and hides nothing.
  std::set<mlir::Operation *> seen, visited;
  std::function<Reach(mlir::Operation *)> reach;
  auto within = [&](mlir::func::FuncOp f) {
    Reach found;
    f.walk([&](mlir::Operation *inner) {
      Reach r = reach(inner);
      if (r.foreign.empty() && !r.reference)
        return mlir::WalkResult::advance();
      found = std::move(r);
      return mlir::WalkResult::interrupt();
    });
    return found;
  };
  // The functions that `v` holds; false where one is not known here.
  std::function<bool(Value, llvm::SmallVectorImpl<mlir::func::FuncOp> &)>
      codeIn = [&](Value v, llvm::SmallVectorImpl<mlir::func::FuncOp> &named) {
        if (!holdsCode(v.getType()))
          return true;
        if (auto code = v.getDefiningOp<mlir::func::ConstantOp>()) {
          auto g = module_.lookupSymbol<mlir::func::FuncOp>(code.getValue());
          if (!g || g->hasAttr("pia.one_task") ||
              (g->hasAttr(PiaDialect::getImportAttrName()) &&
               llvm::any_of(g.getArgumentTypes(),
                            [&](Type t) { return holdsCode(t); })))
            return false;
          if (seen.insert(g).second)
            named.push_back(g);
          return true;
        }
        auto record = v.getDefiningOp<RecordOp>();
        return record && llvm::all_of(record->getOperands(), [&](Value part) {
                 return codeIn(part, named);
               });
      };
  reach = [&](mlir::Operation *op) -> Reach {
    // Module state reached without a parameter, as an exported function's
    // wrapper does.
    if (auto state = mlir::dyn_cast<StateOp>(op);
        state && !op->hasAttr("pia.per_thread") && !op->hasAttr("pia.locked") &&
        !op->hasAttr("pia.sided"))
      return {state.getSymbol().str()};
    // A box over a concept dispatches to its object's function.
    if (mlir::isa<mlir::func::CallIndirectOp, BoxCallOp, BoxDropOp>(op))
      return {"", true};
    // A step of a generator or of a task runs its body, which no call names.
    if (auto step = mlir::dyn_cast<GeneratorOp>(op); step && !step.getStart()) {
      auto body = module_.lookupSymbol<mlir::func::FuncOp>(step.getBody());
      return body && seen.insert(body).second ? within(body) : Reach{};
    }
    auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
    if (!call || op->hasAttr("pia.in_contract"))
      return {};
    auto f = module_.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
    if (!f || f->hasAttr("pia.spec") || f->hasAttr("pia.lemma"))
      return {};
    if (f->hasAttr("pia.one_task")) {
      auto it = sigs_.find(f.getSymName().str());
      return {it == sigs_.end() ? f.getSymName().str() : it->second.source(),
              false, f->hasAttr(PiaDialect::getImportAttrName())};
    }
    // Another module may call a function that it is given, which is looked at
    // where the call here names it.
    if (f->hasAttr(PiaDialect::getImportAttrName()))
      for (Value v : call.getOperands()) {
        llvm::SmallVector<mlir::func::FuncOp> named;
        if (!codeIn(v, named))
          return {"", true};
        for (mlir::func::FuncOp g : named)
          if (Reach r = within(g); !r.foreign.empty() || r.reference)
            return r;
      }
    return seen.insert(f).second ? within(f) : Reach{};
  };
  // What only a loop's invariant reads. Every loop of a function states the
  // invariants of the statics that the function reaches, a loop inside a
  // spread too, and that runs nothing.
  std::function<bool(mlir::Operation *)> stated =
      [&](mlir::Operation *op) -> bool {
    if (mlir::isa<contract::InvariantOp>(op))
      return true;
    if (mlir::isa<mlir::scf::YieldOp>(op))
      return mlir::isa<mlir::scf::IfOp>(op->getParentOp()) &&
             stated(op->getParentOp());
    // A match in an invariant takes out more than its arm uses.
    if (op->use_empty())
      return mlir::isOpTriviallyDead(op);
    return llvm::all_of(op->getUsers(), stated) &&
           (!mlir::isa<mlir::func::CallOp>(op) ||
            op->hasAttr("pia.in_contract"));
  };
  module_.walk([&](mlir::scf::ForOp loop) {
    if (!loop->hasAttr("pia.spread"))
      return;
    std::set<const void *> told;
    loop.getBody()->walk([&](mlir::Operation *op) {
      // The thread an iteration runs on has a state of its own, of which the
      // proof of the function around the spread knows nothing.
      if (!mlir::isa<ShareOp, contract::HavocOthersOp>(op))
        for (Value v : op->getOperands()) {
          auto arg = mlir::dyn_cast<mlir::BlockArgument>(v);
          auto fn = arg ? mlir::dyn_cast<mlir::func::FuncOp>(
                              arg.getOwner()->getParentOp())
                        : mlir::func::FuncOp();
          auto own = fn ? fn.getArgAttrOfType<mlir::StringAttr>(
                              arg.getArgNumber(), "pia.per_thread")
                        : mlir::StringAttr();
          if (!own || stated(op) ||
              !told.insert(op->getLoc().getAsOpaquePointer()).second)
            continue;
          failAt(program, op->getLoc(),
                 cat("a spread cannot use '", own.str(),
                     "', which is @per_thread: its iterations run on several "
                     "threads, and each has one of its own"));
          return;
        }
      seen.clear();
      Reach r = reach(op);
      if (r.foreign.empty() && !r.reference)
        return;
      std::string callee;
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op)) {
        auto it = sigs_.find(call.getCallee().str());
        callee =
            it == sigs_.end() ? call.getCallee().str() : it->second.source();
      }
      // A reference's proxy has no name in the program.
      std::string via = callee == r.foreign || callee.empty() ||
                                llvm::StringRef(callee).contains('#')
                            ? ""
                            : cat(", through '", callee, "'");
      if (r.reference)
        failAt(program, op->getLoc(),
               cat("a spread cannot call through a function reference or a "
                   "box",
                   via,
                   ": iterations run at the same time, and the function it "
                   "holds may be one that only one task may call"));
      else if (r.imported)
        failAt(program, op->getLoc(),
               cat("a spread cannot call '", r.foreign, "'", via,
                   ": iterations run at the same time, and its module says "
                   "only one task may call it (@one_task), since it may "
                   "use the module's state or call a foreign function not "
                   "marked @threadsafe or @serial"));
      else
        failAt(program, op->getLoc(),
               cat("a spread cannot call the foreign function '", r.foreign,
                   "'", via,
                   ": iterations run at the same time, and its declaration "
                   "does not say that calls of it may overlap; mark it "
                   "@threadsafe if the C library promises that, or "
                   "@serial for a lock around each call"));
    });
  });
  // `@threadsafe` on a Pia function: it may run beside anything, so neither
  // may it reach what only one task may call. An instance of a generic is
  // checked with the functions it was given, and the call to blame is the
  // last one on the way there that the program itself wrote.
  std::function<bool(mlir::func::FuncOp, std::string &, Location &)> find =
      [&](mlir::func::FuncOp f, std::string &what, Location &at) -> bool {
    bool found = false;
    f.walk([&](mlir::Operation *op) {
      seen.clear();
      Reach r = reach(op);
      if (r.foreign.empty() && !r.reference)
        return mlir::WalkResult::advance();
      found = true;
      what = r.reference ? "calls through a function reference or a box, whose "
                           "function may be one that only one task may call"
                         : cat("reaches '", r.foreign,
                               "', which only one task may call");
      auto it = sigs_.find(f.getSymName().str());
      if (it == sigs_.end() || !it->second.item ||
          fromModule(*it->second.item).empty())
        at = op->getLoc();
      mlir::func::FuncOp next;
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
        next = module_.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
      else if (auto step = mlir::dyn_cast<GeneratorOp>(op))
        next = module_.lookupSymbol<mlir::func::FuncOp>(step.getBody());
      if (next && !next.isExternal() && !next->hasAttr("pia.one_task") &&
          visited.insert(next).second)
        find(next, what, at);
      return mlir::WalkResult::interrupt();
    });
    return found;
  };
  // The program's own call that hands `f` module state, which a function
  // takes as a parameter the source does not show.
  std::function<void(mlir::func::FuncOp, Location &)> stateful =
      [&](mlir::func::FuncOp f, Location &at) {
        f.walk([&](mlir::func::CallOp call) {
          auto next =
              module_.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
          auto taken =
              next ? next->getAttrOfType<mlir::ArrayAttr>("pia.task_statics")
                   : mlir::ArrayAttr();
          if (!taken || taken.empty() || !visited.insert(next).second)
            return mlir::WalkResult::advance();
          auto it = sigs_.find(f.getSymName().str());
          if (it == sigs_.end() || !it->second.item ||
              fromModule(*it->second.item).empty())
            at = call.getLoc();
          stateful(next, at);
          return mlir::WalkResult::interrupt();
        });
      };
  module_.walk([&](mlir::func::FuncOp f) {
    if (!f->hasAttr("pia.threadsafe") || f->hasAttr("pia.one_task") ||
        f.isExternal())
      return;
    std::string what;
    Location at = f.getLoc();
    visited.clear();
    auto taken = f->getAttrOfType<mlir::ArrayAttr>("pia.task_statics");
    if (taken && !taken.empty()) {
      what = cat("uses the module state '",
                 mlir::cast<mlir::StringAttr>(taken[0]).str(), "'");
      stateful(f, at);
    } else if (!find(f, what, at)) {
      return;
    }
    auto it = sigs_.find(f.getSymName().str());
    failAt(program, at,
           cat("'",
               it == sigs_.end() ? f.getSymName().str() : it->second.source(),
               "' is @threadsafe, so it may run on several threads at once, "
               "but it ",
               what));
  });
}

// A function that waits, or that is lent what lets a task stop (`@waits` on its
// type), shares its thread with other tasks, so it may not call, through any
// number of calls, a foreign function declared `@blocking`
// (docs/concurrency.md, "Blocking calls"). `@allow(blocking)` on it, or on a
// function between the two, accepts that. What a function reference or a box
// holds is not known here, so a call through one is not checked.
void Gen::checkBlocking(const Node &program) {
  llvm::DenseSet<mlir::Operation *> seen;
  // The blocking function that `op` reaches, or null.
  std::function<mlir::func::FuncOp(mlir::Operation *)> reach =
      [&](mlir::Operation *op) -> mlir::func::FuncOp {
    auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
    if (!call || op->hasAttr("pia.in_contract"))
      return {};
    auto f = module_.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
    if (!f || f->hasAttr("pia.spec") || f->hasAttr("pia.lemma") ||
        f->hasAttr("pia.may_block"))
      return {};
    if (f->hasAttr("pia.blocking"))
      return f;
    // One that waits is checked by itself.
    if (sharesThread(f) || !seen.insert(f).second)
      return {};
    mlir::func::FuncOp found;
    f.walk([&](mlir::Operation *inner) {
      found = reach(inner);
      return found ? mlir::WalkResult::interrupt()
                   : mlir::WalkResult::advance();
    });
    return found;
  };
  auto nameOf = [&](mlir::func::FuncOp f) {
    auto it = sigs_.find(f.getSymName().str());
    return it == sigs_.end() ? f.getSymName().str() : it->second.source();
  };
  for (auto fn : module_.getOps<mlir::func::FuncOp>()) {
    if (fn->hasAttr("pia.may_block") || fn->hasAttr("pia.spec") ||
        fn->hasAttr("pia.lemma") || !sharesThread(fn))
      continue;
    fn.walk([&](mlir::Operation *op) {
      seen.clear();
      mlir::func::FuncOp blocks = reach(op);
      if (!blocks)
        return;
      auto callee = module_.lookupSymbol<mlir::func::FuncOp>(
          mlir::cast<mlir::func::CallOp>(op).getCallee());
      failAt(
          program, op->getLoc(),
          cat("a function that waits cannot call '", nameOf(blocks), "'",
              callee == blocks ? "" : cat(", through '", nameOf(callee), "'"),
              ": it is @blocking, so it may keep every task on this "
              "thread from going on; mark the function that waits "
              "@allow(blocking) to accept that"));
    });
  }
}

// What runs with the lock of a `@locked` state held (ADR 0132, section 9), from
// the call in the wrapper that took it on. It must end soon, without waiting
// for another thread that may want the lock: so it may not name the state
// again through another function, nor take the locks of this module's states
// in two orders. The locks of another module's states come after this one's,
// since imports have no cycle and what is not known here, a function reference
// or a box, may not be called.
void Gen::checkLocked(const Node &program) {
  auto funcs = module_.getOps<mlir::func::FuncOp>();
  auto nameOf = [&](mlir::func::FuncOp f) {
    auto it = sigs_.find(f.getSymName().str());
    std::string name =
        it == sigs_.end() ? f.getSymName().str() : it->second.source();
    return std::string(sema::behindWrapper(name));
  };
  auto stateOf = [](llvm::StringRef symbol) {
    symbol.consume_front("__pia_state_");
    return symbol.substr(symbol.rfind('$') + 1).str();
  };
  auto locksOf = [](mlir::func::FuncOp f) {
    llvm::SmallVector<llvm::StringRef> out;
    for (auto lock : f.getOps<StateLockOp>())
      if (!lock.getGive())
        out.push_back(lock.getSymbol());
    return out;
  };
  // The locks taken while each is held, where, and by which function's lock.
  std::map<std::string, std::map<std::string, std::pair<Location, std::string>>>
      after;
  for (auto fn : funcs) {
    llvm::SmallVector<llvm::StringRef> held = locksOf(fn);
    if (held.empty())
      continue;
    for (size_t i = 0; i + 1 < held.size(); ++i)
      after[held[i].str()].try_emplace(held[i + 1].str(), fn.getLoc(),
                                       nameOf(fn));
    auto refuse = [&](Location at, const std::string &why) {
      failAt(program, at,
             cat("this runs with the lock of '", stateOf(held.back()),
                 "' held, since '", nameOf(fn), "' names that @locked state, ",
                 why));
    };
    llvm::DenseSet<mlir::Operation *> seen;
    std::function<void(mlir::func::FuncOp)> follow = [&](mlir::func::FuncOp f) {
      f.walk([&](mlir::Operation *op) {
        Location at = op->getLoc();
        if (op->hasAttr("pia.in_contract"))
          return;
        if (mlir::isa<mlir::func::CallIndirectOp, BoxCallOp, BoxDropOp>(op)) {
          refuse(at, "and it calls through a function reference or a "
                     "box, whose function may want the lock too");
          return;
        }
        if (op->hasAttr("pia.spread")) {
          refuse(at, "and it starts a spread, whose threads may want "
                     "the lock too");
          return;
        }
        auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
        auto next =
            call ? module_.lookupSymbol<mlir::func::FuncOp>(call.getCallee())
                 : mlir::func::FuncOp();
        if (!next || next->hasAttr("pia.spec") || next->hasAttr("pia.lemma"))
          return;
        std::string name = nameOf(next);
        // The function that calls a borrowed closure.
        if (llvm::StringRef(name).ends_with("@call")) {
          refuse(at, "and it calls through a function reference or a "
                     "box, whose function may want the lock too");
          return;
        }
        if (next->hasAttr("pia.blocking")) {
          refuse(at, cat("and it calls '", name,
                         "', which is @blocking, so whoever wants the "
                         "lock may wait for long"));
          return;
        }
        if (next->hasAttr("pia.acquires")) {
          refuse(at, cat("and it calls '", name,
                         "', which takes another lock (@acquires)"));
          return;
        }
        // A function with a body here may reenter through what it calls, which
        // is refused there.
        if (next->hasAttr("pia.may_spread")) {
          refuse(at, cat("and it calls '", name,
                         "', which starts a spread, where a task may stop "
                         "while others want the lock"));
          return;
        }
        if (next->hasAttr("pia.suspends") || next->hasAttr("pia.reenters") ||
            (next->hasAttr("pia.may_reenter") && next.isDeclaration())) {
          refuse(at, cat("and it calls '", name,
                         "', which may wait or run code that wants the "
                         "lock too"));
          return;
        }
        if (next->hasAttr(PiaDialect::getImportAttrName()) &&
            llvm::any_of(next.getArgumentTypes(),
                         [&](Type t) { return holdsCode(t); })) {
          refuse(at, cat("and it gives '", name,
                         "' of another module a function to call, "
                         "which may want the lock too"));
          return;
        }
        llvm::SmallVector<llvm::StringRef> wanted = locksOf(next);
        for (llvm::StringRef w : wanted) {
          if (llvm::is_contained(held, w)) {
            refuse(at, cat("and it calls '", name,
                           "', which takes that lock again and would "
                           "wait for ever; give the function the "
                           "state's value as an 'inout' parameter"));
            return;
          }
          for (llvm::StringRef h : held)
            after[h.str()].try_emplace(w.str(), at, nameOf(fn));
        }
        if (seen.insert(next).second)
          follow(next);
      });
    };
    follow(fn);
  }
  // Two states whose locks are each taken while the other's is held.
  for (const auto &[first, taken] : after)
    for (const auto &[next, how] : taken) {
      std::set<std::string> reached;
      std::vector<std::string> todo{next};
      while (!todo.empty()) {
        std::string s = todo.back();
        todo.pop_back();
        if (!reached.insert(s).second)
          continue;
        if (auto it = after.find(s); it != after.end())
          for (const auto &[t, where] : it->second)
            todo.push_back(t);
      }
      if (!reached.contains(first))
        continue;
      std::string other = "other code takes";
      if (auto back = after[next].find(first); back != after[next].end())
        other = cat("'", back->second.second, "' takes");
      failAt(program, how.first,
             cat("'", how.second, "' takes the lock of '", stateOf(next),
                 "' while it holds that of '", stateOf(first), "', and ", other,
                 " them the other way round, so two threads could wait for "
                 "each other for ever; a function that names both takes them "
                 "in the order the module defines them"));
      return;
    }
}

// Locks that keep their thread are taken in rising order of level, so no two
// threads wait for each other for ever (docs/concurrency.md, "Locks"). A
// function marked `@acquires(n)` runs the functions it is given under a lock
// of level n: what they reach may only take higher ones, and may not block,
// start a spread or call code that is not known here. All else it reaches
// takes locks of level n or higher. Each instance of a generic is checked with
// the functions it was given. An exported function that may take a lock says
// so in its interface, with a level no higher than any it takes.
void Gen::checkAcquires(const Node &program) {
  auto funcs = module_.getOps<mlir::func::FuncOp>();
  if (llvm::none_of(
          funcs,
          [](mlir::func::FuncOp f) { return f->hasAttr("pia.acquires"); }) &&
      llvm::none_of(entries_, [](const auto &e) {
        return attributeOf(*e.second->kids[1], "acquires");
      }))
    return;
  auto levelOf = [](mlir::func::FuncOp f) -> std::optional<int64_t> {
    if (auto a = f->getAttrOfType<mlir::IntegerAttr>("pia.acquires"))
      return a.getInt();
    return std::nullopt;
  };
  // An instance's name ends with the lambdas it was made for.
  auto nameOf = [&](mlir::func::FuncOp f) {
    auto it = sigs_.find(f.getSymName().str());
    std::string name =
        it == sigs_.end() ? f.getSymName().str() : it->second.source();
    return name.substr(0, name.find_first_of("[@"));
  };
  auto calleeOf = [&](mlir::Operation *op) -> mlir::func::FuncOp {
    auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
    if (!call || op->hasAttr("pia.in_contract"))
      return {};
    auto f = module_.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
    return f && !f->hasAttr("pia.spec") && !f->hasAttr("pia.lemma")
               ? f
               : mlir::func::FuncOp();
  };
  // The functions that an instance was given, by symbol.
  auto givenTo = [&](llvm::StringRef symbol) {
    llvm::StringSet<> given;
    for (const auto &[key, names] : givenFunctions_)
      if (symbol == key || symbol.starts_with(cat(key, "<")))
        given.insert(names.begin(), names.end());
    return given;
  };

  struct Found {
    std::string what;  // empty for nothing
    std::string via;   // the function that is called at `at`
    Location at;       // the first call on the way that the program wrote
    bool under = true; // whether it runs under the lock
    bool named = true; // whether `via` would name what the call names
    bool known = true; // whether it is known what is called in the end
  };
  for (auto fn : funcs) {
    std::optional<int64_t> held = levelOf(fn);
    if (!held || fn.isExternal())
      continue;
    llvm::StringSet<> given = givenTo(fn.getSymName());
    auto isGiven = [&](mlir::func::FuncOp f) {
      llvm::StringRef name = f.getSymName();
      return given.contains(name) ||
             given.contains(name.take_front(name.find('<')));
    };
    // Each function is followed once under the lock and once outside it.
    llvm::DenseSet<mlir::Operation *> seen[2];
    std::function<Found(mlir::Operation *, bool)> reach =
        [&](mlir::Operation *op, bool under) -> Found {
      Location at = op->getLoc();
      Found nothing{"", "", at};
      Found unknown{"calls through a function reference or a box, whose "
                    "function may take any lock",
                    "",
                    at,
                    true,
                    false,
                    false};
      if (under) {
        if (mlir::isa<mlir::func::CallIndirectOp, BoxCallOp, BoxDropOp>(op))
          return unknown;
        if (op->hasAttr("pia.spread"))
          return {"starts a spread, whose threads may wait for the lock", "",
                  at};
      }
      mlir::func::FuncOp f = calleeOf(op);
      if (!f)
        return nothing;
      under |= isGiven(f);
      if (std::optional<int64_t> level = levelOf(f)) {
        if (under ? *level > *held : *level >= *held)
          return nothing;
        return {
            cat("calls '", nameOf(f), "', which takes one of level ", *level),
            "", at, under, false};
      }
      if (under && f->hasAttr("pia.blocking"))
        return {cat("calls '", nameOf(f),
                    "', which is @blocking, so whoever wants the lock may "
                    "wait for long"),
                "", at, true, false};
      if (!seen[under].insert(f).second)
        return nothing;
      // What another module does with a function it is given is not seen.
      if (under && f->hasAttr(PiaDialect::getImportAttrName()) &&
          llvm::any_of(f.getArgumentTypes(),
                       [&](Type t) { return holdsCode(t); }))
        return unknown;
      auto it = sigs_.find(f.getSymName().str());
      bool own = it == sigs_.end() || !it->second.item ||
                 fromModule(*it->second.item).empty();
      Found found = nothing;
      f.walk([&](mlir::Operation *inner) {
        Found deeper = reach(inner, under);
        if (deeper.what.empty())
          return mlir::WalkResult::advance();
        found = std::move(deeper);
        if (own) {
          found.at = inner->getLoc();
          mlir::func::FuncOp next = calleeOf(inner);
          found.via = next && found.named && found.known ? nameOf(next) : "";
        }
        found.named = true;
        return mlir::WalkResult::interrupt();
      });
      return found;
    };
    fn.walk([&](mlir::Operation *op) {
      seen[0].clear();
      seen[1].clear();
      Found r = reach(op, false);
      if (r.what.empty())
        return;
      if (!r.under) {
        r.at = op->getLoc();
        mlir::func::FuncOp callee = calleeOf(op);
        r.via = levelOf(callee) ? "" : nameOf(callee);
      }
      std::string via = r.via.empty() ? "" : cat(", through '", r.via, "'");
      if (r.under)
        failAt(program, r.at,
               cat("this runs under the lock of level ", *held, " that '",
                   nameOf(fn), "' takes, and it ", r.what, via,
                   "; a function under a lock must end soon and take only "
                   "locks of higher levels, so that no two threads wait for "
                   "each other"));
      else
        failAt(program, r.at,
               cat("'", nameOf(fn), "' says '@acquires(", *held, ")', and it ",
                   r.what, via, "; write the lowest level it takes"));
    });
  }

  // The lowest level of the locks that a function may take. `main` need not
  // say one: nothing imports it, so nothing calls it under a lock.
  for (const auto &[symbol, entry] : entries_) {
    if (entry->text == "main" && !attributeOf(*entry->kids[1], "acquires"))
      continue;
    auto fn = module_.lookupSymbol<mlir::func::FuncOp>(symbol);
    if (!fn)
      continue;
    std::optional<int64_t> lowest;
    std::string by;
    llvm::DenseSet<mlir::Operation *> seen;
    std::function<void(mlir::func::FuncOp)> follow = [&](mlir::func::FuncOp f) {
      if (!seen.insert(f).second)
        return;
      if (std::optional<int64_t> level = levelOf(f)) {
        if (!lowest || *level < *lowest) {
          lowest = level;
          by = nameOf(f);
        }
        return;
      }
      f.walk([&](mlir::Operation *op) {
        if (mlir::func::FuncOp callee = calleeOf(op))
          follow(callee);
      });
    };
    follow(fn);
    const Node *said = attributeOf(*entry->kids[1], "acquires");
    std::optional<std::optional<unsigned>> promised;
    if (said && !(promised = acquiredLevel(*said)))
      continue;
    if (lowest && (!said || int64_t(**promised) > *lowest))
      diags_.error(
          entry->loc,
          cat("'", entry->text, "' may take a lock of level ", *lowest,
              by == entry->text ? "" : cat(", through '", by, "'"),
              said ? cat(", and its interface says '@acquires(", **promised,
                         ")'")
                   : ", which its interface must say",
              "; write '@acquires(", *lowest,
              ")' after its type, so that importers do not call it under a "
              "lock of that level or a higher one"));
  }
}

// Sets up the footprint checks of a function with `@owns` (ADR 0060):
// its owned buffers can only be indexed, measured, or passed to a call
// with a footprint of its own, and every access is a goal.
bool Gen::footprintScope(const Node &item) {
  SpreadScope sc;
  const Node *bNode = nullptr;
  for (const Node *a : owns_) {
    BindingPtr buf = lookup(a->kids[0]->text);
    BindingPtr owner = lookup(a->kids[1]->text);
    BindingPtr b = lookup(a->kids[2]->text);
    if (!buf || !buf->isParam || !elementType(buf->type)) {
      fail(*a->kids[0], "@owns names a buffer parameter first");
      return false;
    }
    if (!owner || !owner->isParam || !elementType(owner->type) ||
        !mlir::isa<IntType>(elementType(owner->type))) {
      fail(*a->kids[1], "@owns names an owner array parameter second");
      return false;
    }
    if (!b || !b->isParam || !mlir::isa<IntType>(b->type)) {
      fail(*a->kids[2], "@owns names an integer parameter third, the owner "
                        "of the cells it may touch");
      return false;
    }
    if (bNode && bNode->text != a->kids[2]->text) {
      fail(*a->kids[2], "every @owns of a function names the same owner");
      return false;
    }
    bNode = a->kids[2].get();
    sc.var = b->name;
    sc.iv = b->value;
    sc.written.insert(buf->name);
    sc.owners[buf->name] = owner;
    sc.outside.insert(buf.get());
  }
  const Node &body = *item.kids.back();
  if (const Node *bad = strayUse(body, nullptr, sc.written)) {
    fail(*bad,
         cat("'", bad->text,
             "' has a footprint (@owns), so it can only "
             "be indexed here, or passed to a function with a footprint"));
    return false;
  }
  sc.footprint = true;
  spread_ = std::move(sc);
  return true;
}

std::vector<Gen::Footprint> Gen::footprintsOf(const sema::FuncSig &sig) {
  std::vector<Footprint> out;
  if (!sig.item)
    return out;
  const Node &ret = *sig.item->kids[1];
  if (ret.kind != NodeKind::RetAnnot || ret.kids.size() < 2)
    return out;
  auto index = [&](const std::string &name) -> std::optional<size_t> {
    for (size_t i = 0; i < sig.params.size(); ++i)
      if (sig.params[i].name == name)
        return i;
    return std::nullopt;
  };
  for (const syntax::NodePtr &a : ret.kids[1]->kids) {
    if (a->text != "owns" || a->kids.size() != 3)
      continue;
    auto x = index(a->kids[0]->text), o = index(a->kids[1]->text),
         b = index(a->kids[2]->text);
    if (x && o && b)
      out.push_back({*x, *o, *b});
  }
  return out;
}

// A buffer that a spread writes, or that a function owns, passed to a
// call: the callee must own it by the same owner array, and the goal is
// that it touches the iteration's cells, `b = i` (ADR 0060).
// Whether a call reads a buffer parameter and never writes it.
bool Gen::readOnlyParam(const sema::Param &p) {
  return !sema::hasModifier(p.modifiers, "mutable") &&
         !sema::hasModifier(p.modifiers, "out") &&
         !sema::hasModifier(p.modifiers, "inout") &&
         !sema::hasModifier(p.modifiers, "moved");
}

bool Gen::checkFootprintCall(const Node &n, const sema::FuncSig &sig,
                             const std::vector<const Node *> &args) {
  // A collective's buffer arguments are published, not written: it takes
  // no out or inout parameter (ADR 0086).
  if (!spread_ || contract_ || ghost_ || &n == inCollective_)
    return true;
  std::vector<Footprint> fps = footprintsOf(sig);
  for (size_t i = 0; i < args.size(); ++i) {
    const Node &arg = *args[i];
    if (arg.kind != NodeKind::Name || !spread_->written.count(arg.text))
      continue;
    BindingPtr buf = lookup(arg.text);
    if (!buf || !spread_->outside.count(buf.get()))
      continue;
    if (spread_->halo.count(arg.text)) {
      // A published buffer may be read by every iteration, so it may be
      // passed where the callee only reads it (ADR 0086).
      if (i < sig.params.size() && readOnlyParam(sig.params[i]))
        continue;
      return fail(arg, cat("'", arg.text,
                           "' was published by a collective, so no "
                           "iteration may write it until the next "
                           "collective (ADR 0086)")),
             false;
    }
    auto fp =
        llvm::find_if(fps, [&](const Footprint &f) { return f.buf == i; });
    auto owner = spread_->owners.find(arg.text);
    if (fp == fps.end() && i < sig.params.size() &&
        readOnlyParam(sig.params[i]))
      return fail(arg, cat("'", arg.text, "' is written in this spread, so '",
                           sig.name,
                           "' could read a cell another iteration is "
                           "writing: pass it after a collective publishes "
                           "it (ADR 0086), or give '",
                           sig.name, "' a footprint, @owns (ADR 0060)")),
             false;
    if (fp == fps.end())
      return fail(arg, cat("'", arg.text, "' is passed to '", sig.name,
                           "', which has no footprint for it: give it "
                           "@owns(",
                           sig.params[i].name,
                           ", owner, b) "
                           "(ADR 0060)")),
             false;
    if (owner == spread_->owners.end())
      return fail(arg, cat("'", arg.text,
                           "' has no owner array here, so it "
                           "cannot be passed to a call with a footprint: "
                           "give the spread @owns(",
                           arg.text, ", owner) (ADR 0060)")),
             false;
    const Node &ownerArg = *args[fp->owner];
    if (ownerArg.kind != NodeKind::Name ||
        lookup(ownerArg.text) != owner->second)
      return fail(ownerArg,
                  cat("the footprint's owner must be '", owner->second->name,
                      "', the owner of '", arg.text, "' here")),
             false;
    R bv = genExpr(*args[fp->b], Type());
    if (!bv)
      return false;
    Location l = loc(*args[fp->b]);
    auto as = create<contract::AssertOp>(
        l, cmp(l, CmpPredicate::eq, bv->value, spread_->iv));
    as->setAttr("pia.claim", b_.getStringAttr(cat(
                                 "the call touches only the cells the "
                                 "iteration owns in '",
                                 arg.text, "' (its '", sig.params[fp->b].name,
                                 "' is '", spread_->var, "')")));
  }
  return true;
}

R Gen::genSpread(const Node &n) {
  Location l = loc(n);
  const Node &pattern = *n.kids[0];
  const Node &iterable = *n.kids[1];
  const Node &attrs = *n.kids[2];
  // What the program ensures, and what the compiler keeps for it.
  Node annots, keeps;
  for (const syntax::NodePtr &a : n.kids[3]->kids)
    (a->flags == sema::kSpreadKeeps ? keeps : annots).add(syntax::clone(*a));
  const Node &body = *n.kids[4];
  if (spread_)
    return fail(n, spread_->footprint
                       ? "a spread in a function with @owns is not "
                         "supported yet"
                       : "a spread inside a spread is not supported yet");
  if (pattern.kind != NodeKind::PVar)
    return fail(pattern, "a spread binds a single name for now");
  if (iterable.kind != NodeKind::Range)
    return fail(iterable,
                "a spread runs over a range 'lo..hi' for now (ADR 0060)");
  for (const syntax::NodePtr &a : annots.kids)
    if (a->kind != NodeKind::Ensures)
      return fail(*a, "a spread takes 'ensures', not a loop invariant or a "
                      "measure: its iterations are not in sequence");
  if (!costs_.empty())
    return fail(n, "a spread in a function with a cost clause is not "
                   "supported yet (ADR 0062)");
  std::vector<BindingPtr> vars = carried({&body});
  if (llvm::any_of(vars, [](const BindingPtr &v) {
        return v->name == irgen::kYieldedLength;
      }))
    return fail(n, kYieldInSpread);
  if (!vars.empty())
    return fail(n, cat("a spread body cannot assign '", vars[0]->name,
                       "', which is declared outside it: iterations run at "
                       "the same time (ADR 0060)"));
  SpreadScope sc;
  sc.var = pattern.text;
  sc.range = &iterable;
  collectWrittenBuffers(body, sc.written);
  for (const auto &scope : scopes_)
    for (const auto &[name, b] : scope)
      sc.outside.insert(b.get());
  if (const Node *bad = strayUse(body, nullptr, sc.written))
    return fail(*bad, cat("'", bad->text,
                          "' is written in this spread, so it "
                          "can only be indexed here: passing it on could reach "
                          "a cell another iteration writes (ADR 0060)"));
  // Every iteration must reach the same collectives in the same order
  // (ADR 0086, section 2).
  if (!checkProtocol(body, sc))
    return std::nullopt;
  bool onGpu = false;
  for (const syntax::NodePtr &a : attrs.kids) {
    if (a->text == "place") {
      if (a->kids.size() != 1 || a->kids[0]->kind != NodeKind::Name ||
          a->kids[0]->text != "gpu")
        return fail(*a, "@place takes one device, and only @place(gpu) is "
                        "supported yet; a spread runs on the CPU without it");
      onGpu = true;
      continue;
    }
    if (a->text != "owns")
      return fail(*a, cat("the attribute @", a->text,
                          " is not supported on a spread yet"));
    if (a->kids.size() != 2 || a->kids[0]->kind != NodeKind::Name ||
        a->kids[1]->kind != NodeKind::Name)
      return fail(*a, "@owns takes a buffer and an owner array: "
                      "@owns(buf, owner)");
    BindingPtr owner = lookup(a->kids[1]->text);
    if (!owner || !elementType(owner->type) ||
        !mlir::isa<IntType>(elementType(owner->type)))
      return fail(*a->kids[1], "an owner must be an array of integers");
    if (sc.written.count(owner->name))
      return fail(*a->kids[1], cat("the owner array '", owner->name,
                                   "' must not be written in the spread"));
    sc.owners[a->kids[0]->text] = owner;
  }
  // On the GPU an owner array is only a proof fact: the kernel writes
  // where the body says (ADR 0068, section 9).
  if (onGpu && sc.collectives)
    return fail(n, "a spread with collectives runs on the CPU only for "
                   "now (ADR 0086)");
  auto bounds = genRange(iterable);
  if (!bounds)
    return std::nullopt;
  Type t = bounds->first.type;
  sc.lo = bounds->first.value;
  sc.hi = bounds->second.value;
  Value lb = toIndex(l, bounds->first.value);
  Value ub = toIndex(l, bounds->second.value);
  Value step = create<mlir::arith::ConstantIndexOp>(l, 1);
  if (t == types_.usize())
    findTiles(l, body, sc);
  std::vector<mlir::Operation *> tileReads = sc.tileReads;
  auto forOp = create<mlir::scf::ForOp>(l, lb, ub, step, mlir::ValueRange{});
  forOp->setAttr("pia.spread", b_.getUnitAttr());
  // Codegen splits the body into phases at its collectives (ADR 0086,
  // section 4).
  if (sc.collectives)
    forOp->setAttr("pia.collectives", b_.getUnitAttr());
  if (onGpu)
    forOp->setAttr("pia.place", b_.getStringAttr("gpu"));
  Block *block = forOp.getBody();
  {
    OpBuilder::InsertionGuard guard(b_);
    if (!block->empty() &&
        block->back().hasTrait<mlir::OpTrait::IsTerminator>())
      block->back().erase();
    b_.setInsertionPointToEnd(block);
    pushScope();
    Value i = create<FromIndexOp>(loc(pattern), t, forOp.getInductionVar());
    if (!checkFresh(pattern.text, pattern.loc)) {
      popScope();
      return std::nullopt;
    }
    bind(pattern.text, i, t, false);
    debugName(i, pattern.text, t);
    debugIndex(mlir::cast<mlir::BlockArgument>(forOp.getInductionVar()), i);
    sc.iv = i;
    keepSides();
    if (!genLoopAnnots(keeps)) {
      popScope();
      return std::nullopt;
    }
    // The iteration starts with its own cells as they were before the
    // loop: no other iteration writes them (ADR 0060).
    for (const std::string &name : sc.written) {
      BindingPtr wb = lookup(name);
      if (!wb || !sc.outside.count(wb.get()))
        continue;
      auto owner = sc.owners.find(name);
      auto h = forgetOthers(l, wb->value, i,
                            owner != sc.owners.end() ? owner->second : nullptr,
                            tileOfView(sc, wb->value));
      h->setAttr("pia.from_start", b_.getUnitAttr());
    }
    enterLoop(l, body);
    spread_ = std::move(sc);
    LoopScope inLoop(frames_);
    Deeper deeper(loopDepth_);
    Addresses here(addresses_, addresses_);
    R r = genExpr(body, Type());
    if (r && !checkLoopMoves())
      r = std::nullopt;
    if (r && !mustUse(*r, body))
      r = std::nullopt;
    // The buffers written in other ways than by name: like the named
    // ones, each starts with the iteration's own cells as they were.
    std::vector<std::pair<Value, BindingPtr>> found;
    if (r && !checkSpreadAccesses(n, forOp.getRegion(), forOp, &found))
      r = std::nullopt;
    if (r)
      for (auto &[view, owner] : found) {
        OpBuilder::InsertionGuard atStart(b_);
        b_.setInsertionPointAfter(i.getDefiningOp());
        auto h = forgetOthers(l, view, i, owner, tileOfView(view));
        h->setAttr("pia.from_start", b_.getUnitAttr());
      }
    // Each `ensures` is proved at the end of one iteration, with every
    // cell of a written buffer that another iteration owns forgotten,
    // so it holds whatever the others write (ADR 0060). A buffer the
    // last collective published is written by no iteration after it.
    if (r && !annots.kids.empty()) {
      for (const std::string &name : spread_->written) {
        if (spread_->halo.count(name))
          continue;
        BindingPtr wb = lookup(name);
        if (!wb || !spread_->outside.count(wb.get()))
          continue;
        forgetOthers(l, wb->value, spread_->iv, ownerOfView(wb->value),
                     tileOfView(wb->value));
      }
      for (auto &[view, owner] : found)
        forgetOthers(l, view, spread_->iv, owner, tileOfView(view));
      for (const syntax::NodePtr &a : annots.kids) {
        SpreadScope saved = *spread_;
        spread_.reset();
        R p = genPredicate(*a->kids[0]);
        spread_ = std::move(saved);
        if (!p) {
          r = std::nullopt;
          break;
        }
        auto as = create<contract::AssertOp>(loc(*a), p->value);
        as->setAttr("pia.claim",
                    b_.getStringAttr("the spread's postcondition holds for "
                                     "an iteration, whatever the others "
                                     "write"));
      }
    }
    spread_.reset();
    if (r)
      create<mlir::scf::YieldOp>(l);
    popScope();
    // A field that nothing asked after is not code.
    for (mlir::Operation *f : llvm::reverse(tileReads))
      if (f->use_empty())
        f->erase();
    if (!r)
      return r;
  }
  // After the loop, every iteration's `ensures` holds:
  // `forall (i in lo .. hi). p`. On the GPU, only if the run succeeded:
  // a failed run may leave the buffers part written (ADR 0068, section 5).
  Value gpuOk;
  if (onGpu) {
    pushScope();
    gpuOk = gpuStatus(n);
    if (!gpuOk) {
      popScope();
      return std::nullopt;
    }
  }
  for (const syntax::NodePtr &a : annots.kids) {
    auto q = std::make_unique<Node>();
    q->kind = NodeKind::Quantifier;
    q->text = "forall";
    q->loc = a->loc;
    auto binder = std::make_unique<Node>();
    binder->kind = NodeKind::RangeBinder;
    binder->text = pattern.text;
    binder->loc = pattern.loc;
    binder->kids.push_back(syntax::clone(iterable));
    q->kids.push_back(std::move(binder));
    q->kids.push_back(syntax::clone(*a->kids[0]));
    R all = genPredicate(*q);
    if (!all) {
      if (onGpu)
        popScope();
      return all;
    }
    derivedAssume(loc(*a),
                  gpuOk ? implies(loc(*a), gpuOk, all->value) : all->value);
  }
  if (onGpu) {
    R r = gpuItem(n, "__pia_gpu_result", true);
    popScope();
    return r;
  }
  return unit();
}

// `@collective` or `@collective(xs, ...)` after a function's return type
// (ADR 0086, section 1), or null.
const Node *Gen::collectiveAttrOf(const Node *item) {
  if (!item || item->kids.size() < 2)
    return nullptr;
  const Node &ret = *item->kids[1];
  if (ret.kind != NodeKind::RetAnnot || ret.kids.size() < 2 || !ret.kids[1])
    return nullptr;
  for (const syntax::NodePtr &a : ret.kids[1]->kids)
    if (a && a->text == "collective")
      return a.get();
  return nullptr;
}

// The positions, among its value parameters, of the parameters a
// collective gathers.
std::vector<size_t> Gen::gatheredOf(const sema::FuncSig &sig) {
  std::vector<size_t> out;
  const Node *a = collectiveAttrOf(sig.item);
  if (!a)
    return out;
  std::vector<std::string> names;
  if (sig.isGeneric())
    for (const Node *p : valueParamsOf(sig))
      names.push_back(p->text);
  else
    for (const sema::Param &p : sig.params)
      names.push_back(p.name);
  for (const syntax::NodePtr &k : a->kids)
    for (size_t i = 0; i < names.size(); ++i)
      if (k->kind == NodeKind::Name && names[i] == k->text)
        out.push_back(i);
  return out;
}

// Which of a collective's value parameters are ranges, which its call
// does not pass: the call gets the spread's range there (ADR 0086).
std::vector<bool> Gen::rangeParamsOf(const sema::FuncSig &sig) {
  std::vector<bool> out;
  if (sig.isGeneric()) {
    for (const Node *p : valueParamsOf(sig))
      out.push_back(!p->kids.empty() && p->kids[0]->kind == NodeKind::Annot &&
                    p->kids[0]->kids[1]->kind == NodeKind::TypeName &&
                    p->kids[0]->kids[1]->text == "range");
    return out;
  }
  for (const sema::Param &p : sig.params)
    out.push_back(p.type == types_.rangeType());
  return out;
}

// The positions, among a call's written arguments, of those a
// collective gathers.
std::vector<size_t> Gen::gatheredArgsOf(const sema::FuncSig &sig) {
  std::vector<bool> range = rangeParamsOf(sig);
  std::vector<size_t> gathered = gatheredOf(sig), out;
  size_t arg = 0;
  for (size_t i = 0; i < range.size(); ++i) {
    if (range[i])
      continue;
    if (llvm::is_contained(gathered, i))
      out.push_back(arg);
    ++arg;
  }
  return out;
}

// A function that `name` may call and that is a collective, or null.
const sema::FuncSig *Gen::collectiveSig(const std::string &name) {
  if (lookup(name))
    return nullptr;
  for (const sema::FuncSig *s : overloadSet(name))
    if (collectiveAttrOf(s->item))
      return s;
  return nullptr;
}

// Whether `n` calls a collective. The compiler knows none by name: a
// collective is any function marked `@collective` (ADR 0086).
bool Gen::isCollective(const Node &n) {
  if (n.kind != NodeKind::Apply || n.kids.empty())
    return false;
  const Node *f = n.kids[0].get();
  if (f->kind == NodeKind::Instantiate && !f->kids.empty())
    f = f->kids[0].get();
  return f->kind == NodeKind::Name && f->flags != "prelude" &&
         collectiveSig(f->text);
}

// Checks `@collective` on the function being generated and marks it, so
// codegen calls it once for the whole spread (ADR 0086, section 1).
bool Gen::markCollective(const Node &attr, const sema::FuncSig &sig,
                         mlir::func::FuncOp fn, bool isExtern) {
  if (isExtern || hasFlag(*sig.item, "spec") || hasFlag(*sig.item, "lemma"))
    return fail(attr, "@collective is for a function with a Pia body, "
                      "which codegen runs once for the whole spread: "
                      "not an extern, a spec function or a lemma"),
           false;
  for (const sema::Param &p : sig.params)
    if (writes(p) || sema::hasModifier(p.modifiers, "mutable"))
      return fail(attr, cat("a collective takes no out, inout or mutable "
                            "parameter: it runs once for every iteration, so "
                            "what it writes would be no iteration's (ADR "
                            "0086); '",
                            p.name, "' is one")),
             false;
  std::set<std::string> seen;
  for (const syntax::NodePtr &k : attr.kids) {
    auto p = llvm::find_if(sig.params, [&](const sema::Param &q) {
      return k->kind == NodeKind::Name && q.name == k->text;
    });
    if (p == sig.params.end())
      return fail(*k, "@collective names the parameters it gathers, as "
                      "in @collective(xs)"),
             false;
    BindingPtr pb = lookup(p->name);
    if (!mlir::isa<SliceType>(p->type) || !pb || !pb->over)
      return fail(*k, cat("a gathered parameter is an array over a range "
                          "parameter, '(r : range) (",
                          p->name,
                          " : [t; r])', which holds every iteration's "
                          "argument at its position (ADR 0086)")),
             false;
    if (!seen.insert(p->name).second)
      return fail(*k, cat("'", p->name, "' is gathered twice")), false;
  }
  fn->setAttr("pia.collective", b_.getUnitAttr());
  return true;
}

// At a collective, and around an if, for or while that holds one, the
// other iterations may have written their cells: forget them, and close
// the halo window (ADR 0086, section 3). A buffer the last collective
// published was written by no iteration since, so it keeps its cells.
bool Gen::spreadBarrier(Location l) {
  std::set<std::string> published = std::move(spread_->halo);
  spread_->halo.clear();
  for (const std::string &name : spread_->written) {
    if (published.count(name))
      continue;
    BindingPtr wb = lookup(name);
    if (!wb || !spread_->outside.count(wb.get()))
      continue;
    forgetOthers(l, wb->value, spread_->iv, ownerOfView(wb->value),
                 tileOfView(wb->value));
  }
  for (const Node *inv : std::vector<const Node *>(spread_->shared))
    if (!shareInvariant(l, *inv))
      return false;
  return true;
}

// Whether a gathered argument is the same function of the iteration in
// every iteration (ADR 0086, amended): it names only what an invariant shared
// at a collective may (ownValueIn), reads only buffers the spread does not
// write or that a collective published, and is made of reads,
// comparisons, `&&`, `||` and `if`, with no other call and no arithmetic, so
// the spec reading of it is the value the code computes.
bool Gen::sharedArgument(const Node &arg) {
  if (ownValueIn(arg, {}))
    return false;
  std::function<bool(const Node &)> ok = [&](const Node &n) -> bool {
    switch (n.kind) {
    case NodeKind::Name:
    case NodeKind::IntLit:
    case NodeKind::BoolLit:
      return true;
    case NodeKind::Index: {
      const Node &base = *n.kids[0];
      if (base.kind != NodeKind::Name)
        return false;
      if (spread_->written.count(base.text) && !spread_->halo.count(base.text))
        return false;
      return ok(*n.kids[1]);
    }
    case NodeKind::Binary: {
      static const std::set<std::string> ops = {"&&", "||"};
      return ops.count(n.text) && ok(*n.kids[0]) && ok(*n.kids[1]);
    }
    // A comparison, which expansion makes a call of the prelude's.
    case NodeKind::Apply: {
      static const std::set<std::string> ops = {"eq", "ne", "lt",  "gt",
                                                "le", "ge", "and", "or"};
      const Node &head = *n.kids[0];
      if (head.kind != NodeKind::Name || head.flags != "prelude" ||
          !ops.count(head.text))
        return false;
      for (size_t k = 1; k < n.kids.size(); ++k)
        if (!ok(*n.kids[k]))
          return false;
      return true;
    }
    case NodeKind::If:
      for (const syntax::NodePtr &k : n.kids)
        if (!k || !ok(*k))
          return false;
      return true;
    default:
      return false;
    }
  };
  return ok(arg);
}

// Every cell of the gathered array `tmp` is that argument as the
// iteration at its position computes it: `forall (i' in lo .. hi).
// tmp.[i' - lo] = arg[i := i']`. Every iteration evaluates it in the
// same phase, over buffers no iteration writes in it, so this holds
// with the other iterations' cells forgotten (ADR 0086, amended).
bool Gen::shareGathered(Location l, const Node &arg, const std::string &tmp) {
  std::string var = spread_->var;
  std::string all = cat("$every_", var);
  std::function<void(Node &)> rename = [&](Node &k) {
    if (k.kind == NodeKind::Name && k.text == var)
      k.text = all;
    for (syntax::NodePtr &c : k.kids)
      if (c)
        rename(*c);
  };
  const Node &range = *spread_->range;
  auto at = syntax::makeNode(NodeKind::Binary, arg.loc, "-");
  at->add(syntax::makeNode(NodeKind::Name, arg.loc, all));
  at->add(syntax::clone(*range.kids[0]));
  auto cell = syntax::makeNode(NodeKind::Index, arg.loc, "");
  cell->add(syntax::makeNode(NodeKind::Name, arg.loc, tmp));
  cell->add(std::move(at));
  syntax::NodePtr value = syntax::clone(arg);
  rename(*value);
  auto eq = syntax::makeNode(NodeKind::Binary, arg.loc, "=");
  eq->add(std::move(cell));
  eq->add(std::move(value));
  auto q = std::make_unique<Node>();
  q->kind = NodeKind::Quantifier;
  q->text = "forall";
  q->loc = arg.loc;
  auto binder = std::make_unique<Node>();
  binder->kind = NodeKind::RangeBinder;
  binder->text = all;
  binder->loc = arg.loc;
  binder->kids.push_back(syntax::clone(range));
  q->kids.push_back(std::move(binder));
  q->kids.push_back(std::move(eq));
  SpreadScope saved = *spread_;
  spread_.reset();
  struct Restore {
    std::optional<SpreadScope> &to;
    SpreadScope &from;
    ~Restore() { to = from; }
  } restore{spread_, saved};
  R every = genPredicate(*keep(std::move(q)));
  if (!every)
    return false;
  derivedAssume(l, every->value);
  return true;
}

// An invariant of a loop that holds a collective, at one of its
// collectives (ADR 0089): with the other iterations' cells forgotten,
// this iteration proves its own instance, which so holds whatever they
// wrote, and then learns every iteration's, `forall (i in lo .. hi). p`.
bool Gen::shareInvariant(Location l, const Node &inv) {
  SpreadScope saved = *spread_;
  std::string var = saved.var;
  spread_.reset();
  struct Restore {
    std::optional<SpreadScope> &to;
    SpreadScope &from;
    ~Restore() { to = from; }
  } restore{spread_, saved};
  R own = genPredicate(inv);
  if (!own)
    return false;
  auto as = create<contract::AssertOp>(loc(inv), own->value);
  as->setAttr("pia.claim",
              b_.getStringAttr("the loop invariant holds for this "
                               "iteration at the collective, whatever the "
                               "others write"));
  std::string all = cat("$every_", var);
  std::function<void(Node &)> rename = [&](Node &k) {
    if (k.kind == NodeKind::Name && k.text == var)
      k.text = all;
    for (syntax::NodePtr &c : k.kids)
      if (c)
        rename(*c);
  };
  auto q = std::make_unique<Node>();
  q->kind = NodeKind::Quantifier;
  q->text = "forall";
  q->loc = inv.loc;
  auto binder = std::make_unique<Node>();
  binder->kind = NodeKind::RangeBinder;
  binder->text = all;
  binder->loc = inv.loc;
  binder->kids.push_back(syntax::clone(*saved.range));
  q->kids.push_back(std::move(binder));
  syntax::NodePtr body = syntax::clone(inv);
  rename(*body);
  q->kids.push_back(std::move(body));
  R every = genPredicate(*keep(std::move(q)));
  if (!every)
    return false;
  derivedAssume(l, every->value);
  return true;
}

// What an invariant shared at a collective may name: the spread's
// variable, the variables of the loops around it and names bound
// before the spread, but no value of this iteration's own, which would
// mean something else in another iteration (ADR 0089).
const Node *Gen::ownValueIn(const Node &n, const std::set<std::string> &bound) {
  if (n.kind == NodeKind::Name && n.text != spread_->var &&
      !spread_->loopVars.count(n.text) && !bound.count(n.text))
    if (BindingPtr b = lookup(n.text); b && !spread_->outside.count(b.get()))
      return &n;
  std::set<std::string> inner = bound;
  for (const syntax::NodePtr &k : n.kids)
    if (k && (k->kind == NodeKind::RangeBinder || k->kind == NodeKind::PVar))
      inner.insert(k->text);
  for (const syntax::NodePtr &k : n.kids)
    if (k)
      if (const Node *bad = ownValueIn(*k, inner))
        return bad;
  return nullptr;
}

R Gen::genCollectiveCompound(const Node &n, Type expected) {
  Location l = loc(n);
  if (!spreadBarrier(l))
    return std::nullopt;
  // A loop's invariants are shared at the collectives in its body.
  size_t mark = spread_->shared.size();
  std::set<std::string> vars = spread_->loopVars;
  if (n.kind == NodeKind::For) {
    spread_->loopVars.insert(n.kids[0]->text);
    for (const syntax::NodePtr &a : n.kids[3]->kids) {
      if (a->kind != NodeKind::Invariant)
        continue;
      if (const Node *bad = ownValueIn(*a->kids[0], {}))
        return fail(*bad, cat("'", bad->text,
                              "' is this iteration's own value, but every "
                              "iteration learns this invariant at the "
                              "collectives in the loop: name only cells, "
                              "the loop's variables and names bound before "
                              "the spread (ADR 0089)"));
      spread_->shared.push_back(a->kids[0].get());
    }
  }
  const Node *saved = inCompound_;
  inCompound_ = &n;
  R r = genExprOf(n, expected);
  inCompound_ = saved;
  if (spread_) {
    spread_->shared.resize(mark);
    spread_->loopVars = vars;
  }
  if (r && spread_ && !spreadBarrier(l))
    return std::nullopt;
  return r;
}

// A call of a collective in a spread body (ADR 0086, sections 1 and 4).
// Each gathered argument becomes the slice of every iteration's
// argument, a fresh buffer of which the iteration knows its length and
// its own cell, and the call is generated as any other, after a barrier.
// Codegen gathers the buffer and runs the call once.
R Gen::genCollectiveApply(const Node &n, const std::string &name,
                          Type expected) {
  Location l = loc(n);
  if (!spread_ || spread_->footprint || contract_ || ghost_)
    return fail(n, cat("'", name,
                       "' is a collective (@collective), which every "
                       "iteration of a spread joins: it can only be "
                       "called in a spread's body (ADR 0086)"));
  const sema::FuncSig *first = collectiveSig(name);
  std::vector<size_t> gathered = gatheredOf(*first);
  std::vector<bool> ranges = rangeParamsOf(*first);
  for (const sema::FuncSig *s : overloadSet(name))
    if (!collectiveAttrOf(s->item) || gatheredOf(*s) != gathered ||
        rangeParamsOf(*s) != ranges)
      return fail(n, cat("every overload of the collective '", name,
                         "' must be a collective with the same range and "
                         "gathered parameters (ADR 0086)"));
  size_t written = llvm::count(ranges, false);
  // `barrier ()`: a collective with no parameters, called with unit.
  bool unitCall =
      written == 0 && n.kids.size() == 2 && n.kids[1]->kind == NodeKind::Unit;
  if (n.kids.size() - 1 != written && !unitCall)
    return fail(n, cat("'", name, "' takes ", plural(written, "argument"),
                       ", given ", n.kids.size() - 1,
                       "; its range is the spread's, which the call "
                       "passes itself (ADR 0086)"));
  auto call = syntax::makeNode(NodeKind::Apply, n.loc);
  call->flags = n.flags;
  call->add(syntax::clone(*n.kids[0]));
  pushScope();
  std::vector<std::string> published;
  Type usize = types_.usize();
  Type intT = UnboundedIntType::get(&ctx_);
  auto set = overloadSet(name);
  const sema::FuncSig *lone =
      set.size() == 1 && !set[0]->isGeneric() ? set[0] : nullptr;
  size_t k = 1;
  for (size_t p = 0; p < ranges.size(); ++p) {
    // The spread's range, `lo .. hi`, where the collective takes one.
    if (ranges[p]) {
      Type bt = spread_->lo.getType();
      R lo = coerce(TV{spread_->lo, bt}, usize, n);
      R hi = lo ? coerce(TV{spread_->hi, bt}, usize, n) : R();
      if (!hi) {
        popScope();
        return fail(n, "a collective with a range runs in a spread over "
                       "usize positions, as in 'spread i in 0 .. len xs' "
                       "(ADR 0086)");
      }
      Type rt = types_.rangeType();
      Value rv =
          create<RecordOp>(l, rt, mlir::ValueRange{lo->value, hi->value});
      std::string tmp = cat("$range", p);
      bind(tmp, rv, rt, false);
      call->add(syntax::makeNode(NodeKind::Name, n.loc, tmp));
      continue;
    }
    const Node &arg = *n.kids[k++];
    if (!llvm::is_contained(gathered, p)) {
      if (arg.kind == NodeKind::Name && spread_->written.count(arg.text))
        if (BindingPtr b = lookup(arg.text);
            b && spread_->outside.count(b.get()))
          published.push_back(arg.text);
      call->add(syntax::clone(arg));
      continue;
    }
    // The overloads' element types say what the argument is gathered
    // as: a lone one's, so that a u8 is gathered into its [u32; r], or
    // among several, the narrowest that holds the argument's type, of
    // its signedness first, as `sum` has a u32 and an i32 overload.
    Type elem;
    if (lone && p < lone->params.size())
      if (auto sl = mlir::dyn_cast<SliceType>(lone->params[p].type))
        elem = sl.getElementType();
    R x = genExpr(arg, elem);
    Type argType = x ? x->type : Type();
    if (x && !elem)
      if (auto xt = mlir::dyn_cast<IntType>(x->type)) {
        IntType best;
        auto lo = [](IntType t) { return t.getLo().sextOrTrunc(kWidth); };
        auto hi = [](IntType t) { return t.getHi().sextOrTrunc(kWidth); };
        auto width = [&](IntType t) { return (hi(t) - lo(t)).getActiveBits(); };
        for (const sema::FuncSig *s : set) {
          if (s->isGeneric() || p >= s->params.size())
            continue;
          auto sl = mlir::dyn_cast<SliceType>(s->params[p].type);
          auto et =
              sl ? mlir::dyn_cast<IntType>(sl.getElementType()) : IntType();
          if (!et || lo(et).sgt(lo(xt)) || hi(et).slt(hi(xt)))
            continue;
          bool same = et.isSigned() == xt.isSigned();
          bool bestSame = best && best.isSigned() == xt.isSigned();
          if (!best || (same && !bestSame) ||
              (same == bestSame && width(et) < width(best)))
            best = et;
        }
        if (best)
          elem = best;
      }
    if (x && elem)
      x = coerce(*x, elem, arg);
    if (!x) {
      popScope();
      return x;
    }
    if (!mlir::isa<IntType>(x->type) && !isBool(x->type)) {
      popScope();
      return fail(arg, cat("a gathered argument is an integer or a bool for "
                           "now, found ",
                           typeName(x->type), " (ADR 0086)"));
    }
    Type st = SliceType::get(&ctx_, x->type);
    auto g = create<ForeignOp>(l, mlir::TypeRange{st},
                               b_.getStringAttr("pia$par$gather"),
                               mlir::ValueRange{x->value});
    g->setAttr("pia.gather", b_.getUnitAttr());
    Value xs = g.getResult(0);
    // How the argument binds: the array holds a cell per position of
    // the spread's range, and the iteration's own argument is at its
    // position, cell `i - lo`.
    Value len =
        create<FromIndexOp>(l, usize, create<LenOp>(l, b_.getIndexType(), xs));
    Value count = create<ExactSubOp>(
        l, intT, create<ExactConvertOp>(l, intT, spread_->hi),
        create<ExactConvertOp>(l, intT, spread_->lo));
    derivedAssume(
        l, create<ExactCmpOp>(l, b_.getI1Type(),
                              CmpPredicateAttr::get(&ctx_, CmpPredicate::eq),
                              create<ExactConvertOp>(l, intT, len), count));
    Value at =
        create<SubOp>(l, spread_->iv.getType(), spread_->iv, spread_->lo);
    Value own = create<LoadOp>(l, x->type, xs, toIndex(l, at));
    Value same = isBool(x->type)
                     ? create<mlir::arith::XOrIOp>(
                           l, create<mlir::arith::XOrIOp>(l, own, x->value),
                           boolConst(l, true))
                           .getResult()
                     : cmp(l, CmpPredicate::eq, own, x->value);
    derivedAssume(l, same);
    std::string tmp = cat("$gathered", p);
    bind(tmp, xs, st, false);
    if (argType == x->type && sharedArgument(arg) &&
        !shareGathered(l, arg, tmp)) {
      popScope();
      return std::nullopt;
    }
    call->add(syntax::makeNode(NodeKind::Name, arg.loc, tmp));
  }
  if (unitCall)
    call->add(syntax::clone(*n.kids[1]));
  if (!spreadBarrier(l)) {
    popScope();
    return std::nullopt;
  }
  const Node &c = *keep(std::move(call));
  const Node *saved = inCollective_;
  inCollective_ = &c;
  R r = genApply(c, expected);
  inCollective_ = saved;
  popScope();
  if (r)
    spread_->halo.insert(published.begin(), published.end());
  return r;
}

bool Gen::holdsCollective(const Node &n, Protocol &p) {
  if (auto it = p.holds.find(&n); it != p.holds.end())
    return it->second;
  bool h = isCollective(n);
  for (const syntax::NodePtr &k : n.kids)
    if (k && holdsCollective(*k, p))
      h = true;
  p.holds[&n] = h;
  return h;
}

// Whether `n` is the same in every iteration: it reads only names bound
// before the spread, uniform locals and collectives' results, and no
// buffer the spread writes.
bool Gen::uniformExpr(const Node &n, const SpreadScope &sc, const Protocol &p) {
  if (isCollective(n))
    return true;
  if (n.kind == NodeKind::Name) {
    if (n.text == sc.var)
      return false;
    if (auto it = p.locals.find(n.text); it != p.locals.end())
      return it->second.uniform;
    return !sc.written.count(n.text);
  }
  for (const syntax::NodePtr &k : n.kids)
    if (k && !uniformExpr(*k, sc, p))
      return false;
  return true;
}

bool Gen::checkProtocol(const Node &body, SpreadScope &sc) {
  Protocol p;
  if (!holdsCollective(body, p))
    return true;
  sc.collectives = true;
  if (const Node *t = findKind(body, NodeKind::Try))
    return fail(*t, "'?' could leave the spread in one iteration while "
                    "the others wait at a collective: handle the error "
                    "inside the iteration (ADR 0086)"),
           false;
  collectAssigned(body, p.assigned);
  return walkProtocol(body, sc, p, "");
}

// `why` is empty under uniform control flow, and otherwise names the
// condition that is not.
bool Gen::walkProtocol(const Node &n, SpreadScope &sc, Protocol &p,
                       const std::string &why) {
  auto all = [&](size_t from, const std::string &w) {
    for (size_t k = from; k < n.kids.size(); ++k)
      if (n.kids[k] && !walkProtocol(*n.kids[k], sc, p, w))
        return false;
    return true;
  };
  if (isCollective(n)) {
    const Node *f = n.kids[0].get();
    if (f->kind == NodeKind::Instantiate)
      f = f->kids[0].get();
    const std::string &name = f->text;
    if (!why.empty())
      return fail(n, cat("every iteration must reach this call of the "
                         "collective '",
                         name,
                         "' in the same order, but it is reached "
                         "only when ",
                         why,
                         " holds, and that depends on the iteration "
                         "(ADR 0086)")),
             false;
    // The call runs once for every iteration, so what it does not
    // gather must be the same in each. A buffer outside the spread is
    // the same buffer, whatever its cells hold.
    std::vector<size_t> gathered = gatheredArgsOf(*collectiveSig(name));
    for (size_t k = 1; k < n.kids.size(); ++k) {
      const Node &arg = *n.kids[k];
      if (llvm::is_contained(gathered, k - 1))
        continue;
      bool buffer = arg.kind == NodeKind::Name && arg.text != sc.var &&
                    !p.locals.count(arg.text);
      if (!buffer && !uniformExpr(arg, sc, p))
        return fail(arg, cat("'", name,
                             "' runs once for every iteration, so this "
                             "argument must be the same in each, and it "
                             "depends on the iteration; gather it with "
                             "@collective(...) to pass one per iteration "
                             "(ADR 0086)")),
               false;
    }
    if (!all(1, why))
      return false;
    ++p.phase;
    return true;
  }
  switch (n.kind) {
  case NodeKind::Name: {
    auto it = p.locals.find(n.text);
    if (it != p.locals.end() && !it->second.uniform &&
        it->second.phase != p.phase)
      return fail(n, cat("'", n.text,
                         "' is computed by each iteration on one side of "
                         "a collective and used on the other: the code "
                         "between collectives runs as its own parallel "
                         "loop, so keep the value in a cell the iteration "
                         "owns, or compute it again (ADR 0086)")),
             false;
    return true;
  }
  case NodeKind::Assert:
  case NodeKind::Assume:
  case NodeKind::Quantifier:
    return true; // spec only: erased before the body is split
  case NodeKind::Lambda:
  case NodeKind::Match:
  case NodeKind::Handle:
    if (holdsCollective(n, p))
      return fail(n, cat("a collective inside a ",
                         std::string(n.kind == NodeKind::Lambda  ? "lambda"
                                     : n.kind == NodeKind::Match ? "match"
                                                                 : "handler"),
                         " is not supported yet: put it in the spread "
                         "body under if, for or while (ADR 0086)")),
             false;
    return all(0, why);
  case NodeKind::If: {
    const Node &c = *n.kids[0];
    if (!walkProtocol(c, sc, p, why))
      return false;
    bool has = holdsCollective(n, p);
    if (has && holdsCollective(c, p))
      return fail(c, "an if condition cannot hold a collective yet: bind "
                     "its result first (ADR 0086)"),
             false;
    std::string inner = why;
    if (has && inner.empty() && !uniformExpr(c, sc, p))
      inner = cat("the condition at ", where(c));
    if (has) {
      sc.compounds.insert(&n);
      ++p.phase;
    }
    if (!all(1, inner))
      return false;
    if (has)
      ++p.phase;
    return true;
  }
  case NodeKind::For: {
    const Node &pattern = *n.kids[0];
    const Node &range = *n.kids[1];
    const Node &stepNode = *n.kids[2];
    const Node &body = *n.kids[4];
    if (!walkProtocol(range, sc, p, why) || !walkProtocol(stepNode, sc, p, why))
      return false;
    bool has = holdsCollective(body, p);
    if (has && (holdsCollective(range, p) || holdsCollective(stepNode, p)))
      return fail(range, "a for range cannot hold a collective yet: bind "
                         "its result first (ADR 0086)"),
             false;
    bool uni = uniformExpr(range, sc, p) && uniformExpr(stepNode, sc, p);
    std::string inner = why;
    if (has && inner.empty() && !uni)
      inner = cat("the range at ", where(range));
    if (has) {
      sc.compounds.insert(&n);
      ++p.phase;
    }
    if (pattern.kind == NodeKind::PVar)
      p.locals[pattern.text] = {uni, p.phase};
    if (!walkProtocol(body, sc, p, inner))
      return false;
    if (has)
      ++p.phase;
    return true;
  }
  case NodeKind::While:
    // Its condition would have to be uniform and change, and in v0 only
    // a collective's result is uniform and nothing can assign one.
    if (holdsCollective(n, p))
      return fail(n, "a while loop cannot hold a collective yet: use a "
                     "for loop over a uniform range (ADR 0086)"),
             false;
    return all(0, why);
  case NodeKind::LetIn: {
    const Node &value = *n.kids[3];
    if (holdsCollective(value, p) && !isCollective(value))
      return fail(value, "only a collective's call itself can be bound "
                         "here: code that holds a collective cannot "
                         "compute a value yet (ADR 0086)"),
             false;
    if (!walkProtocol(value, sc, p, why))
      return false;
    bool uni = uniformExpr(value, sc, p) && !p.assigned.count(n.text);
    p.locals[n.text] = {uni, p.phase};
    return walkProtocol(*n.kids[4], sc, p, why);
  }
  default:
    return all(0, why);
  }
}

// The function `name` of gpuPrelude_: its LetItem.
const Node *Gen::gpuFunction(const std::string &name) {
  if (!gpuPrelude_)
    return nullptr;
  for (const syntax::NodePtr &k : gpuPrelude_->kids)
    if (k && k->kind == NodeKind::LetItem && k->text == name)
      return k.get();
  return nullptr;
}

// After a spread placed on the GPU: its run's status, which codegen
// supplies (ADR 0068, step 3), bound to `__pia_gpu_s` in the current
// scope. To the verifier the status is any i32, so either result may
// come back. Returns whether it is 0, the run succeeded.
Value Gen::gpuStatus(const Node &n) {
  const Node *ok = gpuFunction("__pia_gpu_ok");
  const Node *param = ok ? findKind(*ok, NodeKind::Annot) : nullptr;
  Type i32 = param ? types_.resolveAnnot(*param) : Type();
  if (!i32) {
    fail(n, "internal error: no gpu_error prelude");
    return Value();
  }
  auto status =
      create<ForeignOp>(loc(n), mlir::TypeRange{i32},
                        b_.getStringAttr("pia$gpu$status"), mlir::ValueRange{});
  status->setAttr("pia.gpu_status", b_.getUnitAttr());
  bind("__pia_gpu_s", status.getResult(0), i32, false);
  R r = gpuItem(n, "__pia_gpu_ok", false);
  return r ? r->value : Value();
}

// The body of gpuPrelude_'s function `name`, over `__pia_gpu_s`: the
// spread's value (`result unit gpu_error`) or whether it succeeded.
R Gen::gpuItem(const Node &n, const std::string &name, bool isResult) {
  const Node *item = gpuFunction(name);
  const Node *ret = item ? findKind(*item, NodeKind::RetAnnot) : nullptr;
  if (!item || !ret || ret->kids.empty())
    return fail(n, "internal error: no gpu_error prelude");
  Type t = types_.resolveAnnot(*ret->kids[0]);
  if (!t)
    return fail(n, isResult ? "a spread on the GPU needs the type "
                              "gpu_error, which this program defines "
                              "differently"
                            : "internal error: no bool");
  return genExpr(*item->kids.back(), t);
}

} // namespace pia::irgen
