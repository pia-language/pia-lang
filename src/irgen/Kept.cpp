// Gen's methods for memory a module state may keep (#2085), and what outlives
// the call beside it (#2074). A parameter that borrows from `program` may be
// kept in a state for good, and any later call may lend it again: so what a
// call was lent to write is not used after it, and what it was lent to read is
// not written.
#include "irgen/Gen.h"

namespace pia::irgen {

// Whether what `v` holds, given to `param`, is kept: checked against the uses
// after the call once the function is generated (checkMemory).
void Gen::noteKept(const Node &a, Value v, llvm::StringRef param, bool lent,
                   bool toWrite, Argument to) {
  if (!holdsSlice(v.getType()))
    return;
  auto here =
      create<mlir::UnrealizedConversionCastOp>(loc(a), b_.getIndexType(), v);
  kept_.push_back(
      {here, &a, param.str(), lent, toWrite, std::move(to), false, {}});
}

// Notes that the body returns `v` as the value of `n` here.
void Gen::noteReturned(const Node &n, Value v) {
  auto here =
      create<mlir::UnrealizedConversionCastOp>(loc(n), b_.getIndexType(), v);
  returned_.emplace_back(here, &n);
}

// Where the slices in a `t` are that a copy of it would share: a value with one
// owner answers for its own, since what is borrowed from it may not be kept in
// a state, or given to a parameter in the region `program`.
void Gen::sharedPaths(Type t, access::Path &path,
                      std::vector<access::Path> &out) {
  if (mlir::isa<SliceType>(t))
    out.push_back(path);
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || hasOneOwner(rt) || !holdsSlice(rt))
    return;
  for (auto [i, name] : llvm::enumerate(rt.getFieldNames())) {
    if (rt.isSpecField(i))
      continue;
    path.push_back(name);
    sharedPaths(rt.getFieldTypes()[i], path, out);
    path.pop_back();
  }
}

// Where the slices in a `t` are that whoever holds it may write, as
// writableLeaves finds them.
void Gen::writablePaths(Type t, bool lent, access::Path &path,
                        std::vector<access::Path> &out) {
  if (mlir::isa<SliceType>(t) && lent)
    out.push_back(path);
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || path.size() > 8 || hasOneOwner(t) || !holdsSlice(rt))
    return;
  for (auto [i, name] : llvm::enumerate(rt.getFieldNames())) {
    if (rt.isSpecField(i) || rt.isLentField(i))
      continue;
    path.push_back(name);
    writablePaths(rt.getFieldTypes()[i],
                  lendsToWrite(rt, name) || (lent && types_.isVariant(rt)),
                  path, out);
    path.pop_back();
  }
}

// The call that `here`, made as its argument was, marks: of `to`, where one is
// found, since another argument may make a call with the same value first.
static mlir::Operation *callAfter(mlir::UnrealizedConversionCastOp here,
                                  const std::pair<std::string, unsigned> &to) {
  Value v = here.getOperand(0);
  for (mlir::Operation *op = here->getNextNode(); op; op = op->getNextNode())
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
        call && call.getCallee() == to.first &&
        to.second < call.getNumOperands() && call.getOperand(to.second) == v)
      return op;
  for (mlir::Operation *op = here->getNextNode(); op; op = op->getNextNode())
    if (mlir::isa<mlir::func::CallOp>(op) &&
        llvm::is_contained(op->getOperands(), v))
      return op;
  return here;
}

// Whether `op` is a use of the buffers of its operand `i` that the rule is
// about: of any where `lent`, and else only a write.
bool Gen::usesKept(mlir::Operation *op, unsigned i, bool lent) {
  if (mlir::isMemoryEffectFree(op) ||
      mlir::isa<mlir::UnrealizedConversionCastOp, LoanOp, ShareOp, StateOp,
                DebugLocalOp, mlir::scf::YieldOp, mlir::scf::ConditionOp,
                mlir::scf::IfOp, mlir::scf::ForOp, mlir::scf::WhileOp>(op) ||
      op->hasAttr("pia.in_contract") ||
      llvm::isa_and_nonnull<contract::ContractDialect>(op->getDialect()))
    return false;
  if (auto s = mlir::dyn_cast<StoreOp>(op))
    // A slice stored in a state or a record is another way to it.
    return lent || op->getOperand(i) == s.getBuffer();
  if (mlir::isa<LoadOp>(op))
    return lent;
  if (auto c = mlir::dyn_cast<mlir::func::CallOp>(op)) {
    auto it = sigs_.find(c.getCallee().str());
    if (it == sigs_.end() || i >= it->second.params.size())
      return true;
    const sema::Param &p = it->second.params[i];
    if (p.spec || (it->second.item && (hasFlag(*it->second.item, "spec") ||
                                       hasFlag(*it->second.item, "lemma"))))
      return false;
    return lent || writes(p) || sema::hasModifier(p.modifiers, "mutable");
  }
  return true;
}

// Whether `call` kept only a part of a buffer, and `op`, which comes after it
// in the same round of every loop, uses a part of that buffer through its
// operand `i`: then a goal at `op` says that they share no element (#2100).
bool Gen::keptPartApart(const Kept &k, mlir::Operation *call,
                        mlir::Operation *op, unsigned i) {
  Value kept = mlir::UnrealizedConversionCastOp(k.at).getOperand(0);
  Value used = op->getOperand(i);
  // Whole, it leaves nothing to use.
  if (!kept.getDefiningOp<SliceOp>() || !mlir::isa<SliceType>(used.getType()) ||
      !call->getBlock()->findAncestorOpInBlock(*op))
    return false;
  Value a = bufferOf(kept), b = bufferOf(used);
  if (!a || !b || !sameStorage(a, b))
    return false;
  Value index;
  if (auto load = mlir::dyn_cast<LoadOp>(op))
    index = load.getIndex();
  else if (auto store = mlir::dyn_cast<StoreOp>(op);
           store && used == store.getBuffer())
    index = store.getIndex();
  // The elements of a cast view are not its storage's.
  if (index && castSource(b))
    return false;
  OpBuilder::InsertionGuard guard(b_);
  b_.setInsertionPoint(op);
  Location l = op->getLoc();
  apartGoal(l, kept, used,
            cat("this does not overlap the part that '", k.param, "' may keep"),
            "", index);
  return true;
}

// Which calls may have kept each piece of memory, and which states hold it
// (access::Walk).
struct Gen::MemoryUses {
  // A call, by its place in `kept`, and whether a loop came round since: it
  // may then have kept another part of the memory too.
  using Calls = std::set<std::pair<unsigned, bool>>;
  struct State {
    Calls any;     // each of them
    Calls toWrite; // those it was lent to be written by
    // Who may hold it, for `writable` and `readable` (ADR 0141, section 2): a
    // holder is one of `kept`, or a loop whose invariant speaks of it. Where a
    // state may hold it too, those which may have put it there.
    Calls held, heldToWrite;
    Calls placed, placedToWrite;

    std::array<Calls *, 6> all() {
      return {&any, &toWrite, &held, &heldToWrite, &placed, &placedToWrite};
    }
    std::array<const Calls *, 6> all() const {
      return {&any, &toWrite, &held, &heldToWrite, &placed, &placedToWrite};
    }
  };
  using Walk = access::Walk<MemoryUses>;

  Gen &gen;
  const Node &body;
  const sema::FuncSig &sig;
  std::vector<Kept> kept;
  // The states in scope whose slots hold slices, and what these are.
  std::vector<std::pair<BindingPtr, Type>> states;
  llvm::DenseMap<mlir::Operation *, unsigned> keptHere;
  llvm::DenseMap<mlir::Operation *, const Node *> returnedHere;
  llvm::DenseMap<mlir::Operation *, std::vector<unsigned>> at;
  std::vector<mlir::Operation *> calls;
  // Whether each of them is one, rather than the mark where none was found.
  std::vector<bool> isCall;
  // The uses, by their operands, that a goal shows apart from what a call kept.
  std::set<std::tuple<mlir::Operation *, unsigned, unsigned>> shown;
  bool ok = true;

  // What is asked of memory: whether these alone may hold it, or others too,
  // which nothing here can name.
  struct Holders {
    std::set<unsigned> events;
    bool open = false;
    std::string why;    // what others there may be
    bool found = false; // the walk came by
    bool fresh = true;  // it is memory that the function had made
  };
  bool asks; // whether anything is
  // The holders that are not calls, from the number `kept.size()` on.
  std::vector<mlir::Operation *> others;
  llvm::DenseMap<mlir::Operation *, unsigned> numbers;
  // The invariant that each `writable` in one is part of.
  llvm::DenseMap<mlir::Operation *, contract::InvariantOp> invariants;
  llvm::DenseMap<mlir::Operation *, std::vector<contract::WritableOp>> inLoop;
  // What each `writable` asks, and the names of its answers.
  std::map<std::pair<mlir::Operation *, llvm::StringRef>, Holders> answers;
  // What a call's callee asks of its arguments, by parameter.
  llvm::MapVector<mlir::Operation *, std::map<std::string, Holders>> atCalls;

  MemoryUses(Gen &gen, mlir::func::FuncOp fn, const Node &body,
             const sema::FuncSig &sig, std::vector<Kept> given, bool asks)
      : gen(gen), body(body), sig(sig), kept(std::move(given)), asks(asks) {
    if (asks)
      fn.walk([&](contract::InvariantOp inv) {
        for (contract::WritableOp w : askedBy(inv.getPredicate())) {
          invariants[w] = inv;
          inLoop[inv->getParentOp()].push_back(w);
        }
      });
    for (Kept &k : kept) {
      keptHere[k.at] = calls.size();
      calls.push_back(callAfter(k.at, k.to));
      isCall.push_back(mlir::isa<mlir::func::CallOp>(calls.back()));
      at[calls.back()].push_back(calls.size() - 1);
    }
    for (const auto &[here, n] : gen.returned_)
      returnedHere[here] = n;
    for (const auto &scope : gen.scopes_)
      for (const auto &[name, x] : scope) {
        Type t =
            x->state && x->entry ? gen.elementType(x->entry.getType()) : Type();
        if (t && holdsSlice(t) &&
            llvm::none_of(states, [&](const auto &s) { return s.first == x; }))
          states.emplace_back(x, t);
      }
  }

  bool join(State &into, const State &from) {
    bool changed = false;
    for (auto [to, more] : llvm::zip(into.all(), from.all())) {
      size_t was = to->size();
      to->insert(more->begin(), more->end());
      changed |= was != to->size();
    }
    return changed;
  }
  void nextRound(State &s) {
    for (Calls *calls : s.all()) {
      Calls next;
      for (auto [k, round] : *calls)
        next.insert({k, true});
      *calls = std::move(next);
    }
  }
  void onlyThere(const State *here, const State &there,
                 std::set<mlir::Operation *> &out) const {
    for (auto [k, round] : there.any)
      if (!here ||
          (!here->any.contains({k, false}) && !here->any.contains({k, true})))
        out.insert(calls[k]);
  }
  Value castSource(Value v) const { return Gen::castSource(v); }
  bool isSlot(Value v) const { return gen.stateAt(v) != nullptr; }
  bool mayMove(Value from, Value to) const {
    return gen.mayHold(to.getType(), from.getType());
  }
  llvm::ArrayRef<Value> lentFrom(Value v) const {
    auto it = gen.borrowedFrom_.find(v);
    return it == gen.borrowedFrom_.end() ? llvm::ArrayRef<Value>()
                                         : llvm::ArrayRef<Value>(it->second);
  }
  bool repeats(mlir::Operation *op) const {
    return !mlir::isa<contract::ContractDialect>(op->getDialect());
  }

  std::vector<access::Path> shared(Type t) {
    access::Path path;
    std::vector<access::Path> out;
    gen.sharedPaths(t, path, out);
    return out;
  }
  std::vector<access::Path> writable(Type t, bool lent) {
    access::Path path;
    std::vector<access::Path> out;
    gen.writablePaths(t, lent, path, out);
    return out;
  }

  // Where every slice in a `t` is.
  static std::vector<access::Path> slices(Type t) {
    access::Path path;
    std::vector<access::Path> out;
    slices(t, path, out);
    return out;
  }
  static void slices(Type t, access::Path &path,
                     std::vector<access::Path> &out) {
    if (mlir::isa<SliceType>(t))
      out.push_back(path);
    auto rt = mlir::dyn_cast<RecordType>(t);
    if (!rt || !holdsSlice(rt))
      return;
    for (auto [i, name] : llvm::enumerate(rt.getFieldNames())) {
      if (rt.isSpecField(i))
        continue;
      path.push_back(name);
      slices(rt.getFieldTypes()[i], path, out);
      path.pop_back();
    }
  }

  using Memories = std::set<access::Memory>;

  static Memories memories(const Walk &walk, Value v,
                           const std::vector<access::Path> &paths) {
    Memories out;
    for (const access::Path &path : paths)
      for (const access::Reach &r : walk.reach(v, path))
        out.insert(r.memory);
    return out;
  }

  // What the slot of the state `s`, a `t`, holds: what it lends for writing,
  // or all of it with `toRead`.
  Memories inState(const Walk &walk, const BindingPtr &s, Type t, bool toRead) {
    Memories out;
    for (const access::Path &path :
         toRead ? slices(t) : writable(t, /*lent=*/false))
      for (const access::Reach &r : walk.inSlot(s->entry, path))
        out.insert(r.memory);
    return out;
  }

  // The state but `but` that holds some of `memory` here: to write, or at all
  // with `toRead`. Null for none.
  BindingPtr heldBy(const Walk &walk, const Memories &memory,
                    const BindingPtr &but, bool toRead) {
    if (!memory.empty())
      for (const auto &[s, t] : states)
        if (s != but &&
            llvm::any_of(inState(walk, s, t, toRead),
                         [&](const auto &m) { return memory.contains(m); }))
          return s;
    return nullptr;
  }

  void refuse(const Node &n, const std::string &why) {
    if (std::exchange(ok, false))
      gen.fail(n, why);
  }

  // Whether the call `k` is not known to keep it, so that nothing is refused
  // for it: not known yet in this run, or known not to by marks of other
  // modules, which this function then depends on.
  bool leftOpen(const Kept &k) {
    if (k.open)
      gen.openKept_.insert(k.to);
    gen.relyOn(k.by, *k.node);
    return k.open || !k.by.empty();
  }

  // The argument of a call that may keep it: no state may still lend it for
  // writing, nor hold it at all where the call may write it.
  void notHeld(const Walk &walk, const Kept &k) {
    Value v = mlir::UnrealizedConversionCastOp(k.at).getOperand(0);
    Type t = v.getType();
    BindingPtr s =
        heldBy(walk, memories(walk, v, slices(t)), nullptr, /*toRead=*/false);
    bool read = !s;
    if (read)
      s = heldBy(walk, memories(walk, v, writable(t, k.toWrite)), nullptr,
                 /*toRead=*/true);
    if (s && !leftOpen(k))
      refuse(*k.node,
             cat("'", k.param,
                 "' borrows from 'program', so the call may keep this, which "
                 "the state '",
                 s->name,
                 read ? "' holds to read, and lend it to be written; store "
                        "another value in '"
                      : "' holds to write; store another value in '",
                 s->name, "' first"));
  }

  // The function returns `v`. What its caller may write no state still holds:
  // the next call would lend it again, and callers take two such results to be
  // apart. Nor may the caller read what a state may still write: a later call
  // may write it, or lend it to be written, while the caller holds this.
  void handedOut(const Walk &walk, const Node &n, Value v) {
    Type t = v.getType();
    bool lent =
        sig.lentFromRegion && sema::hasModifier(sig.lentModifiers, "mutable");
    // An array is returned as a slice of all of it.
    std::vector<access::Path> paths = writable(t, lent);
    if (lent && mlir::isa<SliceType>(sig.result) && mlir::isa<ArrayType>(t))
      paths.emplace_back();
    if (BindingPtr s =
            heldBy(walk, memories(walk, v, paths), nullptr, /*toRead=*/true))
      refuse(n, cat("'", itemNameOf(sig),
                    "' returns a slice that its caller "
                    "may write and that the state '",
                    s->name,
                    "' still holds, so two calls would lend the same memory; "
                    "store another value in '",
                    s->name, "' first"));
    else if (BindingPtr s = heldBy(walk, memories(walk, v, slices(t)), nullptr,
                                   /*toRead=*/false))
      refuse(n, cat("'", itemNameOf(sig),
                    "' returns a view of memory that the ", "state '", s->name,
                    "' holds to write, so a later call may write it while the "
                    "caller reads it; return a copy or an element, or hold the "
                    "slice in a field that is not 'mutable'"));
  }

  // `x`, a state or a record that the caller gets back, outlives the call: a
  // slice that it lends for writing is in no state too, and it views none that
  // a state may write.
  void leftIn(const BindingPtr &x, const Memories &toWrite, const Memories &all,
              const Walk &walk) {
    BindingPtr s = heldBy(walk, toWrite, x, /*toRead=*/true);
    // One it holds only to read stays as it is for good (#2085).
    bool read = !s;
    if (read)
      s = heldBy(walk, all, x, /*toRead=*/false);
    if (s)
      refuse(body,
             cat("'", itemNameOf(sig), "' leaves in '", x->name,
                 read ? "' a view of memory that the state '"
                      : "' a slice to write that the state '",
                 s->name,
                 read ? "' holds to write, so it may change behind it; store "
                        "another value in '"
                      : "' still holds, so both would lend the same memory; "
                        "store another value in '",
                 s->name, "' first"));
  }

  // Each `writable` and `readable` that `p` is made of, and with `alone` those
  // that hold wherever it does.
  static std::vector<contract::WritableOp> askedBy(Value p,
                                                   bool alone = false) {
    std::vector<contract::WritableOp> out;
    llvm::SmallVector<Value> work{p};
    llvm::DenseSet<mlir::Operation *> seen;
    while (!work.empty()) {
      mlir::Operation *op = work.pop_back_val().getDefiningOp();
      if (!op || !seen.insert(op).second)
        continue;
      if (auto w = mlir::dyn_cast<contract::WritableOp>(op))
        out.push_back(w);
      else if (!alone || mlir::isa<mlir::arith::AndIOp>(op)) {
        work.append(op->operand_begin(), op->operand_end());
        op->walk([&](mlir::Operation *in) {
          if (in != op)
            work.append(in->operand_begin(), in->operand_end());
        });
      }
    }
    return out;
  }

  bool followsPlaces() const { return asks; }

  // The number of the holder that `op` makes.
  unsigned numberOf(mlir::Operation *op) {
    auto [it, fresh] = numbers.try_emplace(op, kept.size() + others.size());
    if (fresh)
      others.push_back(op);
    return it->second;
  }

  // `op` may put `m` at `path` of what `slot` holds.
  void placed(Walk &walk, mlir::Operation *op, Value slot,
              const access::Path &path, const access::Memory &m) {
    if (ownState(m))
      return;
    unsigned n = numberOf(op);
    access::Walk<MemoryUses>::State &s = walk.state(m);
    s.placed.insert({n, false});
    if (llvm::is_contained(
            writable(gen.elementType(slot.getType()), /*lent=*/false), path))
      s.placedToWrite.insert({n, false});
  }

  // Whether `m` was in a state before the function saw it.
  bool ownState(const access::Memory &m) const {
    return isSlot(Value::getFromOpaquePointer(m.made));
  }

  // Whether the function had `m` made: a call returned it, or it is an array of
  // its own. What it was given or read, another may hold.
  bool madeHere(const access::Memory &m) {
    Value v = Value::getFromOpaquePointer(m.made);
    return !mlir::isa<mlir::BlockArgument>(v) && !isSlot(v) &&
           !mlir::isa_and_nonnull<LoadOp>(v.getDefiningOp());
  }

  // Whether what the holder `n` did is known at `at` by the path to it alone:
  // each loop round it is one that `at` is in too.
  bool known(unsigned n, mlir::Operation *at) const {
    if (n < kept.size() && !isCall[n])
      return false;
    mlir::Operation *op = n < kept.size() ? calls[n] : others[n - kept.size()];
    // An invariant speaks for the rounds of its loop, and after it.
    if (auto w = mlir::dyn_cast<contract::WritableOp>(op))
      op = invariants.lookup(w)->getParentOp();
    for (op = op->getParentOp(); op && !op->isAncestor(at);
         op = op->getParentOp())
      if (!mlir::isa<mlir::scf::IfOp>(op))
        return false;
    return true;
  }

  // Adds to `out` who may hold `reaches` at `at`, or may write it with
  // `toWrite`.
  void holders(Walk &walk, const access::Reaches &reaches, bool toWrite,
               mlir::Operation *at, Holders &out) {
    auto others = [&](const std::string &why) {
      if (!std::exchange(out.open, true))
        out.why = why;
    };
    auto add = [&](std::pair<unsigned, bool> event) {
      if (!event.second && known(event.first, at))
        out.events.insert(event.first);
      else if (event.first < kept.size())
        others(cat("it was lent to '", kept[event.first].param,
                   "' in a loop, whose invariant does not say what became of "
                   "it"));
      else
        others("a loop gave it to a state, and the loop's invariant does not "
               "say what became of it");
    };
    for (const access::Reach &r : reaches) {
      const State *s = walk.find(r.memory);
      if (s)
        for (auto event : toWrite ? s->heldToWrite : s->held) {
          if (event.first < kept.size()) {
            const Kept &k = kept[event.first];
            if (r.through.contains(calls[event.first]))
              continue;
            leftOpen(k);
            if (!k.by.empty())
              continue;
          }
          add(event);
        }
      BindingPtr state = heldBy(walk, {r.memory}, nullptr, /*toRead=*/!toWrite);
      if (!state)
        continue;
      const Calls *placed = !s        ? nullptr
                            : toWrite ? &s->placedToWrite
                                      : &s->placed;
      if (!placed || placed->empty() || ownState(r.memory))
        others(cat("the state '", state->name, "' may hold it"));
      else
        for (auto event : *placed)
          add(event);
    }
  }

  // Who holds what `w` asks about, under the name `as`: at `at`, which is the
  // edge of a round of the loop `in` if any.
  void answer(Walk &walk, contract::WritableOp w, llvm::StringRef as,
              mlir::Operation *at, mlir::Operation *in = nullptr) {
    Holders &out = answers[{w, as}];
    out.found = true;
    for (Value v : w.getValue())
      for (const access::Path &path : access::buffersIn(v.getType())) {
        access::Path rest = path;
        Value root = walk.rootOf(v, rest);
        access::Reaches reaches;
        // What the head of a round reads is another value at its end.
        if (mlir::Operation *def = root.getDefiningOp();
            in && def && in->isAncestor(def)) {
          auto load = mlir::dyn_cast<LoadOp>(def);
          if (!load || !isSlot(load.getBuffer())) {
            if (!std::exchange(out.open, true))
              out.why = "a round of the loop makes another value here";
            continue;
          }
          reaches = walk.inSlot(load.getBuffer(), rest);
        } else {
          reaches = walk.reach(v, path);
        }
        holders(walk, reaches, w.getReadable(), at, out);
        for (const access::Reach &r : reaches)
          out.fresh &= madeHere(r.memory);
      }
  }

  // Whether `reaches` is one piece of memory, and it is known which.
  static bool isOne(const access::Reaches &reaches) {
    if (reaches.empty() || reaches.begin()->memory.rounds > 1)
      return false;
    const access::Memory &m = reaches.begin()->memory;
    return llvm::none_of(reaches, [&](const access::Reach &r) {
      return r.memory < m || m < r.memory;
    });
  }

  // `w` holds here, so nothing before gave the memory to who still has it.
  void grant(Walk &walk, contract::WritableOp w) {
    bool toWrite = w.getReadable();
    for (Value v : w.getValue())
      for (const access::Path &path : access::buffersIn(v.getType())) {
        access::Reaches reaches = walk.reach(v, path);
        if (isOne(reaches)) {
          const access::Memory m = reaches.begin()->memory;
          State &s = walk.state(m);
          for (Calls *calls : {&s.toWrite, &s.heldToWrite, &s.placedToWrite})
            calls->clear();
          if (!toWrite) {
            s = State();
            walk.release(m);
          }
          continue;
        }
        // It is one of several, and which is not known: this name for it is
        // clear of what the calls did.
        if (toWrite)
          continue;
        std::vector<mlir::Operation *> done;
        for (const access::Reach &r : reaches)
          if (const State *s = walk.find(r.memory))
            for (auto [k, round] : s->any)
              done.push_back(calls[k]);
        walk.clear(v, path, done);
      }
  }

  // The head of a round, or the end of a loop: its invariant says who holds
  // what `w` asks about.
  void atHead(Walk &walk, contract::WritableOp w, contract::InvariantOp inv) {
    if (llvm::is_contained(askedBy(inv.getPredicate(), /*alone=*/true), w)) {
      grant(walk, w);
      return;
    }
    std::pair<unsigned, bool> event{numberOf(w), false};
    for (Value v : w.getValue())
      for (const access::Path &path : access::buffersIn(v.getType())) {
        access::Reaches reaches = walk.reach(v, path);
        bool one = isOne(reaches);
        for (const access::Reach &r : reaches) {
          State &s = walk.state(r.memory);
          for (Calls *calls :
               {&s.heldToWrite, &s.placedToWrite, &s.held, &s.placed}) {
            if (w.getReadable() && calls == &s.held)
              break;
            if (one)
              calls->clear();
            calls->insert(event);
          }
        }
      }
  }

  void atEdge(mlir::Operation *loop, Walk &walk, bool after) {
    auto it = inLoop.find(loop);
    if (it == inLoop.end())
      return;
    for (contract::WritableOp w : it->second)
      answer(walk, w, after ? "pia.after" : "pia.entry",
             after ? loop->getRegions().back().back().getTerminator() : loop,
             loop);
  }

  void atExit(mlir::Operation *loop, Walk &walk) {
    if (auto it = inLoop.find(loop); it != inLoop.end())
      for (contract::WritableOp w : it->second)
        atHead(walk, w, invariants.lookup(w));
  }

  // What an operation of a contract asks or says of memory.
  void stepContract(mlir::Operation *op, Walk &walk, bool report) {
    if (auto w = mlir::dyn_cast<contract::WritableOp>(op)) {
      if (report && !invariants.contains(w))
        answer(walk, w, "pia.held", w);
    } else if (auto inv = mlir::dyn_cast<contract::InvariantOp>(op)) {
      for (contract::WritableOp w : askedBy(inv.getPredicate()))
        atHead(walk, w, inv);
    } else if (mlir::isa<contract::AssertOp, contract::AssumeOp>(op)) {
      for (contract::WritableOp w : askedBy(op->getOperand(0), /*alone=*/true))
        grant(walk, w);
    }
  }

  // Who holds the arguments of `call` that its callee's `requires` asks about.
  void askAtCall(Walk &walk, mlir::func::CallOp call) {
    auto it = gen.sigs_.find(call.getCallee().str());
    if (it == gen.sigs_.end() || !Gen::asksInRequires(it->second))
      return;
    for (auto [v, p] : llvm::zip(call.getOperands(), it->second.params))
      for (bool toWrite : {false, true})
        for (const access::Path &path : access::buffersIn(v.getType())) {
          Holders &out = atCalls[call][cat(p.name, toWrite ? " readable" : "")];
          out.found = true;
          holders(walk, walk.reach(v, path), toWrite, call, out);
        }
  }

  // Leaves what was found on the operations, for the verifier.
  void leaveAnswers() {
    OpBuilder &b = gen.b_;
    auto list = [&](const std::set<unsigned> &events) {
      return b.getI64ArrayAttr(
          llvm::SmallVector<int64_t>(events.begin(), events.end()));
    };
    for (const auto &[at, who] : answers) {
      if (who.found && !who.open)
        at.first->setAttr(at.second, list(who.events));
      // An assertion of this alone says what it claims, and what stands in
      // the way where that is known here.
      auto w = mlir::cast<contract::WritableOp>(at.first);
      auto name = w->getAttrOfType<mlir::StringAttr>("pia.name");
      if (at.second == "pia.held" && who.found &&
          llvm::any_of(w->getUsers(), [](mlir::Operation *user) {
            return mlir::isa<contract::AssertOp>(user);
          }))
        gen.noteAsserted(w, name ? name.getValue().str() : "",
                         !who.open && who.events.empty(), who.fresh);
      if (at.second == "pia.held" && name)
        for (mlir::Operation *user : w->getUsers())
          if (mlir::isa<contract::AssertOp>(user))
            user->setAttr(
                "pia.claim",
                b.getStringAttr(cat("nothing else may ",
                                    w.getReadable() ? "write" : "hold", " '",
                                    name.getValue().str(), "'",
                                    who.open ? cat(", but ", who.why) : "")));
    }
    for (const auto &[call, asked] : atCalls) {
      llvm::SmallVector<mlir::NamedAttribute> found;
      for (const auto &[param, who] : asked)
        if (!who.open)
          found.push_back(b.getNamedAttr(param, list(who.events)));
      call->setAttr("pia.asked", b.getDictionaryAttr(found));
    }
    std::map<mlir::Operation *, std::map<std::string, std::set<unsigned>>> keep;
    for (auto [n, k] : llvm::enumerate(kept))
      if (isCall[n])
        keep[calls[n]][k.param].insert(n);
    for (const auto &[call, params] : keep) {
      llvm::SmallVector<mlir::NamedAttribute> found;
      for (const auto &[param, ids] : params)
        found.push_back(b.getNamedAttr(param, list(ids)));
      call->setAttr("pia.keeps", b.getDictionaryAttr(found));
    }
    for (auto [op, n] : numbers) {
      if (mlir::isa<contract::WritableOp>(op)) {
        op->setAttr("pia.event", b.getI64IntegerAttr(n));
        continue;
      }
      OpBuilder::InsertionGuard guard(b);
      b.setInsertionPointAfter(op);
      gen.create<contract::PlacedOp>(op->getLoc(), n);
    }
  }

  void step(mlir::Operation *op, Walk &walk, bool report) {
    if (asks) {
      stepContract(op, walk, report);
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op); call && report)
        askAtCall(walk, call);
    }
    if (auto k = keptHere.find(op); report && k != keptHere.end())
      notHeld(walk, kept[k->second]);
    if (auto n = returnedHere.find(op); report && n != returnedHere.end())
      handedOut(walk, *n->second, op->getOperand(0));
    if (report)
      for (unsigned i = 0; ok && i < op->getNumOperands(); ++i)
        if (holdsSlice(op->getOperand(i).getType()) &&
            gen.usesKept(op, i, true))
          test(walk, op->getOperand(i), op->getLoc(), true,
               gen.usesKept(op, i, false), op, i);
    auto here = at.find(op);
    if (here == at.end())
      return;
    for (unsigned k : here->second) {
      Value v = kept[k].at.getOperand(0);
      for (const access::Path &path : shared(v.getType()))
        for (const access::Reach &r : walk.reach(v, path)) {
          walk.concerns(r.memory, op);
          State &s = walk.state(r.memory);
          s.any.insert({k, false});
          s.held.insert({k, false});
        }
      // What a record lends to be read is only read, whatever the parameter
      // is.
      if (kept[k].lent)
        for (const access::Path &path :
             writable(v.getType(), mlir::isa<SliceType>(v.getType())))
          for (const access::Reach &r : walk.reach(v, path)) {
            State &s = walk.state(r.memory);
            s.toWrite.insert({k, false});
            s.heldToWrite.insert({k, false});
          }
    }
  }

  // The calls that may have kept the buffer at `path` of `v`. What one of them
  // returned is its caller's: it answers for what a state holds of that.
  Calls keptBy(Walk &walk, Value v, const access::Path &path, bool toWrite) {
    Calls out;
    for (const access::Reach &r : walk.reach(v, path))
      if (const State *s = walk.find(r.memory))
        for (auto [k, round] : toWrite ? s->toWrite : s->any)
          if (!r.through.contains(calls[k]))
            out.insert({k, round});
    return out;
  }

  // `v` is used, or written, at `l`: by the operand `i` of `op`, if any.
  void test(Walk &walk, Value v, Location l, bool uses, bool writes,
            mlir::Operation *op = nullptr, unsigned i = 0) {
    std::set<unsigned> apart;
    for (bool lent : {true, false}) {
      if (!(lent ? uses : writes))
        continue;
      for (const access::Path &path : shared(v.getType())) {
        Calls by = keptBy(walk, v, path, lent);
        for (auto [k, round] : by) {
          if (apart.contains(k) || leftOpen(kept[k]))
            continue;
          bool sameRound = op && !round && !by.contains({k, true});
          if (!sameRound || (!shown.contains({op, i, k}) &&
                             !gen.keptPartApart(kept[k], calls[k], op, i))) {
            refuse(l, kept[k], lent);
            return;
          }
          shown.insert({op, i, k});
          apart.insert(k);
        }
      }
    }
  }

  // `v` is given to the caller, which may write what a field lends it to.
  void returned(Walk &walk, Value v) {
    for (const access::Path &path :
         writable(v.getType(), mlir::isa<SliceType>(v.getType())))
      for (auto [k, round] : keptBy(walk, v, path, /*toWrite=*/false))
        refuse(gen.loc(body), kept[k], false);
  }

  void refuse(Location l, const Kept &k, bool lent) {
    if (leftOpen(k) || !std::exchange(ok, false))
      return;
    gen.failAt(body, l,
               cat("this was lent to '", k.param,
                   "', which borrows from 'program', so that call may have "
                   "kept it, and a later one may lend it again: ",
                   lent ? "it was lent to be written, so it cannot be used "
                          "after"
                        : "it cannot be written after",
                   " the call; declare '", k.param,
                   "' without 'program' if the call does not keep it, or "
                   "assert that it gave it back, with 'writable'"));
  }
};

// Whether `sig` has a clause of the `kind` that asks who holds memory.
bool Gen::asksIn(const sema::FuncSig &sig, NodeKind kind) {
  if (!sig.item || sig.item->kids.size() < 3 || !sig.item->kids[2])
    return false;
  return llvm::any_of(sig.item->kids[2]->kids, [&](const syntax::NodePtr &c) {
    return c && c->kind == kind &&
           (mentions(*c, "writable") || mentions(*c, "readable"));
  });
}

bool Gen::asksInRequires(const sema::FuncSig &sig) {
  return asksIn(sig, NodeKind::Requires);
}

// Whether `fn`, which is `sig`, asks who may hold memory, itself or by a call.
bool Gen::asksWho(mlir::func::FuncOp fn, const sema::FuncSig &sig) {
  if (asksIn(sig, NodeKind::Ensures))
    return true;
  return fn
      .walk([&](mlir::Operation *op) {
        auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
        auto it = call ? sigs_.find(call.getCallee().str()) : sigs_.end();
        return mlir::isa<contract::WritableOp>(op) ||
                       (it != sigs_.end() && asksInRequires(it->second))
                   ? mlir::WalkResult::interrupt()
                   : mlir::WalkResult::advance();
      })
      .wasInterrupted();
}

// `writable x`, or `readable x`: whether nothing else may hold the memory of
// x, or may write it.
R Gen::genWritable(const Node &n, bool readable) {
  const std::string &name = n.kids[0]->text;
  if (n.kids.size() != 2)
    return fail(n, cat("'", name, "' takes one argument"));
  if (!contract_)
    return fail(n, cat("'", name,
                       "' says who may hold memory, which only the "
                       "proof knows: use it in an 'assert', a contract or a "
                       "loop's invariant"));
  if (ghost_)
    return fail(n, cat("'", name,
                       "' asks who holds memory where it stands, "
                       "which a spec function or a lemma does not know"));
  if (inOld_)
    return fail(n, cat("'", name,
                       "' asks who holds memory where it stands, "
                       "so it cannot stand in 'old'; when the function is "
                       "called, that is what 'requires ",
                       name, "' says"));
  for (mlir::Operation *in = b_.getInsertionBlock()->getParentOp(); in;
       in = in->getParentOp())
    if (mlir::isa<contract::ForallOp, contract::ExistsOp>(in))
      return fail(n, cat("'", name,
                         "' cannot stand under a quantifier: it "
                         "asks about memory that the function names"));
  R v = genExpr(*n.kids[1], Type());
  if (!v)
    return v;
  unconsume(*n.kids[1]);
  if (access::buffersIn(v->value.getType()).empty())
    return fail(*n.kids[1], cat("'", name,
                                "' needs a value that holds memory, "
                                "such as a slice, found ",
                                typeName(v->type)));
  auto w = create<contract::WritableOp>(loc(n), b_.getI1Type(),
                                        mlir::ValueRange{v->value}, readable);
  // An imported generic's assertions are its own module's.
  if (adlModule_.empty() || adlModule_ == moduleName_)
    asserting_[w] = n.loc;
  else
    asserting_.erase(w);
  // A caller knows it of the argument for a parameter it lent as a whole.
  if (n.kids[1]->kind == NodeKind::Name) {
    w->setAttr("pia.name", b_.getStringAttr(n.kids[1]->text));
    if (BindingPtr b = lookup(n.kids[1]->text);
        b && b->isParam && b->value == b->entry)
      w->setAttr("pia.param", b_.getStringAttr(b->name));
  }
  return TV{w.getResult(), boolType()};
}

// The assertion of `w` alone, about `name`, was reached.
void Gen::noteAsserted(contract::WritableOp w, std::string name, bool needless,
                       bool fresh) {
  auto at = asserting_.find(w);
  if (!options_.asserted || at == asserting_.end())
    return;
  Options::Asserted &a = (*options_.asserted)[at->second.offset];
  a.at = at->second;
  a.name = std::move(name);
  a.readable = w.getReadable();
  a.needless &= needless;
  a.fresh &= fresh;
}

// Says on `call` that it may keep the operand `k.to`, for the core file: one
// bit for each operand from the lowest, and the highest for all from the 32nd
// on, of those it may keep and of those it may keep to write.
void Gen::noteMayKeep(mlir::func::CallOp call, const Kept &k) {
  std::array<int32_t, 2> bits{0, 0};
  if (auto had = call->getAttrOfType<mlir::DenseI32ArrayAttr>("pia.may_keep"))
    bits = {had[0], had[1]};
  for (auto [i, v] : llvm::enumerate(call.getOperands())) {
    // Where the call is another's than the one meant, whichever has the value.
    if (call.getCallee() == k.to.first ? i != k.to.second
                                       : v != k.at->getOperand(0))
      continue;
    auto bit = int32_t(uint32_t(1) << std::min<size_t>(i, 31));
    bits[0] |= bit;
    if (k.lent)
      bits[1] |= bit;
  }
  call->setAttr("pia.may_keep", b_.getDenseI32ArrayAttr(bits));
}

// Follows memory through the function just generated: what a call may have kept
// is not used, or not written, after it, and what outlives the function is
// lent to be written in one place only. `result` is what it returns, and
// `apart` says that what it leaves in states is checked. Where something asks
// who may hold memory (ADR 0141, section 2), `atEnd` is what to run once the
// postconditions are generated too.
bool Gen::checkMemory(const Node &body, mlir::func::FuncOp fn,
                      const sema::FuncSig &sig, Value result, bool apart,
                      std::function<void()> &atEnd) {
  std::vector<Kept> kept;
  for (Kept &k : std::exchange(kept_, {})) {
    auto call = mlir::dyn_cast<mlir::func::CallOp>(callAfter(k.at, k.to));
    std::optional<Keeps> keeps = Keeps{true, {}};
    if (call && call.getCallee() == k.to.first &&
        !call->hasAttr("pia.overload_candidates"))
      keeps = this->keeps(k.to);
    k.open = !keeps;
    if (keeps)
      k.by = keeps->by;
    if (call && (!keeps || keeps->kept))
      noteMayKeep(call, k);
    if (!keeps || keeps->kept || !k.by.empty())
      kept.push_back(std::move(k));
    else
      k.at.erase();
  }
  if (!checkReadings(body, fn, kept))
    return false;
  bool asks = apart && asksWho(fn, sig);
  struct Followed {
    MemoryUses uses;
    MemoryUses::Walk walk;
    Followed(Gen &gen, mlir::func::FuncOp fn, const Node &body,
             const sema::FuncSig &sig, std::vector<Kept> kept, bool asks)
        : uses(gen, fn, body, sig, std::move(kept), asks), walk(uses) {}
  };
  auto followed =
      std::make_shared<Followed>(*this, fn, body, sig, std::move(kept), asks);
  MemoryUses &uses = followed->uses;
  MemoryUses::Walk &walk = followed->walk;
  kept.clear();
  apart &= !uses.states.empty();
  if (!uses.kept.empty() || apart || asks)
    walk.run(fn.getBody());
  // What the function returns is used by its caller, which may be given it
  // before a `defer` stores something.
  if (!uses.kept.empty() && result && sig.result && holdsSlice(sig.result)) {
    bool lent = sema::hasModifier(sig.lentModifiers, "mutable") ||
                sema::hasModifier(sig.lentModifiers, "out");
    uses.test(walk, result, loc(body), true, lent);
    if (!mlir::isa<SliceType>(sig.result))
      uses.returned(walk, result);
  }
  if (apart && handsOut_ && result)
    uses.handedOut(walk, body, result);
  // And so is what it leaves in a parameter.
  std::vector<BindingPtr> left;
  for (const sema::Param &p : sig.params)
    if (BindingPtr b =
            p.spec || p.isStatic || !writes(p) ? nullptr : lookup(p.name);
        b && b->value && b->type && holdsSlice(b->type))
      left.push_back(b);
  for (const BindingPtr &b : left) {
    uses.test(walk, b->value, loc(body), true, false);
    uses.returned(walk, b->value);
  }
  if (apart) {
    for (const auto &[s, t] : uses.states)
      uses.leftIn(s, uses.inState(walk, s, t, /*toRead=*/false),
                  uses.inState(walk, s, t, /*toRead=*/true), walk);
    for (const BindingPtr &b : left)
      uses.leftIn(
          b,
          MemoryUses::memories(walk, b->value,
                               uses.writable(b->type, /*lent=*/false)),
          MemoryUses::memories(walk, b->value, MemoryUses::slices(b->type)),
          walk);
  }
  for (Kept &k : uses.kept)
    k.at.erase();
  for (auto &[here, n] : std::exchange(returned_, {}))
    here.erase();
  if (asks && uses.ok) {
    // Others may take their places in memory.
    uses.keptHere.clear();
    uses.returnedHere.clear();
    mlir::Operation *last = &fn.getBody().back().back();
    atEnd = [followed, last] {
      // What comes now was not refused before, and gives no error.
      followed->uses.ok = false;
      followed->walk.resume(last->getNextNode());
      followed->uses.leaveAnswers();
    };
  }
  return uses.ok;
}

// Whether a `to` may hold a slice that a `from` holds, in a field that holds a
// loan too. A `cast` shows numbers as other numbers (Gen::mayView).
bool Gen::mayHold(Type to, Type from) {
  llvm::SmallVector<Type> a, b;
  std::function<void(Type, llvm::SmallVector<Type> &, unsigned)> all =
      [&](Type t, llvm::SmallVector<Type> &out, unsigned depth) {
        if (!t || depth > 8)
          return;
        if (Type e = elementType(t)) {
          if (mlir::isa<SliceType>(t))
            out.push_back(e);
          all(e, out, depth + 1);
        } else if (auto rt = mlir::dyn_cast<RecordType>(t)) {
          for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
            if (!rt.isSpecField(i))
              all(f, out, depth + 1);
        }
      };
  all(to, a, 0);
  all(from, b, 0);
  return llvm::any_of(a, [&](Type x) {
    return llvm::any_of(b, [&](Type y) {
      return x == y || (!viewsStorage(x) && !viewsStorage(y));
    });
  });
}

// Whether a call that writes a `t` may leave another slice in it: a plain slice
// stays where it is, and only its elements change. Null for a type not known.
bool Gen::mayFill(Type t) {
  auto s = mlir::dyn_cast_or_null<SliceType>(t);
  return !s || viewsStorage(s.getElementType());
}

// A call that may write the state `s` may return what it held, or put it in a
// record `taker` that it writes, and so what this function read from it or
// stored there: a write through either is seen by the other. `out`, a `t`, is
// what the one or the other lends.
void Gen::shareTaken(const BindingPtr &s, Type t, const BindingPtr &taker,
                     Lenders &out) {
  if (!s || !s->state || !s->selfLoan || !mayHold(t, s->type))
    return;
  BindingPtr loan;
  for (const auto &scope : scopes_)
    for (const auto &[name, x] : scope)
      if (x && x != s && x != taker && !x->region && !x->state && x->type &&
          holdsSlices(x->type) && llvm::is_contained(x->lenders, s->selfLoan)) {
        if (!loan) {
          // It is from the region `program`, as all that a state holds.
          loan = std::make_shared<Binding>();
          loan->name = "program";
          loan->region = loan->shared = true;
        }
        addLenders(x->lenders, {loan});
      }
  if (loan)
    addLenders(out, {loan});
}

// A call that may write several states may move what one of them holds to
// another (#2114): what this function read from the one is lent by the other
// too from now on. True if that is news.
bool Gen::mixStates(const std::vector<BindingPtr> &states) {
  bool changed = false;
  for (const BindingPtr &from : states)
    for (const BindingPtr &to : states)
      if (from != to && from->selfLoan && to->selfLoan &&
          mayHold(to->type, from->type))
        for (const auto &scope : scopes_)
          for (const auto &[name, x] : scope)
            if (x && !x->region && !x->state && x->type &&
                holdsSlices(x->type) &&
                llvm::is_contained(x->lenders, from->selfLoan) &&
                !llvm::is_contained(x->lenders, to->selfLoan)) {
              addLenders(x->lenders, {to->selfLoan});
              changed = true;
            }
  return changed;
}

// The functions that `call` may be a call of, by name.
std::vector<sema::FuncSig *> Gen::calledBy(const Node &call) {
  if (call.kind != NodeKind::Apply || call.kids.empty())
    return {};
  const Node *f = call.kids[0].get();
  if (f->kind == NodeKind::Instantiate && !f->kids.empty())
    f = f->kids[0].get();
  return f->kind == NodeKind::Name ? overloadSet(f->text)
                                   : std::vector<sema::FuncSig *>();
}

// Whether each argument of a call of `sig` may be written. The parameters of a
// generic have no types, so only its item says.
std::vector<bool> Gen::writtenArguments(const sema::FuncSig &sig) {
  std::vector<bool> out;
  if (!sig.isGeneric()) {
    for (const sema::Param &p : sig.params)
      out.push_back(writes(p) && !p.spec);
    return out;
  }
  for (const syntax::NodePtr &p : sig.item->kids[0]->kids) {
    if (p->kind != NodeKind::Param || sema::isTypeParam(*p))
      continue;
    const Node *annot = p->kids.empty() ? nullptr : p->kids[0].get();
    llvm::StringRef mods = annot && annot->kind == NodeKind::Annot
                               ? llvm::StringRef(annot->kids[0]->text)
                               : "";
    out.push_back(p->flags != "spec" && (sema::hasModifier(mods, "inout") ||
                                         sema::hasModifier(mods, "out")));
  }
  return out;
}

// Whether a call of the generic `sig` may return slices of a region that it
// does not say are fresh, and so what a state held.
bool Gen::mayReturnHeld(const sema::FuncSig &sig) {
  const Node &ret = *sig.item->kids[1];
  if (ret.kind != NodeKind::RetAnnot || ret.kids.empty() ||
      regionsOfFlags(ret.flags).empty())
    return false;
  const Node *lent = sema::findLentAnnot(*ret.kids[0]);
  return !lent || !sema::hasModifier(lent->kids[0]->text, "out");
}

// The start of a round of `loop`: what a round before stored in a state, took
// from one or had a call move, a state may lend from the first use on (#2115).
void Gen::enterWithStates(const Node &loop) {
  std::vector<BindingPtr> states;
  for (const auto &scope : scopes_)
    for (const auto &[name, s] : scope)
      if (s && s->state && s->selfLoan && s->type && holdsSlices(s->type) &&
          !llvm::is_contained(states, s))
        states.push_back(s);
  if (states.empty())
    return;
  bool changed;
  auto give = [&](const BindingPtr &to, const BindingPtr &loan) {
    if (to->region || to->state || !to->type || !holdsSlices(to->type) ||
        llvm::is_contained(to->lenders, loan))
      return;
    to->lenders.push_back(loan);
    changed = true;
  };
  // What a call may have taken from each state shares this loan, and so does
  // what was read from it or stored there.
  std::map<const Binding *, BindingPtr> taken;
  auto takenFrom = [&](const BindingPtr &s) {
    BindingPtr &loan = taken[s.get()];
    if (!loan) {
      loan = std::make_shared<Binding>();
      loan->name = "program";
      loan->region = loan->shared = true;
    }
    for (const auto &scope : scopes_)
      for (const auto &[name, x] : scope)
        if (x && llvm::is_contained(x->lenders, s->selfLoan))
          give(x, loan);
    return loan;
  };
  // What `from` is lent by states, or shares with others, `to` is too.
  auto lend = [&](const BindingPtr &to, const BindingPtr &from) {
    if (from->state) {
      give(to, from->selfLoan);
      return;
    }
    if (from->region) {
      give(to, from);
      return;
    }
    Lenders own = from->lenders;
    for (const BindingPtr &x : own)
      if (x->ofState || (x->shared && !x->fresh))
        give(to, x);
  };
  // `x` is stored in the state `s`, which then lends it to all that may be the
  // same storage (lentByState).
  auto keep = [&](const BindingPtr &s, const BindingPtr &x) {
    std::set<const Binding *> stored = storageLent({x});
    for (const auto &scope : scopes_)
      for (const auto &[name, y] : scope)
        if (y && !y->region && !y->state && y->type &&
            mayHold(s->type, y->type) &&
            (y == x || (!stored.empty() &&
                        sharesSlices(y->type, /*sealedOnly=*/true) &&
                        meet(storageLent({y}), stored))))
          give(y, s->selfLoan);
  };
  // The states that the call `n` may return what they held of.
  auto returned = [&](const Node &n, Lenders &out) {
    for (const sema::FuncSig *sig : calledBy(n)) {
      // Which states an instance takes is not known before it is made.
      bool generic = sig->isGeneric();
      if (generic ? !mayReturnHeld(*sig)
                  : !sig->result || sig->resultRegions.empty() ||
                        lendsFresh(*sig))
        continue;
      for (const BindingPtr &s : states)
        if (generic || (mayHold(sig->result, s->type) &&
                        llvm::any_of(sig->params, [&](const sema::Param &p) {
                          return p.isStatic && writes(p) && p.name == s->name;
                        })))
          addLenders(out, {takenFrom(s)});
    }
  };
  // The bindings that `value` names, itself or through what the loop binds: a
  // pattern may bind part of anything the loop names.
  std::function<void(const Node &, std::set<std::string> &, Lenders &)> names =
      [&](const Node &value, std::set<std::string> &seen, Lenders &out) {
        syntax::preorder(value, [&](const Node &n) {
          if (n.kind == NodeKind::Apply && !n.kids.empty() &&
              n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == "len")
            return false;
          returned(n, out);
          if (n.kind != NodeKind::Name)
            return true;
          if (BindingPtr b = lookup(n.text)) {
            addLenders(out, {b});
            return true;
          }
          if (!seen.insert(n.text).second)
            return true;
          syntax::preorder(loop, [&](const Node &k) {
            if (k.kind == NodeKind::LetIn && k.text == n.text &&
                k.kids.size() > 3)
              names(*k.kids[3], seen, out);
            else if (k.kind == NodeKind::PVar && k.text == n.text)
              names(loop, seen, out);
            return true;
          });
          return true;
        });
      };
  auto store = [&](const BindingPtr &to, const Node &value) {
    if (!to || to->region || !to->type)
      return;
    std::set<std::string> seen;
    Lenders from;
    names(value, seen, from);
    for (const BindingPtr &x : from) {
      if (x == to ||
          (!x->region && (!x->type || !mayHold(to->type, x->type))))
        continue;
      // A loan of what a call took from a state, if anything.
      if (x->region && llvm::none_of(states, [&](const BindingPtr &s) {
            auto it = taken.find(s.get());
            return it != taken.end() && it->second == x &&
                   mayHold(to->type, s->type);
          }))
        continue;
      if (to->state)
        keep(to, x);
      else
        lend(to, x);
    }
  };
  // A call may put what a state holds in a record that it writes, which then
  // shares with what was read from that state (shareTaken).
  auto written = [&](const Node &call) {
    for (const sema::FuncSig *sig : calledBy(call)) {
      std::vector<bool> writes = writtenArguments(*sig);
      for (size_t i = 0; i < writes.size() && i + 1 < call.kids.size(); ++i) {
        if (!writes[i])
          continue;
        BindingPtr b;
        bool element = false;
        Type t = placeType(*call.kids[i + 1], b, element);
        if (!b || b->state || b->region || !b->type || !mayFill(t))
          continue;
        for (const BindingPtr &s : states)
          if (mayHold(t ? t : b->type, s->type))
            give(b, takenFrom(s));
      }
    }
  };
  do {
    changed = false;
    syntax::preorder(loop, [&](const Node &n) {
      if (n.kind == NodeKind::Assign && n.kids.size() > 1)
        store(rootOf(*n.kids[0]), *n.kids[1]);
      if (n.kind == NodeKind::Apply && !n.kids.empty())
        written(n);
      return true;
    });
    changed |= mixStates(states);
  } while (changed);
}

// What names the storage that a value lent from `from` may be in: the locals
// and parameters there, and the loans that stand for storage which goes by
// several names. Two loans from a region or an arena are memory of their own.
std::set<const Binding *> Gen::storageLent(Lenders from) {
  std::set<const Binding *> out;
  std::set<const Binding *> seen;
  while (!from.empty()) {
    BindingPtr x = from.back();
    from.pop_back();
    if (!x || x->arena || x->selfLent || !seen.insert(x.get()).second)
      continue;
    // All that a state was given holds its loan.
    if (x->state) {
      if (x->selfLoan)
        out.insert(x->selfLoan.get());
      continue;
    }
    if (x->region) {
      if (x->ofState || (x->shared && !x->fresh))
        out.insert(x.get());
      continue;
    }
    if (!x->kept)
      out.insert(x.get());
    addLenders(from, x->lenders);
    addLenders(from, x->holds);
  }
  return out;
}

// `v`, the value of `n`, was stored in the state `s`, which lends it from now
// on. So it does to each local that views the same storage, whether that shows
// in its value or only in what it is lent from: a call may have returned what
// the state held before, and that be stored there again (#2601).
void Gen::lentByState(const BindingPtr &s, Location l, Value v, const Node &n) {
  if (contract_ || ghost_ || !s || !s->state || !s->selfLoan ||
      !holdsSlice(v.getType()))
    return;
  llvm::SmallVector<Value> mine;
  llvm::SmallVector<mlir::Operation *> made;
  sliceLeaves(l, v, v.getType(), mine, made);
  // A value with one owner holds its slices alone.
  std::set<const Binding *> stored;
  if (sharesSlices(v.getType(), /*sealedOnly=*/true))
    stored = storageLent(storageOf(n));
  for (const auto &scope : scopes_)
    for (const auto &[name, x] : scope) {
      if (!x || x->region || x->state || !x->value || !x->type ||
          !holdsSlices(x->type) || llvm::is_contained(x->lenders, s->selfLoan))
        continue;
      if (!stored.empty() && sharesSlices(x->type, /*sealedOnly=*/true) &&
          mayHold(x->type, v.getType()) && meet(storageLent({x}), stored)) {
        addLenders(x->lenders, {s->selfLoan});
        continue;
      }
      llvm::SmallVector<Value> its;
      sliceLeaves(l, x->value, x->type, its, made);
      if (llvm::any_of(its, [&](Value i) {
            return llvm::any_of(mine, [&](Value m) {
              return storageKey(i).first == storageKey(m).first ||
                     mayBeChosen(i, m);
            });
          }))
        addLenders(x->lenders, {s->selfLoan});
    }
  eraseDeadFields(made);
}

} // namespace pia::irgen
