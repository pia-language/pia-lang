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
  };
  using Walk = access::Walk<MemoryUses>;

  Gen &gen;
  const Node &body;
  const sema::FuncSig &sig;
  std::vector<Kept> &kept;
  // The states in scope whose slots hold slices, and what these are.
  std::vector<std::pair<BindingPtr, Type>> states;
  llvm::DenseMap<mlir::Operation *, unsigned> keptHere;
  llvm::DenseMap<mlir::Operation *, const Node *> returnedHere;
  llvm::DenseMap<mlir::Operation *, std::vector<unsigned>> at;
  std::vector<mlir::Operation *> calls;
  // The uses, by their operands, that a goal shows apart from what a call kept.
  std::set<std::tuple<mlir::Operation *, unsigned, unsigned>> shown;
  bool ok = true;

  MemoryUses(Gen &gen, const Node &body, const sema::FuncSig &sig,
             std::vector<Kept> &kept)
      : gen(gen), body(body), sig(sig), kept(kept) {
    for (Kept &k : kept) {
      keptHere[k.at] = calls.size();
      calls.push_back(callAfter(k.at, k.to));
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
    size_t was = into.any.size() + into.toWrite.size();
    into.any.insert(from.any.begin(), from.any.end());
    into.toWrite.insert(from.toWrite.begin(), from.toWrite.end());
    return was != into.any.size() + into.toWrite.size();
  }
  void nextRound(State &s) {
    for (Calls *calls : {&s.any, &s.toWrite}) {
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

  void step(mlir::Operation *op, Walk &walk, bool report) {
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
          walk.state(r.memory).any.insert({k, false});
        }
      // What a record lends to be read is only read, whatever the parameter
      // is.
      if (kept[k].lent)
        for (const access::Path &path :
             writable(v.getType(), mlir::isa<SliceType>(v.getType())))
          for (const access::Reach &r : walk.reach(v, path))
            walk.state(r.memory).toWrite.insert({k, false});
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
                   "' without 'program' if the call does not keep it"));
  }
};

// Follows memory through the function just generated: what a call may have kept
// is not used, or not written, after it, and what outlives the function is
// lent to be written in one place only. `result` is what it returns, and
// `apart` says that what it leaves in states is checked.
bool Gen::checkMemory(const Node &body, mlir::func::FuncOp fn,
                      const sema::FuncSig &sig, Value result, bool apart) {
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
    if (!keeps || keeps->kept || !k.by.empty())
      kept.push_back(std::move(k));
    else
      k.at.erase();
  }
  MemoryUses uses(*this, body, sig, kept);
  apart &= !uses.states.empty();
  MemoryUses::Walk walk(uses);
  if (!kept.empty() || apart)
    walk.run(fn.getBody());
  // What the function returns is used by its caller, which may be given it
  // before a `defer` stores something.
  if (!kept.empty() && result && sig.result && holdsSlice(sig.result)) {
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
  for (Kept &k : kept)
    k.at.erase();
  for (auto &[here, n] : std::exchange(returned_, {}))
    here.erase();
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
  // What a call may have taken from each state shares this loan.
  std::map<const Binding *, BindingPtr> taken;
  // What `from` is lent by states, `to` is too.
  auto lend = [&](const BindingPtr &to, const BindingPtr &from) {
    if (from->state) {
      give(to, from->selfLoan);
      return;
    }
    Lenders own = from->lenders;
    for (const BindingPtr &x : own)
      if (x->ofState ||
          llvm::any_of(taken, [&](const auto &t) { return t.second == x; }))
        give(to, x);
  };
  // The bindings that `value` names, itself or through what the loop binds: a
  // pattern may bind part of anything the loop names.
  std::function<void(const Node &, std::set<std::string> &, Lenders &)> names =
      [&](const Node &value, std::set<std::string> &seen, Lenders &out) {
        syntax::preorder(value, [&](const Node &n) {
          if (n.kind == NodeKind::Apply && !n.kids.empty() &&
              n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == "len")
            return false;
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
      if (x == to || x->region || !x->type || !mayHold(to->type, x->type))
        continue;
      lend(to, x);
      if (to->state)
        lend(x, to);
    }
  };
  // A call may put what a state holds in a record that it writes, which then
  // shares with what was read from that state (shareTaken).
  auto written = [&](const Node &call) {
    const Node *f = call.kids[0].get();
    if (f->kind == NodeKind::Instantiate && !f->kids.empty())
      f = f->kids[0].get();
    if (f->kind != NodeKind::Name)
      return;
    for (const sema::FuncSig *sig : overloadSet(f->text))
      for (size_t i = 0; i < sig->params.size() && i + 1 < call.kids.size();
           ++i) {
        if (!writes(sig->params[i]) || sig->params[i].spec)
          continue;
        BindingPtr b;
        bool element = false;
        Type t = placeType(*call.kids[i + 1], b, element);
        if (!b || b->state || b->region || !b->type || !mayFill(t))
          continue;
        for (const BindingPtr &s : states)
          if (mayHold(t ? t : b->type, s->type)) {
            BindingPtr &loan = taken[s.get()];
            if (!loan) {
              loan = std::make_shared<Binding>();
              loan->name = "program";
              loan->region = loan->shared = true;
            }
            give(b, loan);
            for (const auto &scope : scopes_)
              for (const auto &[name, x] : scope)
                if (x && llvm::is_contained(x->lenders, s->selfLoan))
                  give(x, loan);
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

// `v`, stored in the state `s`, is lent by it from now on, and so is each
// local that views the same storage.
void Gen::lentByState(const BindingPtr &s, Location l, Value v) {
  if (contract_ || ghost_ || !s || !s->state || !s->selfLoan ||
      !holdsSlice(v.getType()))
    return;
  llvm::SmallVector<Value> mine;
  llvm::SmallVector<mlir::Operation *> made;
  sliceLeaves(l, v, v.getType(), mine, made);
  for (const auto &scope : scopes_)
    for (const auto &[name, x] : scope) {
      if (!x || x->region || x->state || !x->value || !x->type ||
          !holdsSlices(x->type))
        continue;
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
