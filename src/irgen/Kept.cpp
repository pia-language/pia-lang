// Gen's methods for memory a module state may keep (#2085). A parameter that
// borrows from `program` may be kept in a state for good, and any later call
// may lend it again: so what a call was lent to write is not used after it,
// and what it was lent to read is not written.
#include "irgen/Gen.h"

namespace pia::irgen {

// Whether what `v` holds, given to `param`, is kept: checked against the uses
// after the call once the function is generated (checkKeptUses).
void Gen::noteKept(const Node &a, Value v, llvm::StringRef param, bool lent) {
  if (!holdsSlice(v.getType()))
    return;
  auto here =
      create<mlir::UnrealizedConversionCastOp>(loc(a), b_.getIndexType(), v);
  kept_.push_back({here, param.str(), lent});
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

// The call that `here`, made as its argument was, marks.
static mlir::Operation *callAfter(mlir::UnrealizedConversionCastOp here) {
  Value v = here.getOperand(0);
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

// Which calls may have kept each piece of memory (access::Walk).
struct Gen::KeptUses {
  // A call, by its place in `kept`, and whether a loop came round since: it
  // may then have kept another part of the memory too.
  using Calls = std::set<std::pair<unsigned, bool>>;
  struct State {
    Calls any;     // each of them
    Calls toWrite; // those it was lent to be written by
  };
  using Walk = access::Walk<KeptUses>;

  Gen &gen;
  const Node &body;
  std::vector<Kept> &kept;
  llvm::DenseMap<mlir::Operation *, std::vector<unsigned>> at;
  std::vector<mlir::Operation *> calls;
  // The uses, by their operands, that a goal shows apart from what a call kept.
  std::set<std::tuple<mlir::Operation *, unsigned, unsigned>> shown;
  bool ok = true;

  KeptUses(Gen &gen, const Node &body, std::vector<Kept> &kept)
      : gen(gen), body(body), kept(kept) {
    for (Kept &k : kept) {
      calls.push_back(callAfter(k.at));
      at[calls.back()].push_back(calls.size() - 1);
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
  Value castSource(Value v) const { return Gen::castSource(v); }
  bool isSlot(Value v) const { return gen.stateAt(v) != nullptr; }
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

  void step(mlir::Operation *op, Walk &walk, bool report) {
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
        for (const access::Reach &r : walk.reach(v, path))
          walk.state(r.memory).any.insert({k, false});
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
          if (apart.contains(k))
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
      if (Calls by = keptBy(walk, v, path, /*toWrite=*/false); !by.empty())
        refuse(gen.loc(body), kept[by.begin()->first], false);
  }

  void refuse(Location l, const Kept &k, bool lent) {
    if (!std::exchange(ok, false))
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

bool Gen::checkKeptUses(const Node &body, mlir::func::FuncOp fn,
                        const sema::FuncSig &sig, Value result) {
  std::vector<Kept> kept = std::exchange(kept_, {});
  if (kept.empty())
    return true;
  KeptUses uses(*this, body, kept);
  KeptUses::Walk walk(uses);
  walk.run(fn.getBody());
  // What the function returns is used by its caller.
  if (result && sig.result && holdsSlice(sig.result)) {
    bool lent = sema::hasModifier(sig.lentModifiers, "mutable") ||
                sema::hasModifier(sig.lentModifiers, "out");
    uses.test(walk, result, loc(body), true, lent);
    if (!mlir::isa<SliceType>(sig.result))
      uses.returned(walk, result);
  }
  // And so is what it leaves in a parameter.
  for (const sema::Param &p : sig.params) {
    BindingPtr b =
        p.spec || p.isStatic || !writes(p) ? nullptr : lookup(p.name);
    if (!b || !b->value || !b->type || !holdsSlice(b->type))
      continue;
    uses.test(walk, b->value, loc(body), true, false);
    uses.returned(walk, b->value);
  }
  for (Kept &k : kept)
    k.at.erase();
  return uses.ok;
}

// A call that may write the state `s` may return what it held, and so what
// this function read from it or stored there: a write through either is seen
// by the other. `result` is what the call lends, if it does.
void Gen::shareTaken(const sema::FuncSig &sig,
                     const std::vector<const Node *> &args, Lenders &result) {
  if (!sig.result || lendsFresh(sig) ||
      !sharesSlices(sig.result, /*sealedOnly=*/false))
    return;
  for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i) {
    BindingPtr s = args[i] ? rootOf(*args[i]) : nullptr;
    if (!s || !s->state || !s->selfLoan || !mayView(sig.result, s->type))
      continue;
    BindingPtr loan;
    for (const auto &scope : scopes_)
      for (const auto &[name, x] : scope)
        if (x && x != s && !x->region && !x->state && x->type &&
            holdsSlices(x->type) &&
            llvm::is_contained(x->lenders, s->selfLoan)) {
          if (!loan) {
            loan = std::make_shared<Binding>();
            loan->name = s->name;
            loan->region = loan->shared = true;
          }
          addLenders(x->lenders, {loan});
        }
    if (loan)
      addLenders(result, {loan});
  }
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
