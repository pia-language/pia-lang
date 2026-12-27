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

// The slices in `v`, a `t`, that a copy of it would share: a value with one
// owner answers for its own, since what is borrowed from it may not be kept in
// a state, or given to a parameter in the region `program`.
void Gen::sharedLeaves(Location l, Value v, Type t,
                       llvm::SmallVectorImpl<Value> &out,
                       llvm::SmallVectorImpl<mlir::Operation *> &made) {
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt) {
    sliceLeaves(l, v, t, out, made);
    return;
  }
  if (hasOneOwner(rt) || !holdsSlice(rt))
    return;
  for (auto [i, name] : llvm::enumerate(rt.getFieldNames())) {
    Type ft = rt.getFieldTypes()[i];
    if (rt.isSpecField(i) || !holdsSlice(ft))
      continue;
    auto f = create<FieldOp>(l, ft, v, name);
    made.push_back(f);
    sharedLeaves(l, f.getResult(), ft, out, made);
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

// How control goes from `call` to `op`: not at all, or on, or only round a
// loop that both are in, which is returned.
static bool follows(mlir::Operation *call, mlir::Operation *op,
                    mlir::Operation *&round) {
  round = nullptr;
  for (mlir::Operation *a = call; a; a = a->getParentOp()) {
    if (mlir::Operation *b =
            a->getBlock() ? a->getBlock()->findAncestorOpInBlock(*op) : nullptr;
        b && a != b && a->isBeforeInBlock(b)) {
      round = nullptr;
      return true;
    }
    mlir::Operation *up = a->getParentOp();
    if (!round && up && up->isProperAncestor(op) &&
        mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(up))
      round = up;
    if (!up || mlir::isa<mlir::func::FuncOp>(up))
      break;
  }
  return round != nullptr;
}

// Whether `v` is carried into an iteration of `loop` from the one before, or
// was made outside it, and not made anew in each.
bool Gen::lastsRound(Value v, mlir::Operation *loop) {
  std::vector<StorageKey> keys;
  storageKeys(v, {}, keys);
  return llvm::any_of(keys, [&](const StorageKey &k) {
    if (mlir::isa<mlir::BlockArgument>(k.first))
      return true;
    mlir::Operation *op = k.first.getDefiningOp();
    if (!loop->isProperAncestor(op) || mlir::isa<LoadOp>(op))
      return true;
    auto from = borrowedFrom_.find(k.first);
    return from != borrowedFrom_.end() &&
           llvm::any_of(from->second,
                        [&](Value x) { return lastsRound(x, loop); });
  });
}

// Where the slice `v` came from when `loop` comes round again: what the body
// left in the local that it is read from, and not what that held at first.
void Gen::placesNextRound(Value v, mlir::Operation *loop,
                          std::vector<StorageKey> &out) {
  std::vector<llvm::StringRef> path;
  Value base = v;
  while (auto f = base.getDefiningOp<FieldOp>()) {
    path.insert(path.begin(), f.getField());
    base = f->getOperand(0);
  }
  auto arg = mlir::dyn_cast<mlir::BlockArgument>(base);
  auto each = mlir::dyn_cast<mlir::scf::ForOp>(loop);
  if (!arg || !each || arg.getOwner() != each.getBody() ||
      arg.getArgNumber() == 0) {
    placesOf(v, {}, out);
    return;
  }
  placesOf(each.getBody()->getTerminator()->getOperand(arg.getArgNumber() - 1),
           path, out);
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

// Whether `call` kept only a part of a buffer, and `op`, which comes after it,
// uses a part of that buffer through its operand `i`: then a goal at `op` says
// that they share no element (#2100). Not where a loop brings `op` round after
// a call of an earlier iteration, which kept another part.
bool Gen::keptPartApart(const Kept &k, mlir::Operation *call,
                        mlir::Operation *op, unsigned i) {
  Value kept = mlir::UnrealizedConversionCastOp(k.at).getOperand(0);
  Value used = op->getOperand(i);
  // Whole, it leaves nothing to use.
  if (!kept.getDefiningOp<SliceOp>() || !mlir::isa<SliceType>(used.getType()) ||
      op == call || !call->getBlock()->findAncestorOpInBlock(*op))
    return false;
  Value a = bufferOf(kept), b = bufferOf(used);
  if (!a || !b || !sameStorage(a, b))
    return false;
  for (mlir::Operation *p = call->getParentOp();
       p && !mlir::isa<mlir::func::FuncOp>(p); p = p->getParentOp())
    if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(p) &&
        (lastsRound(kept, p) || lastsRound(used, p)))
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

bool Gen::checkKeptUses(const Node &body, mlir::func::FuncOp fn,
                        const sema::FuncSig &sig, Value result) {
  std::vector<Kept> kept = std::exchange(kept_, {});
  bool ok = true;
  auto leavesOf = [&](Value v, bool writable) {
    llvm::SmallVector<mlir::Operation *> made;
    llvm::SmallVector<Value> leaves;
    if (writable)
      writableLeaves(v.getLoc(), v, v.getType(),
                     mlir::isa<SliceType>(v.getType()), leaves, made);
    else
      sharedLeaves(v.getLoc(), v, v.getType(), leaves, made);
    std::vector<std::pair<Value, std::vector<StorageKey>>> out;
    for (Value x : leaves) {
      out.emplace_back(x, std::vector<StorageKey>());
      placesOf(x, {}, out.back().second);
    }
    eraseDeadFields(made);
    return out;
  };
  for (Kept &k : kept) {
    if (!ok)
      break;
    mlir::Operation *call = callAfter(k.at);
    // What a record lends to be read is only read, whatever the parameter is.
    std::vector<StorageKey> mine, writable;
    for (auto &[v, places] : leavesOf(k.at.getOperand(0), false))
      llvm::append_range(mine, places);
    if (k.lent)
      for (auto &[v, places] : leavesOf(k.at.getOperand(0), true))
        llvm::append_range(writable, places);
    // What the call returned is its caller's: it answers for what a state
    // holds of that.
    llvm::SaveAndRestore<mlir::Operation *> from(notThrough_, call);
    auto meets = [&](const std::vector<StorageKey> &a,
                     const std::vector<StorageKey> &b) {
      return llvm::any_of(a, [&](const StorageKey &x) {
        return llvm::any_of(b, [&](const StorageKey &y) {
          size_t m = std::min(x.second.size(), y.second.size());
          return x.first == y.first &&
                 std::equal(x.second.begin(), x.second.begin() + m,
                            y.second.begin());
        });
      });
    };
    auto refuse = [&](Location l, bool lent) {
      failAt(body, l,
             cat("this was lent to '", k.param,
                 "', which borrows from 'program', so that call may have kept "
                 "it, and a later one may lend it again: ",
                 lent ? "it was lent to be written, so it cannot be used after"
                      : "it cannot be written after",
                 " the call; declare '", k.param,
                 "' without 'program' if the call does not keep it"));
      ok = false;
    };
    auto test = [&](Value v, Location l, mlir::Operation *round, bool uses,
                    bool writes, llvm::function_ref<bool()> apart = {}) {
      if (!ok || !holdsSlice(v.getType()))
        return;
      for (bool lent : {true, false})
        if (ok && (lent ? uses && !writable.empty() : writes))
          for (auto &[x, places] : leavesOf(v, /*writable=*/false))
            if (ok && meets(places, lent ? writable : mine)) {
              std::vector<StorageKey> next;
              if (round)
                placesNextRound(x, round, next);
              if (round && (!lastsRound(x, round) ||
                            !meets(next, lent ? writable : mine)))
                continue;
              if (!round && apart && apart())
                return;
              refuse(l, lent);
            }
    };
    // Gathered first: a goal adds operations.
    std::vector<mlir::Operation *> ops;
    fn.walk([&](mlir::Operation *op) { ops.push_back(op); });
    for (mlir::Operation *op : ops) {
      mlir::Operation *round = nullptr;
      if (!ok || op->getNumOperands() == 0 || !follows(call, op, round))
        continue;
      for (auto [i, v] : llvm::enumerate(op->getOperands())) {
        if (!holdsSlice(v.getType()) && !mlir::isa<SliceType>(v.getType()))
          continue;
        bool uses = usesKept(op, i, true);
        if (uses)
          test(v, op->getLoc(), round, true, usesKept(op, i, false),
               [&, at = i] { return keptPartApart(k, call, op, at); });
      }
    }
    // What the function returns is used by its caller, which may write what a
    // field lends it to.
    auto returned = [&](Value v) {
      for (auto &[x, places] : leavesOf(v, /*writable=*/true))
        if (ok && meets(places, mine))
          refuse(loc(body), false);
    };
    if (ok && result && sig.result && holdsSlice(sig.result)) {
      bool lent = sema::hasModifier(sig.lentModifiers, "mutable") ||
                  sema::hasModifier(sig.lentModifiers, "out");
      test(result, loc(body), nullptr, true, lent);
      if (!mlir::isa<SliceType>(sig.result))
        returned(result);
    }
    // And so is what it leaves in a parameter.
    for (const sema::Param &p : sig.params) {
      BindingPtr b =
          p.spec || p.isStatic || !writes(p) ? nullptr : lookup(p.name);
      if (!ok || !b || !b->value || !b->type || !holdsSlice(b->type))
        continue;
      test(b->value, loc(body), nullptr, true, false);
      returned(b->value);
    }
  }
  for (Kept &k : kept)
    k.at.erase();
  return ok;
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
