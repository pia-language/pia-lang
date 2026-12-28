// Gen's methods that keep apart the cells that tasks running side by side
// were lent (#76).
//
// A task that is lent `xs.[a .. b]` reads or writes those cells whenever it
// runs, which is any time until whoever holds it has consumed it: `join`,
// `close`, `run`. Until then nobody else may write them, nor read them if
// the task writes them. Who holds it is a value of a `@concurrent` type, so
// once a function's body is made, its ops say where that value goes, and how
// long the loan lives.
#include "irgen/Gen.h"

#include "mlir/Interfaces/SideEffectInterfaces.h"
#include "mlir/Transforms/RegionUtils.h"

namespace pia::irgen {

namespace {

// The attribute of an op that code of a body made, and not a contract.
constexpr llvm::StringLiteral kReaches = "pia.reaches";

// Whether `p` may run after `q` in one pass through the loops around both.
bool runsAfter(mlir::Operation *p, mlir::Operation *q) {
  if (p == q)
    return false;
  if (q->isProperAncestor(p))
    return true;
  if (p->isProperAncestor(q))
    return false;
  mlir::Region *common = p->getParentRegion();
  while (common && !common->isAncestor(q->getParentRegion()))
    common = common->getParentRegion();
  if (!common)
    return false;
  mlir::Operation *a = common->findAncestorOpInRegion(*p);
  mlir::Operation *b = common->findAncestorOpInRegion(*q);
  if (a != b)
    return a->getBlock() == b->getBlock() ? b->isBeforeInBlock(a) : true;
  // Two regions of one op: the branches of an `if`, or a `while`'s
  // condition and its body.
  mlir::Region *x = nullptr, *y = nullptr;
  for (mlir::Region &r : a->getRegions()) {
    if (r.isAncestor(p->getParentRegion()))
      x = &r;
    if (r.isAncestor(q->getParentRegion()))
      y = &r;
  }
  return mlir::isa<mlir::scf::WhileOp>(a) &&
         y->getRegionNumber() < x->getRegionNumber();
}

bool isLoop(mlir::Operation *op) {
  return mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(op);
}

// The loops around `op`, outermost first.
llvm::SmallVector<mlir::Operation *> loopsAround(mlir::Operation *op) {
  llvm::SmallVector<mlir::Operation *> out;
  for (mlir::Operation *p = op->getParentOp(); p; p = p->getParentOp())
    if (isLoop(p))
      out.push_back(p);
  std::reverse(out.begin(), out.end());
  return out;
}

// Whether `v` is there when `p` runs.
bool isThere(Value v, mlir::Operation *p) {
  if (auto a = mlir::dyn_cast<mlir::BlockArgument>(v))
    return a.getOwner()->getParent()->isAncestor(p->getParentRegion());
  mlir::Operation *def = v.getDefiningOp();
  mlir::Operation *at = def->getBlock()->findAncestorOpInBlock(*p);
  return at && at != def && def->isBeforeInBlock(at);
}

// Whether `v` is made anew in each iteration of `loop`.
bool madeIn(Value v, mlir::Operation *loop) {
  return loop->isAncestor(v.getParentRegion()->getParentOp());
}

// Whether code uses a value where `use` does. What a proof forgets or claims
// of a handle may name it after it was consumed, as may the reads of its
// fields that only a proof uses.
bool isCode(const mlir::OpOperand &use, unsigned depth = 0) {
  mlir::Operation *op = use.getOwner();
  if (op->hasAttr("pia.in_contract") ||
      mlir::isa<contract::ContractDialect>(op->getDialect()))
    return false;
  if (depth > 8 || op->getNumRegions() || !mlir::isPure(op) ||
      op->hasTrait<mlir::OpTrait::IsTerminator>())
    return true;
  return llvm::any_of(op->getResults(), [&](Value r) {
    return llvm::any_of(r.getUses(), [&](const mlir::OpOperand &u) {
      return isCode(u, depth + 1);
    });
  });
}

} // namespace

// Marks an op that reaches a buffer as code, where a task may run beside it.
void Gen::noteTaskAccess(mlir::Operation *op) {
  if (!contract_ && !ghost_ &&
      !(concurrent_.empty() && concurrentGenerics_.empty()))
    op->setAttr(kReaches, b_.getUnitAttr());
}

// The values that hold, through any number of calls, records, branches and
// loops, a task that one of `held` does.
void Gen::whoHolds(mlir::Region &in, llvm::SetVector<Value> &held) {
  auto holds = [&](Value v) { return isConcurrent(v.getType()); };
  auto add = [&](Value v) {
    if (holds(v))
      held.insert(v);
  };
  // It grows as it is walked.
  // NOLINTNEXTLINE(modernize-loop-convert)
  for (size_t i = 0; i < held.size(); ++i) {
    const Value v = held[i];
    // An array's slices are views of its storage.
    if (auto s = v.getDefiningOp<SliceOp>())
      add(s.getBuffer());
    for (mlir::OpOperand &use : v.getUses()) {
      mlir::Operation *op = use.getOwner();
      const unsigned n = use.getOperandNumber();
      if (auto st = mlir::dyn_cast<StoreOp>(op)) {
        add(st.getBuffer());
      } else if (auto cp = mlir::dyn_cast<CopyOp>(op)) {
        add(cp.getDst());
      } else if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(op)) {
        if (n >= loop.getNumControlOperands()) {
          const unsigned k = n - loop.getNumControlOperands();
          add(loop.getRegionIterArg(k));
          add(loop.getResult(k));
        }
      } else if (auto yield = mlir::dyn_cast<mlir::scf::YieldOp>(op)) {
        mlir::Operation *to = yield->getParentOp();
        if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(to)) {
          add(loop.getRegionIterArg(n));
          add(loop.getResult(n));
        } else if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(to)) {
          add(loop.getBeforeArguments()[n]);
        } else {
          add(to->getResult(n));
        }
      } else if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(op)) {
        add(loop.getBeforeArguments()[n]);
      } else if (auto cond = mlir::dyn_cast<mlir::scf::ConditionOp>(op)) {
        if (n > 0) {
          auto loop = mlir::cast<mlir::scf::WhileOp>(cond->getParentOp());
          add(loop.getAfterArguments()[n - 1]);
          add(loop.getResult(n - 1));
        }
      } else {
        for (Value r : op->getResults())
          add(r);
      }
    }
  }
}

// Whether what one of `held` holds is still to be consumed when `p` runs.
bool Gen::stillHeld(const llvm::SetVector<Value> &held, mlir::Operation *p) {
  return llvm::any_of(held, [&](Value v) {
    return llvm::any_of(v.getUses(), [&](mlir::OpOperand &use) {
      mlir::Operation *u = use.getOwner();
      if (!isCode(use))
        return false;
      if (u == p || runsAfter(u, p))
        return true;
      return llvm::any_of(loopsAround(p), [&](mlir::Operation *loop) {
        return loop->isAncestor(u) && !madeIn(v, loop);
      });
    });
  });
}

// `v` as it is where the builder stands, before `p`, with each value of
// `map` for what it stands for: null where that cannot be said, because `v`
// was read from memory or carried from one iteration to the next.
Value Gen::sayAgain(Value v, mlir::Operation *p,
                    llvm::ArrayRef<mlir::Operation *> varied,
                    mlir::IRMapping &map) {
  if (map.contains(v))
    return map.lookup(v);
  const bool varies = llvm::any_of(
      varied, [&](mlir::Operation *loop) { return madeIn(v, loop); });
  if (!varies && isThere(v, p))
    return v;
  mlir::Operation *op = v.getDefiningOp();
  if (!op || op->getNumRegions() || !mlir::isPure(op))
    return {};
  for (Value x : op->getOperands()) {
    Value y = sayAgain(x, p, varied, map);
    if (!y)
      return {};
    map.map(x, y);
  }
  mlir::Operation *made = b_.clone(*op, map);
  // The iteration that made the loan worked this out, and proved that it
  // fits.
  if (auto mode = made->getAttrOfType<OverflowModeAttr>("overflow");
      !mode || mode.getValue() == OverflowMode::proof)
    if (made->getName().hasTrait<mlir::OpTrait::OneResult>() &&
        mlir::isa<AddOp, SubOp, MulOp, ShlOp, ConvertOp>(made)) {
      made->setAttr("overflow",
                    OverflowModeAttr::get(&ctx_, OverflowMode::wrap));
      exactWrap(made);
    }
  return map.lookup(v);
}

// The cells an op reaches, or a task was lent, of `root`, whose slices are
// `slices`, innermost last.
struct Gen::TaskCells {
  mlir::Operation *op;
  Value buffer;
  Value index; // of a load or a store
  bool write;
  std::string callee;
  Value root;
  llvm::SmallVector<SliceOp> slices;
  std::vector<StorageKey> storage;
  // For a loan: who holds the task.
  llvm::SetVector<Value> held;
};

// The first cell and the one after the last, said again before `p`.
std::optional<std::pair<Value, Value>>
Gen::cellsAt(Location l, const TaskCells &c, mlir::Operation *p,
             llvm::ArrayRef<mlir::Operation *> varied, mlir::IRMapping &map) {
  Type usize = types_.usize();
  auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
  // The slices' bounds goals make these sums exact.
  auto plus = [&](Value x, Value y) -> Value {
    return x ? exactWrap(create<AddOp>(l, usize, x, y, wrap)) : y;
  };
  auto say = [&](Value i) -> Value {
    Value at = sayAgain(i, p, varied, map);
    return at ? create<FromIndexOp>(l, usize, at).getResult() : Value();
  };
  Value from, to;
  for (SliceOp s : c.slices) {
    Value lo = say(s.getLo()), hi = say(s.getHi());
    if (!lo || !hi)
      return std::nullopt;
    to = plus(from, hi);
    from = plus(from, lo);
  }
  if (c.index) {
    Value at = say(c.index);
    if (!at)
      return std::nullopt;
    from = plus(from, at);
    to = {};
  } else if (!from) {
    from = create<FromIndexOp>(l, usize,
                               create<mlir::arith::ConstantIndexOp>(l, 0));
    to = create<FromIndexOp>(l, usize,
                             create<LenOp>(l, b_.getIndexType(), c.root));
  }
  return std::make_pair(from, to);
}

// Asks for the proof that `a` and what `loan` lent are apart. `varied` are
// the loops around the loan that may be in another iteration than the one
// that reaches `a`: any earlier one of `earlier`, and any of the others.
bool Gen::apartFromTask(const Node &n, const TaskCells &a,
                        const TaskCells &loan,
                        llvm::ArrayRef<mlir::Operation *> varied,
                        mlir::Operation *earlier) {
  Location l = a.op->getLoc();
  const std::string name = viewName(a.root);
  const auto line = [&](mlir::Operation *op) -> std::string {
    if (auto at = op->getLoc()->findInstanceOf<mlir::FileLineColLoc>())
      return cat("on line ", at.getLine());
    return "here";
  };
  const std::string does =
      a.callee.empty() ? cat(a.write ? "writes" : "reads", " '", name, "'")
                       : cat("passes cells of '", name, "' to '",
                             llvm::StringRef(a.callee)
                                 .split("'task")
                                 .first.split('[')
                                 .first.str(),
                             "'");
  const std::string theirs =
      cat(loan.write ? "writes" : "reads", " the cells of '", name,
          "' it was lent ", line(loan.op));
  if (a.op != loan.op && loan.slices.empty()) {
    failAt(n, l,
           cat("this ", does, " while a task that ", theirs,
               " may still run, and it was lent all of '", name,
               "': wait for the task first, or lend it only the cells it "
               "needs, as in '",
               name, ".[a .. b]'"));
    return false;
  }
  b_.setInsertionPoint(a.op);
  mlir::IRMapping none, map;
  auto mine = cellsAt(l, a, a.op, {}, none);
  Value when;
  auto both = [&](Value c) {
    when = when ? create<mlir::arith::AndIOp>(l, when, c).getResult() : c;
  };
  bool said = mine.has_value();
  for (mlir::Operation *op : varied) {
    auto loop = mlir::dyn_cast<mlir::scf::ForOp>(op);
    if (!loop)
      continue; // what does not change in it can still be said
    Value lo = sayAgain(loop.getLowerBound(), a.op, varied, map);
    Value hi = op == earlier
                   ? loop.getInductionVar()
                   : sayAgain(loop.getUpperBound(), a.op, varied, map);
    Value step = sayAgain(loop.getStep(), a.op, varied, map);
    if (!lo || !hi || !step) {
      said = false;
      break;
    }
    // The variable as the source has it, `for i in lo .. hi`.
    Type t = types_.usize();
    for (mlir::Operation *u : loop.getInductionVar().getUsers())
      if (auto as = mlir::dyn_cast<FromIndexOp>(u))
        t = as.getType();
    auto read = [&](Value x) { return create<FromIndexOp>(l, t, x); };
    Value i = create<ArbitraryOp>(l, t);
    Value first = read(lo);
    both(cmp(l, CmpPredicate::le, first, i));
    both(cmp(l, CmpPredicate::lt, i, read(hi)));
    if (!mlir::matchPattern(step, mlir::m_One())) {
      auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
      Value off = create<RemOp>(l, t, create<SubOp>(l, t, i, first, wrap),
                                read(step), wrap);
      both(cmp(l, CmpPredicate::eq, off,
               read(create<mlir::arith::ConstantIndexOp>(l, 0))));
    }
    map.map(loop.getInductionVar(), create<ToIndexOp>(l, b_.getIndexType(), i));
  }
  std::optional<std::pair<Value, Value>> other;
  if (said)
    other = cellsAt(l, loan, a.op, varied, map);
  if (!other) {
    failAt(n, l,
           cat("this ", does, " while a task that ", theirs,
               " may still run, and which cells those are cannot be said "
               "here: lend each task a slice whose ends are worked out from "
               "the loop's variable and values from before the loop"));
    return false;
  }
  auto le = [&](Value x, Value y) { return cmp(l, CmpPredicate::le, x, y); };
  auto either = [&](Value x, Value y) -> Value {
    return create<mlir::arith::OrIOp>(l, x, y);
  };
  auto [from, to] = *mine;
  auto [first, end] = *other;
  Value ok = either(to ? le(to, first) : cmp(l, CmpPredicate::lt, from, first),
                    le(end, from));
  ok = either(ok, le(end, first));
  if (to)
    ok = either(ok, le(to, from));
  if (when)
    ok = implies(l, when, ok);
  auto o = create<contract::ObligationOp>(
      l, contract::ObligationKind::requires_, ok);
  o->setAttr("pia.cells", b_.getUnitAttr());
  o->setAttr(
      "pia.claim",
      b_.getStringAttr(a.op == loan.op
                           ? cat("each task this loop makes is lent cells of '",
                                 name, "' that no other is")
                           : cat("this ", does, " apart from the task that ",
                                 theirs, ", which may still run")));
  return true;
}

// Keeps the cells that `in`, a function's body, reaches apart from those of
// each task that may run beside it.
bool Gen::checkTaskCells(const Node &n, mlir::Region &in) {
  if (concurrent_.empty() && concurrentGenerics_.empty())
    return true;
  std::vector<mlir::Operation *> code;
  in.walk([&](mlir::Operation *op) {
    if (op->removeAttr(kReaches) && !op->hasAttr("pia.in_contract"))
      code.push_back(op);
  });
  // The calls that make a task out of what they are lent.
  auto lends = [&](const sema::FuncSig *sig, size_t i) {
    if (!sig || i >= sig->params.size())
      return true;
    const sema::Param &p = sig->params[i];
    auto shares = [&](const std::vector<std::string> &regions) {
      return llvm::any_of(p.regions, [&](const std::string &r) {
        return llvm::is_contained(regions, r);
      });
    };
    if (isConcurrent(sig->result) &&
        (sig->resultLender == p.name ||
         llvm::is_contained(sig->moreLenders, p.name) ||
         shares(sig->resultRegions)))
      return true;
    return llvm::any_of(sig->params, [&](const sema::Param &q) {
      return isConcurrent(q.type) && (q.lender == p.name || shares(q.regions));
    });
  };
  if (llvm::none_of(code, [&](mlir::Operation *op) {
        return llvm::any_of(op->getResultTypes(),
                            [&](Type t) { return isConcurrent(t); });
      }))
    return true;

  llvm::SaveAndRestore<bool> ghost(ghost_, true);
  OpBuilder::InsertionGuard guard(b_);
  llvm::SmallVector<mlir::Operation *> leaves;
  std::vector<TaskCells> all;
  std::vector<std::unique_ptr<TaskCells>> loans;
  for (mlir::Operation *op : code) {
    auto place = [&](Value buffer, Value index, bool write,
                     std::string callee) {
      TaskCells c{op,      buffer, index, write, std::move(callee),
                  Value(), {},     {},    {}};
      if (isSpecState(buffer))
        return TaskCells{};
      std::set<void *> seen;
      collectStorage(buffer, in, c.storage, seen);
      c.root = fieldSource(buffer);
      while (auto s = c.root.getDefiningOp<SliceOp>()) {
        c.slices.insert(c.slices.begin(), s);
        c.root = fieldSource(s.getBuffer());
      }
      return c;
    };
    auto add = [&](TaskCells c) {
      if (c.op)
        all.push_back(std::move(c));
    };
    if (auto ld = mlir::dyn_cast<LoadOp>(op)) {
      add(place(ld.getBuffer(), ld.getIndex(), false, ""));
    } else if (auto st = mlir::dyn_cast<StoreOp>(op)) {
      add(place(st.getBuffer(), st.getIndex(), true, ""));
    } else if (auto cp = mlir::dyn_cast<CopyOp>(op)) {
      add(place(cp.getSrc(), Value(), false, ""));
      add(place(cp.getDst(), Value(), true, ""));
    } else {
      auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
      std::string name = call ? call.getCallee().str() : "a function";
      auto it = call ? sigs_.find(name) : sigs_.end();
      const sema::FuncSig *sig = it == sigs_.end() ? nullptr : &it->second;
      const bool makes = llvm::any_of(op->getResultTypes(),
                                      [&](Type t) { return isConcurrent(t); });
      for (auto [i, x] : llvm::enumerate(op->getOperands())) {
        const bool known = sig && i < sig->params.size();
        // What a task holds it was lent already.
        if (!holdsStorage(x.getType()) || isConcurrent(x.getType()) ||
            (known && (sig->params[i].spec || sig->params[i].isStatic)))
          continue;
        b_.setInsertionPoint(op);
        llvm::SmallVector<Value> parts;
        storageLeaves(op->getLoc(), x, parts, leaves);
        for (Value part : parts) {
          TaskCells c =
              place(part, Value(), !known || mayWriteThrough(sig->params[i]),
                    sig && sig->item ? sig->item->text : name);
          if (!c.op)
            continue;
          if (makes && lends(sig, i)) {
            for (Value r : op->getResults())
              if (isConcurrent(r.getType()))
                c.held.insert(r);
            whoHolds(in, c.held);
            loans.push_back(std::make_unique<TaskCells>(c));
          }
          add(std::move(c));
        }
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
  auto meet = [&](const TaskCells &a, const TaskCells &b) {
    SpreadAccess x{}, y{};
    x.storage = a.storage;
    x.index = a.index;
    y.storage = b.storage;
    y.index = b.index;
    return mayMeet(x, y, lent);
  };
  bool ok = true;
  for (const std::unique_ptr<TaskCells> &loan : loans) {
    const llvm::SmallVector<mlir::Operation *> around = loopsAround(loan->op);
    for (const TaskCells &a : all) {
      if (!ok)
        break;
      if ((!a.write && !loan->write) || !meet(a, *loan))
        continue;
      const bool same = sameView(a.root, loan->root);
      auto ask = [&](llvm::ArrayRef<mlir::Operation *> varied,
                     mlir::Operation *earlier) {
        if (same)
          return apartFromTask(n, a, *loan, varied, earlier);
        failAt(n, a.op->getLoc(),
               cat("this reaches storage that a task may be ",
                   loan->write ? "writing" : "reading",
                   " in a way that does not say which of its cells: index "
                   "the buffer itself, or a slice of it, or wait for the "
                   "task first"));
        return false;
      };
      // The loops around the loan that are not around `a` have ended, or
      // are at any iteration.
      llvm::SmallVector<mlir::Operation *> own, shared;
      for (mlir::Operation *loop : around)
        (loop->isAncestor(a.op) ? shared : own).push_back(loop);
      if (runsAfter(a.op, loan->op) && stillHeld(loan->held, a.op))
        ok = ask(own, nullptr);
      // What an earlier iteration of a loop around both was lent, if that
      // task outlives the iteration.
      for (size_t k = 0; ok && k < shared.size(); ++k) {
        mlir::Operation *loop = shared[k];
        llvm::SetVector<Value> kept;
        for (Value v : loan->held) {
          auto arg = mlir::dyn_cast<mlir::BlockArgument>(v);
          if ((arg && arg.getOwner()->getParentOp() == loop) ||
              (!madeIn(v, loop) && isThere(v, loop)))
            kept.insert(v);
        }
        if (kept.empty())
          continue;
        whoHolds(in, kept);
        if (!stillHeld(kept, a.op))
          continue;
        llvm::SmallVector<mlir::Operation *> varied(
            llvm::ArrayRef(around).drop_front(k));
        ok = ask(varied, loop);
      }
    }
  }
  for (mlir::Operation *f : llvm::reverse(leaves))
    if (f->use_empty())
      f->erase();
  return ok;
}

} // namespace pia::irgen
