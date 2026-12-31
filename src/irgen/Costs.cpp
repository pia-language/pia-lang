// Gen's methods for cost bounds and stack use (ADR 0062).
#include "irgen/Gen.h"

namespace pia::irgen {

Value Gen::counterConst(Location l, uint64_t v) {
  return create<ConstantOp>(
      l, counterType(),
      b_.getIntegerAttr(b_.getIntegerType(kWidth), llvm::APInt(kWidth, v)));
}

// An op IRGen makes in `wrap` mode, so that it raises no goal, where
// other facts or goals keep it from wrapping, such as `hi - lo` under
// `lo <= hi`. The verifier reads it exactly, which those facts make the
// same value and which is cheaper than reducing it (#1235).
Value Gen::exactWrap(mlir::Operation *op) {
  op->setAttr("pia.exact", b_.getUnitAttr());
  return op->getResult(0);
}

// `spent + k`, saturating at 2^64 - 1, which no run reaches: a bound
// below that is exact, and the add raises no goal.
// Marked so that the verifier reads it as a sum of two counts, which
// cannot go below 0, with no test for it in every cost goal, and as
// the `sadd` bounds are written with where the module imports it and the
// function never reads `spent` (`pia.cost_sadd`, costSadd_). There 0 plus
// k is k, so a first charge is the callee's term itself, as a bound
// writes it (#1441); but not a callee's constant that resolveCosts fills
// in later.
Value Gen::addCost(Location l, Value spent, Value k) {
  if (costSadd_)
    if (auto c = spent.getDefiningOp<ConstantOp>())
      if (c.getValue() == 0 && !c->hasAttr("pia.cost_of"))
        return k;
  auto add =
      create<AddOp>(l, counterType(), spent, k,
                    OverflowModeAttr::get(&ctx_, OverflowMode::saturate));
  add->setAttr("pia.cost_add", b_.getUnitAttr());
  if (costSadd_)
    add->setAttr("pia.cost_sadd", b_.getUnitAttr());
  return add;
}

const Node *Gen::costClause(const sema::FuncSig &sig, llvm::StringRef counter) {
  const Node *item = sig.item;
  if (!item || item->kids.size() < 3 ||
      item->kids[2]->kind != NodeKind::Contracts)
    return nullptr;
  for (const syntax::NodePtr &c : item->kids[2]->kids)
    if (c->kind == NodeKind::Costs && c->text == counter)
      return c.get();
  return nullptr;
}

bool Gen::hasMeasure(const sema::FuncSig &sig) {
  const Node *item = sig.item;
  if (!item || item->kids.size() < 3)
    return false;
  for (const syntax::NodePtr &c : item->kids[2]->kids)
    if (c->kind == NodeKind::Decreases)
      return true;
  return false;
}

// A cost bound: a machine integer, converted to the counter's type, or
// an `int`. Its arithmetic happens at its own types, as in any contract,
// so `n * m` on u16 values keeps the encoding at 68 bits.
R Gen::genBound(const Node &e, llvm::StringRef counter) {
  std::string savedCounter = std::exchange(costCounter_, counter.str());
  R v = genContractExpr(e, isLiteral(e) ? counterType() : Type());
  costCounter_ = std::move(savedCounter);
  if (!v)
    return v;
  if (mlir::isa<UnboundedIntType>(v->type))
    return v;
  if (!mlir::isa<IntType>(v->type))
    return fail(e,
                cat("a cost bound is an integer, found ", typeName(v->type)));
  return coerce(*v, counterType(), e);
}

// `costs c <= e`: a counter, its bound at entry and `spent c`, 0 here.
bool Gen::genCostClauses(const Node &contracts, bool ghost) {
  for (const syntax::NodePtr &c : contracts.kids) {
    if (c->kind != NodeKind::Costs)
      continue;
    if (ghost) {
      fail(*c, "a spec function or a lemma never runs, so it has no "
               "cost; a cost clause belongs on code");
      return false;
    }
    if (!isCounter(c->text)) {
      fail(*c, cat("'", c->text,
                   "' is not a counter: a cost clause counts "
                   "'iterations', 'calls', or the calls of a function of "
                   "this module, a function parameter or a concept's "
                   "requirement (ADR 0062)"));
      return false;
    }
    for (const Counter &k : costs_)
      if (k.name == c->text) {
        fail(*c, cat("a second cost clause on ", c->text,
                     "; a function has one bound per counter"));
        return false;
      }
    // Without `old`, the bound is read at entry, so a body that writes
    // a parameter cannot move it. With `old`, it is read at the return.
    bool atExit = mentions(*c->kids[0], "old");
    if (atExit && !oldReadsNoBuffer(*c->kids[0])) {
      fail(*c->kids[0], "a cost bound reads 'old' of a buffer's element; "
                        "a caller adds the bound after the call, when the "
                        "buffer holds its new elements, so bound by "
                        "lengths and fields instead");
      return false;
    }
    bool peak = isStackCounter(c->text);
    if (peak && atExit) {
      fail(*c->kids[0], "a stack bound is about the deepest point of the "
                        "run, not its end, so it reads the parameters at "
                        "entry and takes no 'old' (ADR 0119)");
      return false;
    }
    std::optional<uint64_t> proved;
    if (peak && isLiteral(*c->kids[0]))
      if (auto it = sigs_.find(costSymbol_); it != sigs_.end())
        proved = provedStack(it->second);
    if (peak && isLiteral(*c->kids[0]) && !proved) {
      if (!genStackLimit(*c))
        return false;
      continue;
    }
    Value bound;
    if (!atExit) {
      R e = genBound(*c->kids[0], c->text);
      if (!e)
        return false;
      bound = e->value;
      if (peak && mlir::isa<UnboundedIntType>(bound.getType())) {
        fail(*c->kids[0], "a stack bound is a machine integer, which the "
                          "code that makes the stack evaluates; this one "
                          "is an int");
        return false;
      }
    }
    Location l = loc(*c);
    auto spent = std::make_shared<Binding>();
    spent->name = cat("spent ", c->text);
    spent->value = counterConst(l, 0);
    spent->type = counterType();
    spent->isMutable = true;
    costs_.push_back({c->text, c.get(), bound, spent,
                      !peak && isParamCounter(c->text), atExit, peak});
    b_.getBlock()->getParentOp()->setAttr("pia.costs", b_.getUnitAttr());
    if (peak && !provesContract()) {
      stackFunction()->setAttr("pia.stack_bound", b_.getUnitAttr());
      stackFunction()->setAttr("pia.stack_where", mlir::LocationAttr(l));
      if (proved)
        stackFunction()->setAttr("pia.stack_proved",
                                 b_.getI64IntegerAttr(int64_t(*proved)));
    }
  }
  return true;
}

bool Gen::isCounter(const std::string &name) {
  return isEventCounter(name) || name == "stack" || isCountedFunction(name) ||
         isParamCounter(name);
}

// Whether `name` is a function of this module that code calls, or a
// requirement of a concept the function being made constrains its types
// by, whose calls a cost clause can count (ADR 0062, section 2). In an
// instance, the requirement is the function `name` calls resolve to,
// which may be another module's, as Pia.Core.Order's `less` at i32.
bool Gen::isCountedFunction(const std::string &name) {
  auto code = [&](const Node *item) {
    return item && !hasFlag(*item, "spec") && !hasFlag(*item, "lemma");
  };
  for (const auto &[symbol, sig] : sigs_)
    if (sig.item && sig.item->text == name && code(sig.item))
      return true;
  for (const sema::FuncSig &r : promisedSigs_)
    if (r.item && r.item->text == name && code(r.item))
      return true;
  auto made = sigs_.find(costSymbol_);
  if (made == sigs_.end() || made->second.typeArgs.empty())
    return false;
  for (const sema::FuncSig *f : overloadSet(name))
    if (code(f->item))
      return true;
  return false;
}

// Whether `name` is a parameter of the function being made that is a
// function and stays a value in its body: a function object, applied
// through its `apply`, or the stand-in `p#type` of a higher-order
// function's proof (ADR 0062, section 2). A parameter given a lambda or a
// named function is renamed to it, and counts as that function.
bool Gen::isParamCounter(const std::string &name) {
  BindingPtr b = lookup(name);
  if (!b || !b->isParam)
    return false;
  auto it = sigs_.find(costSymbol_);
  if (it == sigs_.end() || !it->second.item)
    return false;
  for (const NodePtr &q : it->second.item->kids[0]->kids) {
    if (q->kind != NodeKind::Param || q->text != name)
      continue;
    if (sema::isFunctionParam(*q))
      return true;
    const Node *annot = q->kids.empty() ? nullptr : q->kids[0].get();
    if (annot && annot->kind == NodeKind::Annot && annot->kids.size() > 1 &&
        annot->kids[1]->kind == NodeKind::TypeName &&
        (llvm::StringRef(annot->kids[1]->text).ends_with("#type") ||
         llvm::is_contained(it->second.typeParams, annot->kids[1]->text)))
      return true;
  }
  for (const sema::FuncSig *s : overloadSet("apply"))
    if (!s->params.empty() && s->params[0].type == b->type)
      return true;
  return false;
}

// Whether a call applies a function value: `apply`, the wrapper with an
// arrow's contract, or a closure's `apply`.
bool Gen::isApplication(const sema::FuncSig &sig) {
  llvm::StringRef n(sig.name);
  return (sig.item && sig.item->text == "apply") || n.starts_with("apply@") ||
         n.starts_with("apply[");
}

// Whether `v` may hold the parameter `p`: `p` itself, or a value made
// from it, such as a closure that captured it. A value carried around a
// loop may hold it when it could, by its type.
bool Gen::mayHold(Value v, Value p, unsigned depth) {
  if (v == p)
    return true;
  if (depth > 16)
    return true;
  if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
    if (arg.getOwner()->isEntryBlock() &&
        mlir::isa<mlir::func::FuncOp>(arg.getOwner()->getParentOp()))
      return false;
    return v.getType() == p.getType() || mlir::isa<RecordType>(v.getType());
  }
  mlir::Operation *op = v.getDefiningOp();
  if (!op)
    return false;
  if (op->getNumRegions() > 0)
    return v.getType() == p.getType() || mlir::isa<RecordType>(v.getType());
  for (Value o : op->getOperands())
    if (mayHold(o, p, depth + 1))
      return true;
  return false;
}

// Whether a call of `sig` is itself an event on `counter`: every call of
// code is one on `calls`, and a call of `f` one on `f`.
// The one call a generated wrapper makes is the call of the wrapper.
bool Gen::isWrapper(const std::string &symbol) const {
  if (wrappers_.count(symbol) || proxies_.count(symbol) ||
      llvm::StringRef(symbol).ends_with(".contract"))
    return true;
  auto sig = sigs_.find(symbol);
  if (sig == sigs_.end() || !sig->second.item)
    return false;
  const Node &item = *sig->second.item;
  // What binds an exported function's module state to its globals
  // (sema/State.cpp), but not the launch, which calls the inits too (#2052).
  return hasFlag(item, "box_forward") || hasFlag(item, "box_thunk") ||
         (item.flags.find("state_entry:") != std::string::npos &&
          !hasFlag(item, "module_init") && item.text != "main") ||
         item.flags.find(sema::kStateLocks) != std::string::npos;
}

// A function whose one call is trusted to meet the bound it states: a
// proxy, through a reference or a box, or what forwards to one. Codegen
// inlines it, so its caller's frame holds its own.
bool Gen::isTransparent(const std::string &symbol) const {
  if (proxies_.count(symbol))
    return true;
  auto sig = sigs_.find(symbol);
  return sig != sigs_.end() && sig->second.item &&
         (hasFlag(*sig->second.item, "box_op") ||
          hasFlag(*sig->second.item, "box_forward"));
}

bool Gen::isEvent(const sema::FuncSig &sig, const std::string &counter) {
  if (counter == "calls")
    return true;
  return !isEventCounter(counter) && sig.item && sig.item->text == counter;
}

// Whether running `r` may call the function `counter`: a call of it, a
// call of a function that may, or a call through a reference, which may
// be to anything. A callee that cannot spends nothing on it, loops and
// recursion included.
bool Gen::mayReach(mlir::Region &r, const std::string &counter,
                   std::set<std::string> &seen) {
  bool found = false;
  r.walk([&](mlir::Operation *op) {
    if (found)
      return mlir::WalkResult::interrupt();
    if (callsThrough(op)) {
      found = true;
      return mlir::WalkResult::interrupt();
    }
    if (auto step = mlir::dyn_cast<pia::GeneratorOp>(op)) {
      found = mayReach(step.getBody().str(), counter, seen);
      return found ? mlir::WalkResult::interrupt()
                   : mlir::WalkResult::advance();
    }
    auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
    if (!call || call->hasAttr("pia.in_contract"))
      return mlir::WalkResult::advance();
    std::string g = call.getCallee().str();
    if (g == counter || sourceName(g) == counter ||
        mayReach(g, counter, seen)) {
      found = true;
      return mlir::WalkResult::interrupt();
    }
    return mlir::WalkResult::advance();
  });
  return found;
}

bool Gen::mayReach(const std::string &symbol, const std::string &counter,
                   std::set<std::string> &seen) {
  if (!seen.insert(symbol).second)
    return false;
  auto f = module_.lookupSymbol<mlir::func::FuncOp>(symbol);
  // A function of another module or of C cannot call one of this
  // module's by name; one it was given is a reference, called here.
  if (!f || f.isExternal() || f->hasAttr("pia.extern") ||
      f->hasAttr(PiaDialect::getImportAttrName()))
    return false;
  return mayReach(f.getBody(), counter, seen);
}

mlir::func::FuncOp Gen::stackFunction() {
  mlir::Operation *op = b_.getBlock()->getParentOp();
  if (auto f = mlir::dyn_cast<mlir::func::FuncOp>(op))
    return f;
  return op->getParentOfType<mlir::func::FuncOp>();
}

// The number a function's stack is proved within: it states `costs stack
// <= 512` and, with `@frame(n)`, how large its own frame may be, so the
// number is a goal like any other bound and the function may call ones
// whose bounds are over their arguments.
std::optional<uint64_t> Gen::provedStack(const sema::FuncSig &sig) {
  if (!framePromise(sig))
    return std::nullopt;
  const Node *c = costClause(sig, "stack");
  if (!c || !isLiteral(*c->kids[0]))
    return std::nullopt;
  auto lit = sema::parseIntLiteral(c->kids[0]->text);
  if (!lit || lit->value.getActiveBits() > 63)
    return std::nullopt;
  return lit->value.getZExtValue();
}

// `costs stack <= 512`: nothing in the source says how large a frame is,
// so the bound is checked in the object, whose calls must then be ones
// with a known bound (stackCloses).
bool Gen::genStackLimit(const Node &clause) {
  auto lit = sema::parseIntLiteral(clause.kids[0]->text);
  if (!lit || lit->value.getActiveBits() > 63) {
    fail(*clause.kids[0], "a stack bound is a number of bytes below 2^63");
    return false;
  }
  int64_t n = int64_t(lit->value.getZExtValue());
  mlir::func::FuncOp f = stackFunction();
  if (!provesContract()) {
    f->setAttr("pia.stack_limit", b_.getI64IntegerAttr(n));
    f->setAttr("pia.stack_where", mlir::LocationAttr(loc(clause)));
    if (!isTransparent(costSymbol_))
      stackLimits_.emplace_back(costSymbol_, &clause);
  }
  Counter k;
  k.name = clause.text;
  k.clause = &clause;
  k.bound = counterConst(loc(clause), uint64_t(n));
  k.spent = std::make_shared<Binding>();
  k.spent->name = "spent stack";
  k.spent->value = counterConst(loc(clause), 0);
  k.spent->type = counterType();
  k.peak = k.inObject = true;
  costs_.push_back(std::move(k));
  return true;
}

// A number of bytes the object decides: `<symbol>.frame`, one frame, or
// `<symbol>.cost.stack`, the depth of a function whose calls end. The
// proof knows only its range, which the object check keeps to
// (StackCheck.h's kMinFrame and kMaxFrame).
Value Gen::stackConstant(Location l, const std::string &symbol) {
  auto spec = module_.lookupSymbol<mlir::func::FuncOp>(symbol);
  if (!spec) {
    mlir::OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToEnd(module_.getBody());
    uint64_t most = uint64_t(1) << 31;
    if (llvm::StringRef f = symbol; f.consume_back(".frame"))
      if (auto it = sigs_.find(f.str()); it != sigs_.end())
        most = framePromise(it->second).value_or(most);
    if (llvm::StringRef f = symbol; f.consume_back(".cost.stack"))
      if (auto it = sigs_.find(f.str()); it != sigs_.end())
        most = runsApart(it->second) ? 256
                                     : foreignStack(it->second).value_or(most);
    Type range =
        IntType::get(&ctx_, llvm::APInt(kWidth, 16), llvm::APInt(kWidth, most));
    spec =
        create<mlir::func::FuncOp>(l, symbol, b_.getFunctionType({}, {range}));
    spec.setPrivate();
    spec->setAttr(PiaDialect::getSpecAttrName(), b_.getUnitAttr());
    spec->setAttr(PiaDialect::getAbstractAttrName(), b_.getUnitAttr());
  }
  auto call = create<mlir::func::CallOp>(l, spec, mlir::ValueRange{});
  call->setAttr("pia.in_contract", b_.getUnitAttr());
  return create<ConvertOp>(l, counterType(), call.getResult(0));
}

// Whether no call through a value of `t` can suspend the stack it is made
// on: `t` holds no function, no box and no coroutine.
bool Gen::cannotSuspend(Type t, unsigned depth) {
  if (!t || isUnit(t) ||
      mlir::isa<IntType, mlir::IntegerType, mlir::FloatType, mlir::IndexType,
                AtomicType, UnboundedIntType, RealType, SortType, NamesType>(t))
    return true;
  if (depth > 16)
    return false;
  if (Type e = elementType(t))
    return cannotSuspend(e, depth + 1);
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt)
    return false;
  llvm::StringRef name = rt.getName();
  return !isConceptBox(name.str()) && !name.starts_with("Pia.Coro.") &&
         llvm::all_of(rt.getFieldTypes(),
                      [&](Type f) { return cannotSuspend(f, depth + 1); });
}

// A function of another module whose interface states no bound on the
// stack runs on the thread's own stack, as C does (ADR 0119, section 6).
// No stack may be left there half way, so it must not be able to suspend
// the one it is called from. A function or a coroutine it takes could, and so
// could a value it is lent to wait with, whose type is marked `@waits`.
bool Gen::runsApart(const sema::FuncSig &sig) {
  return sig.item && !fromModule(*sig.item).empty() &&
         hasFlag(*sig.item, "import") && !costClause(sig, "stack") &&
         cannotSuspend(sig.result) && takesNoCode(sig) && !mayWait(sig);
}

bool Gen::mayWait(const sema::FuncSig &sig) {
  return llvm::any_of(threaded(sig), [&](size_t i) {
    return holdsOne(waits_, sig.params[i].type);
  });
}

bool Gen::takesNoCode(const sema::FuncSig &sig) {
  return llvm::all_of(sig.params, [&](const sema::Param &p) {
    return p.spec || (p.type && cannotSuspend(p.type));
  });
}

// The most stack a call of a C function takes where it is made: its
// `@stack(n)`, or what the way to the thread's own stack does
// (kForeignStack in StackCheck.h, 256).
std::optional<uint64_t> Gen::foreignStack(const sema::FuncSig &sig) {
  std::string symbol;
  if (!sig.item || sig.item->kids.size() < 4 || !sig.item->kids[3] ||
      !externSymbol(*sig.item->kids[3], symbol))
    return std::nullopt;
  for (const syntax::NodePtr &attrs : sig.item->kids[1]->kids)
    if (attrs->kind == NodeKind::Attrs)
      for (const syntax::NodePtr &a : attrs->kids)
        if (a->kind == NodeKind::Attribute && a->text == "stack" &&
            a->kids.size() == 1 && a->kids[0]->kind == NodeKind::IntLit)
          if (auto lit = sema::parseIntLiteral(a->kids[0]->text);
              lit && lit->value.getActiveBits() <= 31)
            return std::max<uint64_t>(16, lit->value.getZExtValue());
  return 256;
}

// The `n` of `@frame(n)` on a function: its frame is at most n bytes,
// which the object check holds it to. genAttributes reports a bad one.
std::optional<uint64_t> Gen::framePromise(const sema::FuncSig &sig) {
  if (!sig.item || sig.item->kids.size() < 2)
    return std::nullopt;
  for (const syntax::NodePtr &attrs : sig.item->kids[1]->kids)
    if (attrs->kind == NodeKind::Attrs)
      if (const Node *a = attributeOf(*attrs, "frame"))
        return frameBytes(*a);
  return std::nullopt;
}

// The same on an interface's entry.
std::optional<uint64_t> Gen::entryFrame(const Node &entry) {
  const Node *a = attributeOf(*entry.kids[1], "frame");
  return a ? frameBytes(*a) : std::nullopt;
}

const Node *Gen::attributeOf(const Node &attrs, std::string_view name) {
  for (const syntax::NodePtr &a : attrs.kids)
    if (a->kind == NodeKind::Attribute && a->text == name)
      return a.get();
  return nullptr;
}

std::optional<uint64_t> Gen::frameBytes(const Node &a) {
  if (a.kids.size() != 1 || a.kids[0]->kind != NodeKind::IntLit)
    return std::nullopt;
  auto lit = sema::parseIntLiteral(a.kids[0]->text);
  if (!lit || !lit->suffix.empty() || lit->value.ult(16) ||
      lit->value.ugt(uint64_t(1) << 31))
    return std::nullopt;
  return lit->value.getZExtValue();
}

// The depth of a function with no stack clause, whose calls must end.
Value Gen::stackDepth(const Node &n, const sema::FuncSig &sig) {
  stackCallees_.emplace_back(costSymbol_, sig.name, n.loc);
  return stackConstant(loc(n), sig.name + ".cost.stack");
}

// `frame f` in a stack bound. In a callee's bound, `f` is that callee
// where it names itself, at the instance called.
R Gen::genFrame(const Node &n) {
  const Node &f = *n.kids[1];
  if (f.kind != NodeKind::Name)
    return fail(f, "'frame' takes the name of a function, as in 'frame "
                   "visit'");
  const sema::FuncSig *self = stackSelf_;
  std::string symbol;
  if (self && self->item && self->item->text == f.text)
    symbol = self->name;
  if (symbol.empty()) {
    const sema::FuncSig *found = nullptr;
    for (const sema::FuncSig *s : overloadSet(f.text)) {
      if (!s->item || hasFlag(*s->item, "spec") || hasFlag(*s->item, "lemma"))
        continue;
      if (found || s->isGeneric())
        return fail(f, cat("'frame ", f.text,
                           "' could be several functions' "
                           "frames; name a function with one definition, or "
                           "use 'cost of' with a call of it"));
      found = s;
    }
    if (!found)
      return fail(f, cat("'", f.text,
                         "' is not a function of this module, "
                         "so it has no frame to name"));
    symbol = found->name;
  }
  return TV{stackConstant(loc(n), symbol + ".frame"), counterType()};
}

// The goal at one point of a function with a stack bound: its frame, and
// `below` where it makes a call, fit.
void Gen::genStackGoal(const Counter &k, Location l, Value below,
                       const std::string &where) {
  if (isTransparent(costSymbol_))
    return;
  Value depth = below;
  if (!provesContract()) {
    depth = stackConstant(l, costSymbol_ + ".frame");
    if (below)
      depth = addCost(l, depth, below);
  }
  auto o =
      create<contract::ObligationOp>(l, contract::ObligationKind::ensures,
                                     cmp(l, CmpPredicate::le, depth, k.bound));
  o->setAttr("pia.claim", b_.getStringAttr(where));
}

// A call of `sig` in a function with a stack bound.
bool Gen::genStackCall(const Node &n, const Counter &k,
                       const sema::FuncSig &sig, llvm::ArrayRef<Value> operands,
                       mlir::Operation *call) {
  call->setAttr("pia.stack_counted", b_.getUnitAttr());
  const Node *clause = costClause(sig, k.name);
  if (k.inObject) {
    // The interface's number binds the definition itself.
    if (!provesContract())
      return true;
    if (std::optional<uint64_t> own = provedStack(sig)) {
      auto lit = sema::parseIntLiteral(k.clause->kids[0]->text);
      Location l = loc(*k.clause);
      auto o = create<contract::ObligationOp>(
          l, contract::ObligationKind::ensures,
          cmp(l, CmpPredicate::le, counterConst(l, *own),
              counterConst(l, lit->value.getZExtValue())));
      o->setAttr("pia.claim",
                 b_.getStringAttr(cat("the stack bound holds the call of '",
                                      sourceName(sig.name), "'")));
      return true;
    }
    contractLimits_.emplace_back(sig.name, k.clause);
    return true;
  }
  std::string callee = llvm::StringRef(sig.source()).split('[').first.str();
  Value below;
  if (clause) {
    if (sig.name == costSymbol_ && !hasMeasure(sig)) {
      fail(n, cat("'", sig.source(),
                  "' calls itself and has a stack bound, "
                  "so it needs a 'decreases' measure (ADR 0119)"));
      return false;
    }
    std::optional<Value> v = namesCost(*k.clause->kids[0], sig)
                                 ? namedCost(n, sig, k.name, operands, call)
                                 : boundAt(n, *clause, sig, operands, call);
    if (!v)
      return false;
    below = *v;
  } else if (isPromised(sig)) {
    fail(n, cat("'", callee,
                "' is a concept's requirement with no bound on "
                "the stack; state one in the concept, as in 'costs stack <= "
                "512', which each instance then meets (ADR 0119)"));
    return false;
  } else {
    below = stackDepth(n, sig);
  }
  genStackGoal(k, loc(n), below,
               cat("the stack bound holds the call of '", callee, "'"));
  return true;
}

// A spec function or a lemma, which uses no stack since codegen erases
// its calls. An imported one has only the flag its interface gives it.
bool Gen::isErasedCallee(mlir::func::FuncOp callee) {
  if (callee->hasAttr(PiaDialect::getSpecAttrName()) ||
      callee->hasAttr(PiaDialect::getLemmaAttrName()))
    return true;
  auto sig = sigs_.find(callee.getSymName().str());
  return sig != sigs_.end() && sig->second.item &&
         (hasFlag(*sig->second.item, "spec") ||
          hasFlag(*sig->second.item, "lemma"));
}

// Whether the stack `symbol` uses is a number, once its frames are known:
// every call it can make ends in a function that makes none, or in one
// with a number for a bound. Loops do not matter, since each call gives
// its frame back.
bool Gen::stackCloses(const std::string &symbol,
                      std::set<std::string> &visiting, std::string &why) {
  auto f = module_.lookupSymbol<mlir::func::FuncOp>(symbol);
  if (!f) {
    why = "has no body here";
    return false;
  }
  if (f->hasAttr("pia.extern")) {
    // One with no @stack(n) runs on the thread's own stack (StackCheck.h's
    // switchForeignCalls).
    return true;
  }
  if (f->hasAttr("pia.theory") || f->hasAttr("pia.requirement")) {
    why = "is a concept's requirement; state its bound in the concept";
    return false;
  }
  if (f->hasAttr(PiaDialect::getImportAttrName()) || f.isExternal()) {
    if (auto it = sigs_.find(symbol);
        it != sigs_.end() && runsApart(it->second))
      return true;
    why = "is defined in another module, whose interface states no bound, "
          "and takes a function, a box, a coroutine or what a task waits "
          "with, which may suspend this stack";
    return false;
  }
  if (closed_.count(symbol))
    return true;
  if (!visiting.insert(symbol).second) {
    why = "is recursive, so its bound is over its measure, as in 'costs "
          "stack <= Pia.Coro.Stack.frames (height t) (frame f)'";
    return false;
  }
  bool ok = true;
  f.getBody().walk([&](mlir::Operation *op) {
    if (op->hasAttr("pia.in_contract"))
      return mlir::WalkResult::advance();
    if (callsThrough(op)) {
      why = mlir::isa<BoxDropOp>(op)
                ? "drops what a box holds; its concept can state a bound, "
                  "as in 'let drop : (x : moved t) -> unit costs stack <= "
                  "128'"
            : mlir::isa<BoxCallOp>(op)
                ? "calls what a box holds, whose concept states no bound on "
                  "the stack"
                : "calls through a function reference, whose type states no "
                  "bound on the stack";
      ok = false;
      return mlir::WalkResult::interrupt();
    }
    // A generator's step runs a part of its body, which the object holds
    // in place of the body, with its own frame.
    if (auto step = mlir::dyn_cast<pia::GeneratorOp>(op)) {
      ok = stackCloses(step.getBody().str(), visiting, why);
      return ok ? mlir::WalkResult::advance() : mlir::WalkResult::interrupt();
    }
    auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
    if (!call)
      return mlir::WalkResult::advance();
    std::string g = call.getCallee().str();
    auto callee = module_.lookupSymbol<mlir::func::FuncOp>(g);
    if (callee && isErasedCallee(callee))
      return mlir::WalkResult::advance();
    std::string inner;
    auto sig = sigs_.find(g);
    const Node *clause =
        sig != sigs_.end() ? costClause(sig->second, "stack") : nullptr;
    if (clause && isLiteral(*clause->kids[0]) && !visiting.count(g))
      return mlir::WalkResult::advance();
    if (stackCloses(g, visiting, inner))
      return mlir::WalkResult::advance();
    if (clause && callee && callee->hasAttr(PiaDialect::getImportAttrName()))
      inner = "is defined in another module, whose interface states a bound "
              "that is no number";
    else if (clause && g != symbol)
      inner = "has a bound that is no number; say how large this function's "
              "own frame may be, as in '@frame(256)', and its number is "
              "proved from that bound";
    if (g == symbol)
      why = "calls itself, so its bound is over its measure, as in 'costs "
            "stack <= Pia.Coro.Stack.frames (height t) (frame f)'";
    else
      why = cat("calls '", sourceName(g), "', which ", inner);
    ok = false;
    return mlir::WalkResult::interrupt();
  });
  visiting.erase(symbol);
  if (ok)
    closed_.insert(symbol);
  return ok;
}

// Once every function is made: the calls nothing in the source writes,
// such as a drop, get their goals, and every number the object is to give
// is one it can.
void Gen::resolveStacks() {
  std::set<std::pair<std::string, std::string>> reported;
  auto error = [&](syntax::SourceLoc at, const std::string &whose,
                   const std::string &why) {
    if (reported.insert({whose, why}).second)
      diags_.error(at, cat("the stack bound of '", sourceName(whose),
                           "' cannot be proved: '", why));
  };
  llvm::SmallVector<mlir::Operation *> dead;
  for (const auto &[symbol, clause] : contractLimits_) {
    auto f = module_.lookupSymbol<mlir::func::FuncOp>(symbol);
    if (!f)
      continue;
    auto lit = sema::parseIntLiteral(clause->kids[0]->text);
    int64_t n = int64_t(lit->value.getZExtValue());
    if (auto old = f->getAttrOfType<mlir::IntegerAttr>("pia.stack_limit"))
      n = std::min(n, old.getInt());
    f->setAttr("pia.stack_limit", b_.getI64IntegerAttr(n));
    if (!f->hasAttr("pia.stack_where"))
      f->setAttr("pia.stack_where", mlir::LocationAttr(loc(*clause)));
    stackLimits_.emplace_back(symbol, clause);
  }
  // The depth of a function an interface or a concept gives a number is
  // read as that number everywhere, in the goals, in `cost of` and in the
  // generic proof its caller is an instance of.
  module_.walk([&](mlir::func::CallOp call) {
    llvm::StringRef symbol = call.getCallee();
    if (!symbol.consume_back(".cost.stack"))
      return;
    auto f = module_.lookupSymbol<mlir::func::FuncOp>(symbol);
    auto n = f ? f->getAttrOfType<mlir::IntegerAttr>("pia.stack_limit")
               : mlir::IntegerAttr();
    if (!n || call->getNumOperands() || !call.getResult(0).hasOneUse())
      return;
    auto wide = mlir::dyn_cast<ConvertOp>(*call.getResult(0).user_begin());
    if (!wide)
      return;
    mlir::OpBuilder::InsertionGuard at(b_);
    b_.setInsertionPoint(wide);
    wide.getResult().replaceAllUsesWith(
        counterConst(wide.getLoc(), uint64_t(n.getInt())));
    dead.push_back(wide);
    dead.push_back(call);
  });
  for (mlir::Operation *op : dead)
    op->erase();
  // What a proxy states is not its own depth but its indirect call's,
  // which the object is told (StackCheck.h).
  for (auto f : module_.getOps<mlir::func::FuncOp>()) {
    if (!isTransparent(f.getSymName().str()) ||
        (!f->hasAttr("pia.stack_limit") && !f->hasAttr("pia.stack_bound")))
      continue;
    if (auto n = f->getAttrOfType<mlir::IntegerAttr>("pia.stack_limit"))
      f->setAttr("pia.stack_through", n);
    else
      f->setAttr("pia.stack_through", b_.getI64IntegerAttr(-1));
    f->removeAttr("pia.stack_limit");
    f->removeAttr("pia.stack_bound");
    f->removeAttr("pia.stack_where");
  }
  for (auto f : module_.getOps<mlir::func::FuncOp>())
    if (f->hasAttr(PiaDialect::getImportAttrName()))
      if (auto it = sigs_.find(f.getSymName().str());
          it != sigs_.end() && runsApart(it->second))
        f->setAttr("pia.stack_apart", b_.getUnitAttr());
  for (const auto &[symbol, clause] : stackLimits_) {
    std::set<std::string> visiting;
    std::string why;
    if (!stackCloses(symbol, visiting, why))
      error(clause->loc, symbol, cat(sourceName(symbol), "' ", why));
  }
  for (const auto &[caller, callee, at] : stackCallees_) {
    std::set<std::string> visiting;
    std::string why;
    if (!stackCloses(callee, visiting, why))
      error(at, caller, cat(sourceName(callee), "' ", why));
  }
  for (auto f : module_.getOps<mlir::func::FuncOp>()) {
    if (!f->hasAttr("pia.stack_bound"))
      continue;
    f.getBody().walk([&](mlir::Operation *op) {
      if (op->hasAttr("pia.in_contract") || op->removeAttr("pia.stack_counted"))
        return;
      auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
      if (!call && !mlir::isa<mlir::func::CallIndirectOp>(op))
        return;
      std::string g = call ? call.getCallee().str() : "";
      if (call)
        if (auto callee = module_.lookupSymbol<mlir::func::FuncOp>(g))
          if (isErasedCallee(callee))
            return;
      mlir::emitError(op->getLoc())
          << "the stack bound of '" << sourceName(f.getSymName().str())
          << "' does not see this call"
          << (call ? cat(" of '", sourceName(g), "'")
                   : std::string(" through a function reference"))
          << ", which piac makes and a bound over frames cannot name yet; "
             "give the bound as a number of bytes (ADR 0119)";
      diags_.error({}, "a stack bound leaves a call out");
    });
  }
}

// At the return: what the body spent is within the bound, a contract
// goal at the clause.
void Gen::genCostGoal(const Counter &k) {
  Location l = loc(*k.clause);
  if (k.peak) {
    if (!k.inObject && !provesContract())
      genStackGoal(k, l, Value(),
                   "the function's frame is within its stack "
                   "bound");
    return;
  }
  Value goal;
  if (mlir::isa<UnboundedIntType>(k.bound.getType())) {
    Value spent = create<ExactConvertOp>(l, k.bound.getType(), k.spent->value);
    goal = create<ExactCmpOp>(l, b_.getI1Type(),
                              CmpPredicateAttr::get(&ctx_, CmpPredicate::le),
                              spent, k.bound);
  } else {
    goal = cmp(l, CmpPredicate::le, k.spent->value, k.bound);
  }
  auto o = create<contract::ObligationOp>(l, contract::ObligationKind::ensures,
                                          goal);
  o->setAttr("pia.claim", b_.getStringAttr(cat("the cost on ", k.name,
                                               " is within its bound")));
}

// Each iteration of a loop counts one on `iterations`.
void Gen::countIteration(Location l) {
  for (Counter &k : costs_)
    if (k.name == "iterations")
      k.spent->value = addCost(l, k.spent->value, counterConst(l, 1));
}

// A call of code counts one on `calls`, and adds the callee's own bound
// on each counter, at the call's arguments. A callee without a clause
// gets its bound inferred once every function is made (resolveCosts).
bool Gen::countCall(const Node &n, const sema::FuncSig &sig,
                    llvm::ArrayRef<Value> operands, mlir::Operation *call) {
  if (sig.item && (hasFlag(*sig.item, "spec") || hasFlag(*sig.item, "lemma")))
    return true;
  Location l = loc(n);
  for (Counter &k : costs_) {
    if (k.peak) {
      if (!genStackCall(n, k, sig, operands, call))
        return false;
      continue;
    }
    Value part;
    if (k.param) {
      // An application of the parameter is one event. A call it is
      // passed to applies it at most as often as the callee calls
      // `apply` at all, which a higher-order callee's clause on its own
      // parameter bounds once it is given an object.
      BindingPtr b = lookup(k.name);
      if (!b)
        continue;
      if (isApplication(sig) && !operands.empty() && operands[0] == b->value) {
        k.spent->value = addCost(l, k.spent->value, counterConst(l, 1));
        continue;
      }
      if (llvm::none_of(operands,
                        [&](Value o) { return mayHold(o, b->value); }))
        continue;
      const Node *clause = costClause(sig, "apply");
      if (!clause) {
        std::string callee =
            llvm::StringRef(sig.source()).split('[').first.str();
        fail(n, cat("'", k.name, "' is passed to '", callee,
                    "', which may call it, so '", callee,
                    "' needs a bound on the calls of its function "
                    "parameter, as in 'costs p <= ...' (ADR 0062)"));
        return false;
      }
      std::optional<Value> v = boundAt(n, *clause, sig, operands, call);
      if (!v)
        return false;
      k.spent->value = addCost(l, k.spent->value, *v);
      continue;
    }
    if (const Node *clause = costClause(sig, k.name)) {
      // A recursive call is bounded by the function's own clause, which
      // holds by induction on its measure (ADR 0062, section 4).
      if (sig.name == costSymbol_ && !hasMeasure(sig)) {
        fail(n, cat("'", sig.source(),
                    "' calls itself and has a cost "
                    "clause, so it needs a 'decreases' measure (ADR 0062)"));
        return false;
      }
      // A caller whose own bound names `cost of g` adds g's cost by
      // that name, which its bound then matches term for term; one that
      // does not adds g's bound itself (ADR 0128, rung A).
      std::optional<Value> v = namesCost(*k.clause->kids[0], sig)
                                   ? namedCost(n, sig, k.name, operands, call)
                                   : boundAt(n, *clause, sig, operands, call);
      if (!v)
        return false;
      part = *v;
    } else if (isPromised(sig) && k.clause &&
               (namesCostThrough(*k.clause->kids[0], sig) ||
                contractNamesCost(sig))) {
      // A requirement's cost, which no concept states, named in the
      // bound, or in a requires or ensures that caps it, as `capr xs 0
      // n (let [x] (e : t) : usize => cost of same e x) w`:
      // uninterpreted in the generic proof (ADR 0128, rung A). A
      // function that names it nowhere leaves the generic to be proved
      // at each instance, as before (unboundedCost).
      std::optional<Value> v = unstatedCost(n, sig, k.name, operands, call);
      if (!v)
        return false;
      part = *v;
    } else {
      // Known only once every function is made: a constant that
      // resolveCosts fills in.
      part = counterConst(l, 0);
      mlir::Operation *c = part.getDefiningOp();
      c->setAttr("pia.cost_of", b_.getStringAttr(sig.name));
      c->setAttr("pia.cost_counter", b_.getStringAttr(k.name));
      c->setAttr("pia.cost_caller", b_.getStringAttr(costSymbol_));
      costSites_[c] = n.loc;
    }
    // The proof that a function honours a requirement's bound calls it
    // once, and that call is the requirement's, not an event of its own.
    if (isEvent(sig, k.name) && !isWrapper(costSymbol_))
      // `1 + bound`, in the order bounds write it (`sadd 1 (...)`).
      part = costSadd_ ? addCost(l, counterConst(l, 1), part)
                       : addCost(l, part, counterConst(l, 1));
    k.spent->value = addCost(l, k.spent->value, part);
  }
  return true;
}

std::string Gen::sourceName(const std::string &symbol) {
  // A proxy, `borrowed#op@call` or `op.raw#op@f.pia:6:20`, is the
  // reference or the type it is made for.
  if (proxies_.count(symbol)) {
    llvm::StringRef s = llvm::StringRef(symbol).split('@').first;
    s.consume_front("borrowed#");
    return s.split(".raw#").first.str();
  }
  auto it = sigs_.find(symbol);
  return it != sigs_.end() && it->second.item ? it->second.source() : symbol;
}

// The callee's bound, with its parameters bound to the call's arguments.
// A bound with `old` reads an inout or out parameter's new value, which
// the call hands back, and `old` its argument (ADR 0062, step 4).
// The callee proved its bound over the state it was called in, and a
// buffer it writes in place holds its new elements after the call, so
// the bound is read before the call (#1236), unless it names a threaded
// parameter's final value, which only the call gives. Then it is read
// after, and each `old` in it before.
std::optional<Value> Gen::boundAt(
    const Node &n, const Node &clause, const sema::FuncSig &sig,
    llvm::ArrayRef<Value> operands, mlir::Operation *call, const Node *written,
    const std::vector<std::pair<std::string, Value>> *paths, bool raw) {
  // A named cost's body (namedCost) is the bound with its field paths
  // renamed, `written`, each bound to its own parameter.
  const Node &boundExpr = written ? *written : *clause.kids[0];
  // `frame f` in f's own bound is the frame of the instance called.
  struct SelfScope {
    const sema::FuncSig *&s, *saved;
    ~SelfScope() { s = saved; }
  } selfScope{stackSelf_, std::exchange(stackSelf_, &sig)};
  // A lambda in the callee's bound reads `cost of` on that bound's
  // counter, whatever the caller bounds.
  struct CounterScope {
    std::string &s, saved;
    ~CounterScope() { s = saved; }
  } counterScope{costCounter_, std::exchange(costCounter_, clause.text)};
  std::vector<size_t> through = threaded(sig);
  bool atExit = llvm::any_of(through, [&](size_t i) {
    return mentionsOutsideOld(*clause.kids[0], sig.params[i].name);
  });
  mlir::OpBuilder::InsertionGuard atCall(b_);
  // A named cost's definition (namedCost) is made in its own function,
  // with no call.
  if (!atExit && call)
    b_.setInsertionPoint(call);
  mlir::Operation *savedCall =
      std::exchange(boundCall_, atExit ? call : nullptr);
  std::vector<Value> after = threadedResults_;
  auto savedScopes = std::move(scopes_);
  scopes_.clear();
  pushScope();
  for (size_t i = 0; i < sig.params.size() && i < operands.size(); ++i) {
    // A named cost takes only the parameters its bound reads (namedCost).
    if (!operands[i])
      continue;
    BindingPtr b =
        bind(sig.params[i].name, operands[i], sig.params[i].type, false);
    if (!atExit)
      continue;
    auto k = llvm::find(through, i);
    if (k == through.end() || size_t(k - through.begin()) >= after.size())
      continue;
    b->isParam = true;
    b->entry = operands[i];
    b->value = after[k - through.begin()];
  }
  if (paths)
    for (const auto &[name, v] : *paths)
      bind(name, v, v.getType(), false);
  std::vector<std::map<std::string, Type>> savedTypes =
      types_.replaceTypeScopes({});
  pushTypesOf(sig);
  // The bound names what the callee's module sees, as its body does
  // (genFunction): its own functions, and at an instance, the functions
  // of the records' modules that meet its requirements, such as a
  // concept's `closing` met by Pia.Mem.Heap.closing in an importer that
  // names it only qualified.
  AdlScope adl(adlModule_, sig.item ? scopeModule(*sig.item) : "");
  std::vector<Type> typeArgs;
  typeArgs.reserve(sig.typeArgs.size());
  for (const auto &[name, t] : sig.typeArgs)
    typeArgs.push_back(t);
  std::vector<std::string> outerModules =
      std::exchange(argModules_, recordModules(typeArgs));
  const Node *savedCallee = calleeBound_;
  calleeBound_ = &boundExpr;
  // A named cost's input is read at its own type (namedCost).
  R v;
  if (raw) {
    std::string savedCounter = std::exchange(costCounter_, clause.text);
    v = genContractExpr(boundExpr, Type());
    costCounter_ = std::move(savedCounter);
  } else {
    v = genBound(boundExpr, clause.text);
  }
  calleeBound_ = savedCallee;
  boundCall_ = savedCall;
  argModules_ = std::move(outerModules);
  types_.replaceTypeScopes(std::move(savedTypes));
  scopes_ = std::move(savedScopes);
  if (!v)
    return std::nullopt;
  if (!raw && mlir::isa<UnboundedIntType>(v->type)) {
    fail(n, cat("the bound of '", sig.source(), "' on ", clause.text,
                " is an int, which a caller cannot add up yet; write it "
                "with machine integers"));
    return std::nullopt;
  }
  markCostBound(v->value);
  return v->value;
}

// Whether a requires or ensures of the function being made names `cost
// of g ...` for the function `sig` is a call of.
bool Gen::contractNamesCost(const sema::FuncSig &sig) const {
  if (!costContracts_)
    return false;
  for (const NodePtr &c : costContracts_->kids)
    if (c && (c->kind == NodeKind::Requires || c->kind == NodeKind::Ensures) &&
        !c->kids.empty() && c->kids[0] && namesCost(*c->kids[0], sig))
      return true;
  return false;
}

// Whether a cost bound names `cost of g ...` for the function `sig` is
// a call of: by its name as written, qualified or not.
bool Gen::namesCost(const Node &bound, const sema::FuncSig &sig) {
  if (!sig.item)
    return false;
  if (bound.kind == NodeKind::Apply && bound.kids.size() == 2 &&
      bound.kids[0]->kind == NodeKind::Name &&
      bound.kids[0]->text == "cost of") {
    const Node &target = *bound.kids[1];
    const Node *callee = target.kind == NodeKind::Apply && !target.kids.empty()
                             ? target.kids[0].get()
                             : &target;
    // An imported function's item is named qualified.
    auto last = [](llvm::StringRef name) {
      llvm::StringRef tail = name.rsplit('.').second;
      return tail.empty() ? name : tail;
    };
    if (callee->kind == NodeKind::Name &&
        last(callee->text) == last(sig.item->text))
      return true;
  }
  for (const NodePtr &k : bound.kids)
    if (k && namesCost(*k, sig))
      return true;
  return false;
}

// namesCost, also through the spec functions the bound calls: a bound
// `xc x` whose spec reads `cost of hash x` names hash's cost, which the
// caller then charges by name (ADR 0128, rung A).
bool Gen::namesCostThrough(const Node &bound, const sema::FuncSig &sig) const {
  std::set<const Node *> seen;
  return namesCostThrough(bound, sig, seen);
}

bool Gen::namesCostThrough(const Node &bound, const sema::FuncSig &sig,
                           std::set<const Node *> &seen) const {
  if (namesCost(bound, sig))
    return true;
  std::vector<const Node *> todo{&bound};
  while (!todo.empty()) {
    const Node *n = todo.back();
    todo.pop_back();
    if (n->kind == NodeKind::Name && !n->text.empty()) {
      auto last = [](llvm::StringRef name) {
        llvm::StringRef tail = name.rsplit('.').second;
        return tail.empty() ? name : tail;
      };
      llvm::StringRef want = last(n->text);
      for (const auto &[name, s] : sigs_) {
        const Node *item = s.item;
        if (!item || last(item->text) != want || !hasFlag(*item, "spec") ||
            item->kids.size() < 4 || !item->kids[3] ||
            !seen.insert(item).second)
          continue;
        if (namesCostThrough(*item->kids[3], sig, seen))
          return true;
      }
    }
    for (const NodePtr &k : n->kids)
      if (k)
        todo.push_back(k.get());
  }
  return false;
}

// Whether `e` is part of a bound's arithmetic, which a named cost keeps
// in its body: a literal, `+`, `-`, `*` and their saturating forms, or
// Pia.Math.Cost.sadd. Every other part that reads a parameter is one of
// the name's inputs (namedCost).
bool Gen::costArithmetic(const Node &e) {
  if (e.kind == NodeKind::IntLit)
    return true;
  if (e.kind == NodeKind::Binary)
    return llvm::is_contained({"+", "-", "*", "+|", "-|", "*|"},
                              llvm::StringRef(e.text));
  if (e.kind == NodeKind::Apply && e.kids.size() == 3 &&
      e.kids[0]->kind == NodeKind::Name) {
    llvm::StringRef f(e.kids[0]->text);
    return f == "sadd" || f == "Pia.Math.Cost.sadd";
  }
  return false;
}

bool Gen::sameNode(const Node &a, const Node &b) {
  if (a.kind != b.kind || a.text != b.text || a.flags != b.flags ||
      a.kids.size() != b.kids.size())
    return false;
  for (size_t i = 0; i < a.kids.size(); ++i)
    if (bool(a.kids[i]) != bool(b.kids[i]) ||
        (a.kids[i] && !sameNode(*a.kids[i], *b.kids[i])))
      return false;
  return true;
}

// The inputs of a named cost: the largest parts of the bound outside its
// arithmetic that read a parameter, each once, in the order met.
void Gen::costInputs(const Node &e, const sema::FuncSig &sig,
                     std::vector<const Node *> &inputs) {
  if (costArithmetic(e)) {
    for (size_t i = e.kind == NodeKind::Apply ? 1 : 0; i < e.kids.size(); ++i)
      if (e.kids[i])
        costInputs(*e.kids[i], sig, inputs);
    return;
  }
  if (llvm::none_of(sig.params,
                    [&](const sema::Param &p) { return mentions(e, p.name); }))
    return;
  if (llvm::none_of(inputs, [&](const Node *k) { return sameNode(*k, e); }))
    inputs.push_back(&e);
}

// `e` with each input replaced by its parameter's name, `cost#j`.
void Gen::renameInputs(Node &e, const std::vector<const Node *> &inputs) {
  for (size_t j = 0; j < inputs.size(); ++j)
    if (sameNode(e, *inputs[j])) {
      e.kind = NodeKind::Name;
      e.text = cat("cost#", j);
      e.flags.clear();
      e.kids.clear();
      return;
    }
  for (NodePtr &k : e.kids)
    if (k)
      renameInputs(*k, inputs);
}

// `cost of g x` (ADR 0128, rung A): g's bound on the clause's counter at
// the arguments x, as a call of the spec function that names it. Its
// definition is g's bound, which g's own proof checks; a function whose
// bound names it reasons by the name alone, and every other function
// sees the definition (the verifier's pia.names_cost). The name keeps
// the bound's arithmetic and takes, as scalars, the parts of it that read
// g's parameters, such as `heft ...` or `weight x`, read where the cost
// is: so two places agree on a cost when they agree on those values,
// without comparing the buffers or records they come from (the
// calculus's footprints). At a call they are read before the call, over
// the state the call began in, as boundAt reads a bound.
// Whether `sig` is a requirement of a concept the generic being proved
// is constrained by, which it calls as an uninterpreted function.
bool Gen::isPromised(const sema::FuncSig &sig) const {
  return sig.item && sig.item->kind == NodeKind::SigVal &&
         llvm::any_of(promisedSigs_,
                      [&](const sema::FuncSig &r) { return &r == &sig; });
}

// `cost of g x` for a g with no clause on the counter (ADR 0128, rung A).
// A requirement's cost, in the generic proof over it, is an uninterpreted
// spec function of its arguments, as its result is: the proof holds for
// every cost an instance has, and a caller of the instance reads the
// instance's own. A function's cost that piac infers, a loop-free one's,
// is the constant inferred, which resolveCosts fills in.
std::optional<Value> Gen::unstatedCost(const Node &n, const sema::FuncSig &sig,
                                       const std::string &counter,
                                       llvm::ArrayRef<Value> operands,
                                       mlir::Operation *at) {
  if (operands.size() != sig.params.size()) {
    fail(n, cat("'cost of' needs every argument of '", sig.source(), "'"));
    return std::nullopt;
  }
  bool requirement = isPromised(sig);
  if (isStackCounter(counter)) {
    if (requirement) {
      fail(n, cat("'", sig.source(),
                  "' is a concept's requirement with no "
                  "bound on the stack; state one in the concept (ADR 0119)"));
      return std::nullopt;
    }
    mlir::OpBuilder::InsertionGuard atCall(b_);
    if (at)
      b_.setInsertionPoint(at);
    return stackDepth(n, sig);
  }
  llvm::SmallVector<Value> read;
  if (requirement)
    read.append(operands.begin(), operands.end());
  std::string symbol = cat(sig.name, ".cost.", counter);
  auto spec = module_.lookupSymbol<mlir::func::FuncOp>(symbol);
  if (!spec) {
    llvm::SmallVector<Type> types;
    for (Value o : read)
      types.push_back(o.getType());
    Location cl = sig.item ? loc(*sig.item) : loc(n);
    mlir::OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToEnd(module_.getBody());
    spec = create<mlir::func::FuncOp>(
        cl, symbol, b_.getFunctionType(types, {counterType()}));
    spec.setPrivate();
    spec->setAttr(PiaDialect::getSpecAttrName(), b_.getUnitAttr());
    spec->setAttr("pia.cost_name", b_.getStringAttr(sig.name));
    if (requirement) {
      spec->setAttr(PiaDialect::getAbstractAttrName(), b_.getUnitAttr());
      spec->setAttr("pia.generic_proof",
                    b_.getStringAttr(cat("cost of ", sig.source())));
    } else {
      mlir::Block *entry = spec.addEntryBlock();
      b_.setInsertionPointToStart(entry);
      Value k = counterConst(cl, 0);
      mlir::Operation *c = k.getDefiningOp();
      c->setAttr("pia.cost_of", b_.getStringAttr(sig.name));
      c->setAttr("pia.cost_counter", b_.getStringAttr(counter));
      c->setAttr("pia.cost_caller",
                 b_.getStringAttr(costSymbol_.empty() ? symbol : costSymbol_));
      costSites_[c] = n.loc;
      create<mlir::func::ReturnOp>(cl, mlir::ValueRange{k});
    }
  }
  mlir::OpBuilder::InsertionGuard atCall(b_);
  if (at)
    b_.setInsertionPoint(at);
  auto call = create<mlir::func::CallOp>(loc(n), symbol,
                                         mlir::TypeRange{counterType()}, read);
  call->setAttr("pia.in_contract", b_.getUnitAttr());
  markCostBound(call.getResult(0));
  return call.getResult(0);
}

std::optional<Value> Gen::namedCost(const Node &n, const sema::FuncSig &sig,
                                    const std::string &counter,
                                    llvm::ArrayRef<Value> operands,
                                    mlir::Operation *at) {
  const Node *clause = costClause(sig, counter);
  if (!clause)
    return unstatedCost(n, sig, counter, operands, at);
  const Node &bound = *clause->kids[0];
  for (size_t i : threaded(sig))
    if (mentionsOutsideOld(bound, sig.params[i].name)) {
      fail(n, cat("'cost of' names the bound of '", sig.source(), "' on ",
                  counter, ", which reads '", sig.params[i].name,
                  "' after the call; only a bound read before the call, "
                  "with 'old' on what the call writes, has a name yet"));
      return std::nullopt;
    }
  if (operands.size() != sig.params.size()) {
    fail(n, cat("'cost of' needs every argument of '", sig.source(), "'"));
    return std::nullopt;
  }
  std::vector<const Node *> inputs;
  costInputs(bound, sig, inputs);
  llvm::SmallVector<Value> read;
  for (const Node *input : inputs) {
    std::optional<Value> v =
        boundAt(n, *clause, sig, operands, at, input, nullptr, true);
    if (!v)
      return std::nullopt;
    read.push_back(*v);
  }
  std::string symbol = cat(sig.name, ".cost.", counter);
  auto spec = module_.lookupSymbol<mlir::func::FuncOp>(symbol);
  if (!spec) {
    llvm::SmallVector<Type> types;
    for (Value o : read)
      types.push_back(o.getType());
    // Over a generic's stand-ins, it is one of a proof's functions, which
    // passes convert apart from the others.
    bool proof =
        llvm::any_of(
            sig.typeArgs,
            [&](const auto &a) { return mentionsStandIn(a.second); }) ||
        llvm::any_of(types, [&](Type t) { return mentionsStandIn(t); });
    Location cl = loc(*clause);
    mlir::OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToEnd(module_.getBody());
    spec = create<mlir::func::FuncOp>(
        cl, symbol, b_.getFunctionType(types, {counterType()}));
    spec.setPrivate();
    spec->setAttr(PiaDialect::getSpecAttrName(), b_.getUnitAttr());
    spec->setAttr("pia.cost_name", b_.getStringAttr(sig.name));
    if (proof)
      spec->setAttr("pia.generic_proof",
                    b_.getStringAttr(cat("cost of ", sig.source())));
    mlir::Block *entry = spec.addEntryBlock();
    b_.setInsertionPointToStart(entry);
    // The body is the bound's arithmetic over its inputs.
    syntax::NodePtr renamed = syntax::clone(bound);
    renameInputs(*renamed, inputs);
    std::vector<std::pair<std::string, Value>> named;
    named.reserve(inputs.size());
    for (size_t j = 0; j < inputs.size(); ++j)
      named.emplace_back(cat("cost#", j), entry->getArgument(j));
    llvm::SmallVector<Value> none(operands.size());
    bool savedContract = std::exchange(contract_, true);
    std::vector<Counter> savedCosts = std::exchange(costs_, {});
    std::optional<Value> def = boundAt(n, *clause, sig, none, nullptr,
                                       keep(std::move(renamed)), &named);
    costs_ = std::move(savedCosts);
    contract_ = savedContract;
    if (!def) {
      spec.erase();
      return std::nullopt;
    }
    create<mlir::func::ReturnOp>(cl, mlir::ValueRange{*def});
  }
  mlir::OpBuilder::InsertionGuard atCall(b_);
  if (at)
    b_.setInsertionPoint(at);
  auto call = create<mlir::func::CallOp>(loc(n), symbol,
                                         mlir::TypeRange{counterType()}, read);
  call->setAttr("pia.in_contract", b_.getUnitAttr());
  markCostBound(call.getResult(0));
  // The function being made reasons about this cost by its name.
  if (!calleeBound_)
    if (auto f = call->getParentOfType<mlir::func::FuncOp>()) {
      llvm::SmallVector<mlir::Attribute> names;
      if (auto a = f->getAttrOfType<mlir::ArrayAttr>("pia.names_cost"))
        names.append(a.begin(), a.end());
      mlir::Attribute sym = b_.getStringAttr(symbol);
      if (!llvm::is_contained(names, sym)) {
        names.push_back(sym);
        f->setAttr("pia.names_cost", b_.getArrayAttr(names));
      }
    }
  return call.getResult(0);
}

// Marks every call the callee's bound is read through: it reads the
// callee's contract, not the caller's body, so a generic proof and its
// instance may read it through different calls, such as the abstract
// requirement's `weight` and a concrete `same` with a constant bound,
// which the concept's use check already proved within it (#1246).
void Gen::markCostBound(Value v) {
  llvm::SmallVector<mlir::Operation *> work;
  llvm::SmallPtrSet<mlir::Operation *, 16> seen;
  if (mlir::Operation *d = v.getDefiningOp())
    work.push_back(d);
  while (!work.empty()) {
    mlir::Operation *op = work.pop_back_val();
    if (!seen.insert(op).second)
      continue;
    // The call's arguments are the caller's own values, made by its body.
    if (!op->hasAttr("pia.in_contract") && mlir::isa<mlir::func::CallOp>(op))
      continue;
    if (mlir::isa<mlir::func::CallOp>(op))
      op->setAttr("pia.cost_bound", mlir::UnitAttr::get(op->getContext()));
    for (Value o : op->getOperands())
      if (mlir::Operation *d = o.getDefiningOp())
        work.push_back(d);
  }
}

// The constant bound of a callee without a clause, from its body: what
// its calls add, the most of either branch at each `if`. A loop, or
// recursion, has no constant bound; `why` then says what is in the way.
std::optional<uint64_t> Gen::inferredCost(const std::string &symbol,
                                          const std::string &counter,
                                          std::set<std::string> &visiting,
                                          std::string &why) {
  auto f = module_.lookupSymbol<mlir::func::FuncOp>(symbol);
  if (!f) {
    why = "has no body here";
    return std::nullopt;
  }
  // A C function has no loop of Pia's: its call is the event.
  if (f->hasAttr("pia.extern"))
    return 0;
  // A callee that cannot call the counted function spends nothing on it,
  // whatever loops or recursion it has.
  if (!isEventCounter(counter)) {
    std::set<std::string> seen;
    if (!mayReach(symbol, counter, seen))
      return 0;
  }
  // A concept's requirement, in a generic proof: each instance has its
  // own cost, which the bound can name (ADR 0128, rung A).
  if (f->hasAttr("pia.theory") || f->hasAttr("pia.requirement")) {
    llvm::StringRef req = llvm::StringRef(symbol).rsplit('.').second;
    why = cat("is a concept's requirement, whose cost each instance has; "
              "name it in the bound, as in 'cost of ",
              req, " ...' (ADR 0128), or bound it in the concept");
    return std::nullopt;
  }
  if (f->hasAttr(PiaDialect::getImportAttrName()) || f.isExternal()) {
    why = "is defined in another module";
    return std::nullopt;
  }
  if (!visiting.insert(symbol).second) {
    why = "is recursive";
    return std::nullopt;
  }
  std::optional<uint64_t> c = regionCost(f.getBody(), counter, visiting, why);
  visiting.erase(symbol);
  return c;
}

std::optional<uint64_t> Gen::regionCost(mlir::Region &r,
                                        const std::string &counter,
                                        std::set<std::string> &visiting,
                                        std::string &why) {
  uint64_t total = 0;
  for (Block &block : r)
    for (mlir::Operation &op : block) {
      if (op.getName().getDialectNamespace() == "pia_contract" ||
          op.hasAttr("pia.in_contract"))
        continue;
      if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(op)) {
        std::set<std::string> seen;
        bool reaches = isEventCounter(counter);
        for (mlir::Region &inner : op.getRegions())
          reaches = reaches || mayReach(inner, counter, seen);
        if (!reaches)
          continue;
        why = "has a loop";
        return std::nullopt;
      }
      if (auto ifOp = mlir::dyn_cast<mlir::scf::IfOp>(op)) {
        auto t = regionCost(ifOp.getThenRegion(), counter, visiting, why);
        if (!t)
          return t;
        auto e = regionCost(ifOp.getElseRegion(), counter, visiting, why);
        if (!e)
          return e;
        total = satAdd(total, std::max(*t, *e));
        continue;
      }
      // Starting a generator, or a step of one, costs at most what the
      // whole run of its body does, which its own `costs` bounds.
      if (auto step = mlir::dyn_cast<pia::GeneratorOp>(op)) {
        std::string body = step.getBody().str();
        auto sig = sigs_.find(body);
        const Node *clause =
            sig != sigs_.end() ? costClause(sig->second, counter) : nullptr;
        if (clause && clause->kids[0]->kind != NodeKind::IntLit) {
          why = cat("is a generator, whose bound on ", counter,
                    " depends on its arguments");
          return std::nullopt;
        }
        std::optional<uint64_t> run =
            clause ? std::optional<uint64_t>(std::stoull(clause->kids[0]->text))
                   : inferredCost(body, counter, visiting, why);
        if (!run)
          return run;
        total = satAdd(total, *run);
        continue;
      }
      if (callsThrough(&op)) {
        why = mlir::isa<BoxDropOp>(op)
                  ? "drops what a box holds; its concept can state a bound, "
                    "as in 'let drop : (x : moved t) -> unit costs calls <= "
                    "2'"
              : mlir::isa<BoxCallOp>(op)
                  ? "calls what a box holds; its concept can state a bound"
                  : "calls through a function reference; its type can state "
                    "a bound, as in 'x -> y costs calls <= 2'";
        return std::nullopt;
      }
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op)) {
        std::string g = call.getCallee().str();
        auto callee = module_.lookupSymbol<mlir::func::FuncOp>(g);
        if (callee && (callee->hasAttr(PiaDialect::getSpecAttrName()) ||
                       callee->hasAttr(PiaDialect::getLemmaAttrName())))
          continue;
        uint64_t part;
        auto sig = sigs_.find(g);
        const Node *clause =
            sig != sigs_.end() ? costClause(sig->second, counter) : nullptr;
        if (clause) {
          const Node &e = *clause->kids[0];
          if (e.kind != NodeKind::IntLit) {
            why = cat("calls '", sourceName(g), "', whose bound on ", counter,
                      " depends on its arguments");
            return std::nullopt;
          }
          part = std::stoull(e.text);
        } else {
          std::string inner;
          auto c = inferredCost(g, counter, visiting, inner);
          if (!c) {
            why = cat("calls '", sourceName(g), "', which ", inner);
            return std::nullopt;
          }
          part = *c;
        }
        if (counter == "calls" || sourceName(g) == counter)
          part = satAdd(part, 1);
        total = satAdd(total, part);
        continue;
      }
      for (mlir::Region &inner : op.getRegions()) {
        auto c = regionCost(inner, counter, visiting, why);
        if (!c)
          return c;
        total = satAdd(total, *c);
      }
    }
  return total;
}

// Fills in each inferred bound, or says which callee needs a clause.
void Gen::resolveCosts() {
  std::set<std::tuple<std::string, std::string, std::string>> reported;
  module_.walk([&](ConstantOp c) {
    auto callee = c->getAttrOfType<mlir::StringAttr>("pia.cost_of");
    if (!callee)
      return;
    std::string g = callee.getValue().str();
    auto text = [&](llvm::StringRef name) {
      return c->getAttrOfType<mlir::StringAttr>(name).getValue().str();
    };
    std::string counter = text("pia.cost_counter");
    std::string caller = text("pia.cost_caller");
    c->removeAttr("pia.cost_of");
    c->removeAttr("pia.cost_counter");
    c->removeAttr("pia.cost_caller");
    std::string why;
    std::set<std::string> visiting{caller};
    std::optional<uint64_t> k = inferredCost(g, counter, visiting, why);
    if (k) {
      c.setValueAttr(b_.getIntegerAttr(b_.getIntegerType(kWidth),
                                       llvm::APInt(kWidth, *k)));
      // An instance's callee may cost more than its generic proof's, so
      // the verifier compares the two (dischargedByGeneric).
      if (auto f = c->getParentOfType<mlir::func::FuncOp>())
        if (f->hasAttr("pia.instance_of") || f->hasAttr("pia.generic_proof"))
          c->setAttr("pia.inferred_cost", b_.getStrArrayAttr({g, counter}));
      return;
    }
    if (!reported.insert({caller, g, counter}).second)
      return;
    // The proof of a requirement's bound names what states it.
    std::string whose =
        llvm::StringRef(caller).ends_with(".contract")
            ? cat("the bound its interface or concept states on ", counter)
            : cat("the cost of '", sourceName(caller), "' on ", counter);
    diags_.error(costSites_[c.getOperation()],
                 cat("'", sourceName(g), "' has no bound on ", counter, ", so ",
                     whose, " cannot be proved; add 'costs ", counter,
                     " <= ...' to '", sourceName(g), "', which ", why));
  });
  costSites_.clear();
}

} // namespace pia::irgen
