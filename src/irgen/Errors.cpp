// Gen's methods for while, errors, defer and handlers.
#include "irgen/Gen.h"
#include "irgen/Suspends.h"

namespace pia::irgen {

R Gen::genWhile(const Node &n) {
  Location l = loc(n);
  const Node &cond = *n.kids[0];
  const Node &annots = *n.kids[1];
  const Node &body = *n.kids[2];
  std::vector<BindingPtr> vars = carried({&cond, &annots, &body});
  llvm::SmallVector<Type> types;
  for (const BindingPtr &b : vars)
    types.push_back(b->type);
  bool ok = true;
  auto whileOp = create<mlir::scf::WhileOp>(
      l, types, values(vars),
      [&](OpBuilder &ob, Location, mlir::ValueRange args) {
        OpBuilder::InsertionGuard guard(b_);
        Addresses here(addresses_, addresses_);
        b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
        pushScope();
        // MLIR gives each argument its first value's location, and with it
        // the name of the parameter a variable starts as.
        for (Value a : args)
          a.setLoc(l);
        setValues(vars, args);
        // The condition starts a round: it sees what the body stores too.
        enterLoop(l, n);
        R c;
        keepSides();
        if (keepSealed(vars) && genLoopAnnots(annots))
          c = genExpr(cond, boolType());
        if (c && !isBool(c->type)) {
          fail(cond, cat("a 'while' condition must be a bool, found ",
                         typeName(c->type)));
          c = std::nullopt;
        }
        if (c)
          create<mlir::scf::ConditionOp>(l, c->value, values(vars));
        else
          ok = false;
        popScope();
      },
      [&](OpBuilder &ob, Location, mlir::ValueRange args) {
        if (!ok)
          return;
        OpBuilder::InsertionGuard guard(b_);
        Addresses here(addresses_, addresses_);
        b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
        pushScope();
        setValues(vars, args);
        countIteration(l);
        LoopScope inLoop(frames_);
        Deeper deeper(loopDepth_);
        DebugRegion region(debugRegion_, &body);
        R r = genExpr(body, Type());
        if (r && !checkLoopMoves())
          r = std::nullopt;
        if (r && !mustUse(*r, body))
          r = std::nullopt;
        if (r)
          create<mlir::scf::YieldOp>(l, values(vars));
        else
          ok = false;
        popScope();
      });
  if (!ok)
    return std::nullopt;
  setValues(vars, whileOp.getResults());
  return unit();
}

// The most `defer?`s one path through the scope `root` registers.
unsigned Gen::fallibleDefers(const Node &root) {
  unsigned most = 0;
  std::vector<std::pair<const Node *, unsigned>> todo{{&root, 0}};
  while (!todo.empty()) {
    auto [n, before] = todo.back();
    todo.pop_back();
    most = std::max(most, before);
    switch (n->kind) {
    case NodeKind::LetIn:
      todo.emplace_back(n->kids[4].get(), before);
      break;
    case NodeKind::Sequence:
      todo.emplace_back(n->kids[1].get(),
                        before + isFallibleDefer(*n->kids[0]));
      break;
    case NodeKind::If:
      for (size_t i = 1; i < n->kids.size(); ++i)
        todo.emplace_back(n->kids[i].get(), before);
      break;
    case NodeKind::Match:
      for (size_t i = 1; i < n->kids.size(); ++i)
        todo.emplace_back(n->kids[i]->kids[1].get(), before);
      break;
    default:
      break;
    }
  }
  return most;
}

// Each `with_arena n (let (a) => body)` in `n` becomes
// `let a : mutable arena = { mem = #region n; used = 0 } in body`, a `let`
// marked "arena": `#region n` is n fresh bytes, and the `let`'s end is
// where they are freed, so nothing borrowed from `a` may outlive it.
// A malformed one is left for genApply to report.
void Gen::desugarArenas(syntax::NodePtr &n) {
  for (syntax::NodePtr &k : n->kids)
    desugarArenas(k);
  if (n->kind != NodeKind::Apply || n->kids.size() != 3)
    return;
  const Node &f = *n->kids[0];
  const Node &lam = *n->kids[2];
  if (f.kind != NodeKind::Name || f.text != "with_arena" || !f.flags.empty() ||
      n->kids[1]->kind != NodeKind::IntLit || lam.kind != NodeKind::Lambda ||
      lam.kids.size() != 2 || lam.kids[0]->kind != NodeKind::LParam ||
      lam.kids[0]->kids.empty() ||
      lam.kids[0]->kids[0]->kind != NodeKind::PVar ||
      (lam.kids[0]->kids.size() > 1 &&
       lam.kids[0]->kids[1]->kind != NodeKind::None))
    return;
  using syntax::makeNode;
  syntax::SourceLoc at = n->loc;
  auto let =
      makeNode(NodeKind::LetIn, lam.kids[0]->loc, lam.kids[0]->kids[0]->text);
  let->flags = "arena";
  let->add(makeNode(NodeKind::Params, at));
  Node *ret = let->add(makeNode(NodeKind::RetAnnot, at));
  Node *annot = ret->add(makeNode(NodeKind::Annot, at));
  annot->add(makeNode(NodeKind::Modifiers, at, "mutable"));
  annot->add(makeNode(NodeKind::TypeName, at, "arena"));
  annot->add(makeNode(NodeKind::None, at));
  ret->add(makeNode(NodeKind::Attrs, at));
  let->add(makeNode(NodeKind::Contracts, at));
  Node *rec = let->add(makeNode(NodeKind::RecordLit, at));
  Node *mem = rec->add(makeNode(NodeKind::FieldInit, at, "mem"));
  Node *region = mem->add(makeNode(NodeKind::Apply, at));
  region->flags = "region";
  region->add(makeNode(NodeKind::Name, at, "#region"));
  region->add(std::move(n->kids[1]));
  Node *used = rec->add(makeNode(NodeKind::FieldInit, at, "used"));
  used->add(makeNode(NodeKind::IntLit, at, "0"));
  let->add(std::move(n->kids[2]->kids[1]));
  n = std::move(let);
}

// Whether every `old` in a cost bound reads no buffer's element: a
// caller reads the bound after the call, where a buffer written in
// place has only its new elements.
// Whether the ops made just before `call`, after `prev` (or from the
// block's start), use only values that exist before the call.
bool Gen::madeBeforeCall(mlir::Operation *prev, mlir::Operation *call) {
  mlir::Block *block = call->getBlock();
  mlir::Operation *op = prev ? prev->getNextNode() : &block->front();
  bool ok = true;
  for (; op && op != call; op = op->getNextNode())
    op->walk([&](mlir::Operation *inner) {
      for (Value v : inner->getOperands()) {
        mlir::Operation *def = v.getDefiningOp();
        if (def && def->getBlock() == block && !def->isBeforeInBlock(call))
          ok = false;
      }
    });
  return ok;
}

// Whether `name` is written in `root` other than inside an `old`.
bool Gen::mentionsOutsideOld(const Node &root, llvm::StringRef name) {
  if (root.kind == NodeKind::Apply && !root.kids.empty() &&
      root.kids[0]->kind == NodeKind::Name && root.kids[0]->text == "old")
    return false;
  if (root.kind == NodeKind::Name && root.text == name)
    return true;
  for (const syntax::NodePtr &k : root.kids)
    if (k && mentionsOutsideOld(*k, name))
      return true;
  return false;
}

bool Gen::oldReadsNoBuffer(const Node &root) {
  return !syntax::containsNode(root, [&](const Node &n) {
    return n.kind == NodeKind::Apply && !n.kids.empty() &&
           n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == "old" &&
           n.kids.size() > 1 &&
           syntax::containsNode(*n.kids[1], [](const Node &m) {
             return m.kind == NodeKind::Index;
           });
  });
}

bool Gen::mentions(const Node &root, llvm::StringRef name) {
  return syntax::containsNode(root, [&](const Node &n) {
    return n.kind == NodeKind::Name && n.text == name;
  });
}

// Whether a type named `name` is written somewhere in `n`.
bool Gen::namesType(const Node &root, llvm::StringRef name) {
  return syntax::containsNode(root, [&](const Node &n) {
    return n.kind == NodeKind::TypeName && n.text == name;
  });
}

// The arities of the tuples `program` writes: tuple types, values and
// patterns (ADR 0112).
std::set<size_t> Gen::tupleArities(const Node &program) {
  std::set<size_t> arities;
  syntax::containsNode(program, [&](const Node &n) {
    if (n.kind == NodeKind::TypeName &&
        llvm::StringRef(n.text).starts_with("__pia_tuple")) {
      size_t a = 0;
      if (!llvm::StringRef(n.text).drop_front(11).getAsInteger(10, a))
        arities.insert(a);
    } else if ((n.kind == NodeKind::RecordLit || n.kind == NodeKind::PRecord) &&
               n.flags == "tuple") {
      arities.insert(n.kids.size());
    } else if (n.kind == NodeKind::Name &&
               (n.text == "enumerate" || n.text == "Pia.Range.enumerate")) {
      // `v |> enumerate` gives `(usize, e)` pairs (ADR 0105, section 5).
      arities.insert(2);
    }
    return false;
  });
  // A handled scope with several `defer?`s keeps what each returned in a
  // tuple, which the program need not write (genFallibleExit).
  syntax::preorder(program, [&](const Node &n) {
    if (n.kind == NodeKind::Handle)
      if (unsigned k = fallibleDefers(*n.kids[0]); k > 1)
        arities.insert(k);
    return true;
  });
  return arities;
}

bool Gen::definesItem(const Node &program, llvm::StringRef name) {
  for (const syntax::NodePtr &k : program.kids)
    if (k->kind == NodeKind::LetItem && k->text == name)
      return true;
  return false;
}

// Whether some spread in the program has `@place(gpu)`.
bool Gen::placesOnGpu(const Node &root) {
  return firstNode(root, [](const Node &n) {
    return n.kind == NodeKind::Attribute && n.text == "place";
  });
}

bool Gen::definesResult(const Node &root) {
  return syntax::containsNode(root, [](const Node &n) {
    return (n.kind == NodeKind::LetItem && n.text == "result") ||
           (n.kind == NodeKind::Ctor && (n.text == "Ok" || n.text == "Err"));
  });
}

// Marks `n` and the nodes whose value is its value as tails of the
// innermost scope.
void Gen::addTails(const Node &root) {
  // Its own stack: a body can be thousands of `let`s long (#642).
  std::vector<const Node *> todo{&root};
  while (!todo.empty()) {
    const Node &n = *todo.back();
    todo.pop_back();
    frames_.back().tails.insert(&n);
    switch (n.kind) {
    case NodeKind::LetIn:
      todo.push_back(n.kids[4].get());
      break;
    case NodeKind::Sequence:
      todo.push_back(n.kids[1].get());
      break;
    case NodeKind::If:
      todo.push_back(n.kids[1].get());
      if (n.kids.size() > 2 && n.kids[2]->kind != NodeKind::None)
        todo.push_back(n.kids[2].get());
      break;
    case NodeKind::Match:
      for (size_t i = 1; i < n.kids.size(); ++i)
        todo.push_back(n.kids[i]->kids[1].get());
      break;
    default:
      break;
    }
  }
}

// The first `?` that `n` always evaluates before its tails, in
// evaluation order, or null.
const Node *Gen::hoistable(const Node &root) {
  // A search in evaluation order with its own stack (#642). A `Try` entry
  // marked done is one whose operand held nothing to hoist, so it is the
  // answer itself.
  std::vector<std::pair<const Node *, bool>> todo{{&root, false}};
  while (!todo.empty()) {
    auto [np, tryDone] = todo.back();
    todo.pop_back();
    const Node &n = *np;
    if (tryDone)
      return &n;
    auto push = [&](const Node &k) { todo.emplace_back(&k, false); };
    switch (n.kind) {
    case NodeKind::Try:
      todo.emplace_back(&n, true);
      push(*n.kids[0]);
      continue;
    case NodeKind::LetIn:
      if (n.kids[0]->kids.empty())
        push(*n.kids[3]);
      continue;
    case NodeKind::Sequence:
    case NodeKind::If:
    case NodeKind::Match:
      push(*n.kids[0]);
      continue;
    case NodeKind::For:
      push(*n.kids[2]);
      push(*n.kids[1]);
      continue;
    case NodeKind::Binary:
      if (n.text == "&&" || n.text == "||" || n.text == "==>") {
        push(*n.kids[0]);
        continue;
      }
      break;
    case NodeKind::While:
    case NodeKind::Reading: // its exits stay inside
    case NodeKind::Handle:
    case NodeKind::Defer: // cleanup runs later, and cannot fail
    case NodeKind::Lambda:
    case NodeKind::Quantifier:
    case NodeKind::Assert:
    case NodeKind::Assume:
      continue;
    default:
      break;
    }
    for (auto k = n.kids.rbegin(); k != n.kids.rend(); ++k)
      push(**k);
  }
  return nullptr;
}

bool Gen::hasTry(const Node &root) {
  return syntax::containsNode(
      root, [](const Node &n) { return n.kind == NodeKind::Try; });
}

// A copy of `n` with `target` replaced by `replacement`.
syntax::NodePtr Gen::cloneWith(const Node &n, const Node *target,
                               syntax::NodePtr &replacement) {
  if (&n == target)
    return std::move(replacement);
  auto c = std::make_unique<Node>();
  c->kind = n.kind;
  c->text = n.text;
  c->flags = n.flags;
  c->loc = n.loc;
  for (const syntax::NodePtr &k : n.kids)
    c->kids.push_back(cloneWith(*k, target, replacement));
  for (const syntax::NodePtr &k : n.comments)
    c->comments.push_back(syntax::clone(*k));
  return c;
}

bool Gen::isResultType(Type t) const {
  const sema::Instance *i = t ? types_.instanceOf(t) : nullptr;
  return i && i->generic == "result" && i->args.size() == 2;
}

// A result may not be dropped unexamined (ADR 0028).
bool Gen::mustUse(const TV &v, const Node &at) {
  if (!isResultType(v.type))
    return true;
  fail(at, "this result is never used; pass its error on with '?', or "
           "'match' it");
  return false;
}

std::string Gen::tryMisplaced() const {
  if (!frames_.empty() && frames_.back().loops)
    return "a '?' in a loop body needs a 'handle' on that body for now, "
           "as in 'do step i? handle | e -> () done': its error cannot "
           "leave the loop yet";
  return "this '?' cannot end its scope from here: the scope still needs "
         "a value from the branch, arm or expression it is in; bind it "
         "with 'let' first, or give that part its own 'handle'";
}

// The names that `n` binds: what a handler's arms may not use unless it
// is bound where the error is raised.
void Gen::collectBinds(const Node &root, std::set<std::string> &out) const {
  syntax::preorder(root, [&](const Node &n) {
    if ((n.kind == NodeKind::LetIn || n.kind == NodeKind::PAs ||
         (n.kind == NodeKind::PVar && !types_.isCtorName(n.text))) &&
        n.text != "_")
      out.insert(n.text);
    return true;
  });
}

// A name in `n` that the handled scope binds but that is not bound here,
// where the error is raised. `own` holds the names the arm binds itself.
const Node *Gen::unboundHere(const Node &root, const Frame &f,
                             const std::set<std::string> &own) {
  return firstNode(root, [&](const Node &n) {
    return n.kind == NodeKind::Name && f.binds.count(n.text) &&
           !own.count(n.text) && !lookup(n.text);
  });
}

// The arms of `f`'s handler that take the errors of the `?` at `t`, in
// order, ending at the first catch-all.
std::optional<std::vector<const Node *>> Gen::armsFor(const Node &t, Type err,
                                                      Frame &f) {
  const Node &h = *f.handle;
  std::vector<const sema::Ctor *> ctors = types_.ctorsOf(err);
  std::vector<const Node *> take;
  std::set<std::string> covered;
  bool all = false;
  for (size_t i = 1; i < h.kids.size() && covered.size() < ctors.size(); ++i) {
    const Node &arm = *h.kids[i];
    const Node &pat = corePattern(*arm.kids[0]);
    if (pat.kind == NodeKind::PVar && !types_.isCtorName(pat.text)) {
      take.push_back(&arm);
      all = true;
      break;
    }
    if ((pat.kind == NodeKind::PVar || pat.kind == NodeKind::PCtor) &&
        types_.ctorIn(pat.text, err)) {
      take.push_back(&arm);
      covered.insert(pat.text);
    }
  }
  if (!all && covered.size() < ctors.size()) {
    std::string missing;
    for (const sema::Ctor *c : ctors)
      if (!covered.count(c->name))
        missing += (missing.empty() ? "" : ", ") + c->name;
    fail(t, cat("this '?' can raise ", missing,
                ", which no arm of the "
                "handler at ",
                where(h),
                " takes; add an arm for each, or "
                "a catch-all '| e -> ...'"));
    return std::nullopt;
  }
  for (const Node *arm : take) {
    std::set<std::string> own;
    collectBinds(*arm, own);
    if (const Node *late = unboundHere(*arm->kids[1], f, own)) {
      fail(*late, cat("this arm is reached from the '?' at ", where(t),
                      ", where '", late->text,
                      "' is not bound yet; an "
                      "arm may use only what is bound at every '?' that "
                      "reaches it (ADR 0028)"));
      return std::nullopt;
    }
    f.armsUsed.insert(arm);
  }
  return take;
}

// `n`, a tail of the innermost scope, with `t` the first `?` it
// evaluates.
R Gen::genTry(const Node &n, const Node &t, Type expected) {
  R r = genExpr(*t.kids[0], Type());
  if (!r)
    return r;
  // The first of two runs over `view e` boxes (ADR 0105, views as
  // boxes) does not know which views spill to the heap, whose `widen`
  // returns a result: a `?` after one passes the box on, so that the
  // run still finds every type the function widens. The second run
  // checks the `?`.
  if (options_.viewWidens)
    if (auto rt = mlir::dyn_cast<RecordType>(r->type);
        rt && rt.getName().starts_with("box_view_")) {
      syntax::NodePtr same = syntax::clone(*t.kids[0]);
      const Node &rest = *keep(cloneWith(n, &t, same));
      addTails(rest);
      return genExpr(rest, expected);
    }
  if (!isResultType(r->type))
    return fail(t, cat("'?' passes on the error of a result, but this is ",
                       typeName(r->type)));
  const sema::Instance *inst = types_.instanceOf(r->type);
  Type ok = inst->args[0], err = inst->args[1];
  if (!types_.isVariant(err))
    return fail(t, cat("'?' needs an error type that is a variant, so a "
                       "handler can match it; this result's errors are ",
                       typeName(err)));
  Frame &f = frames_.back();
  ++f.sites;
  std::string hidden = cat("#try", tryCounter_++);
  tryNodes_[hidden] = &t;
  syntax::SourceLoc at = t.loc;
  auto name = [&](const std::string &text, const char *flags) {
    auto x = syntax::makeNode(NodeKind::Name, at, text);
    x->flags = flags;
    return x;
  };
  auto builtin = [&](const char *which, const char *ctor) {
    auto a = syntax::makeNode(NodeKind::Apply, at);
    a->add(name(which, "prelude"));
    a->add(name(hidden, ""));
    a->add(name(ctor, ""));
    return a;
  };

  syntax::NodePtr onErr;
  f.raised = err;
  if (f.fallible) {
    if (!f.handle && !failableResult(t, f, err))
      return std::nullopt;
    onErr = syntax::makeNode(NodeKind::Cleanup, at);
    onErr->flags = "raise";
    onErr->add(name(hidden, ""));
    for (size_t i = f.defers.size(); i-- > 0;)
      onErr->add(syntax::clone(*f.defers[i]));
    if (f.handle)
      onErr->add(armsAssigned(f));
  } else if (!f.handle) {
    // `main` says nothing of its type: it is a result with this error.
    if (!f.result && f.function == kMainResult)
      f.result =
          types_.instantiate("result", {types_.builtin("unit"), err}, at);
    Type fr = f.result;
    if (!fr)
      return fail(t,
                  cat("'?' passes the error on to the caller, so '", f.function,
                      "' needs its return type written, "
                      "as in ': result u8 ",
                      typeName(err), "'"));
    if (!isResultType(fr))
      return fail(t, cat("'?' passes the error on to the caller, but '",
                         f.function, "' returns ", typeName(fr),
                         "; return a result, or give the scope a 'handle'"));
    Type ferr = types_.instanceOf(fr)->args[1];
    if (ferr != err && !inErrorSet(err, ferr))
      return fail(t, cat("this '?' passes on errors of type ", typeName(err),
                         ", but '", f.function, "' returns errors of type ",
                         typeName(ferr), "; add them to its error set, as in '",
                         typeName(ferr), " | ", typeName(err),
                         "', or give the scope a 'handle' that converts "
                         "them"));
    onErr = syntax::makeNode(NodeKind::Apply, at);
    onErr->add(name("Err", ""));
    onErr->add(builtin("#payload", "Err"));
  } else {
    auto arms = armsFor(t, err, f);
    if (!arms)
      return std::nullopt;
    onErr = syntax::makeNode(NodeKind::Match, at);
    onErr->add(builtin("#payload", "Err"));
    for (const Node *arm : *arms)
      onErr->add(syntax::clone(*arm));
  }

  // Cleanup runs first, innermost first, on the way out (ADR 0028). The
  // error is the `?`'s own immutable payload, read after the cleanup, so
  // no cleanup can change or replace it.
  // The `cleanup` goal says so of each such exit.
  if (!f.fallible && llvm::any_of(f.defers, [](const Node *d) {
        return d->kind != NodeKind::Apply ||
               (d->flags != "drop" && d->flags != "slots");
      })) {
    auto kept = syntax::makeNode(NodeKind::Cleanup, at);
    kept->flags = "keep";
    kept->add(std::move(onErr));
    kept->add(name(hidden, ""));
    onErr = std::move(kept);
  }
  if (!expected && f.function == kMainResult)
    expected = f.result;
  if (!f.fallible)
    for (const Node *d : f.defers) {
      auto seq = syntax::makeNode(NodeKind::Sequence, at);
      seq->add(syntax::clone(*d));
      seq->add(std::move(onErr));
      onErr = std::move(seq);
    }
  raised_[hidden] = r->value;

  syntax::NodePtr okValue = isUnit(ok) ? syntax::makeNode(NodeKind::Unit, at)
                                       : builtin("#payload", "Ok");
  auto ifNode = syntax::makeNode(NodeKind::If, at);
  ifNode->add(builtin("#is", "Ok"));
  ifNode->add(cloneWith(n, &t, okValue));
  ifNode->add(std::move(onErr));
  const Node &chain = *ifNode;
  matchTrees_.push_back(std::move(ifNode)); // diagnostics may point into it
  // What follows the `?` is still a tail: it may raise again.
  addTails(*chain.kids[1]);
  pushScope();
  {
    BindingPtr h = bind(hidden, r->value, r->type, false);
    h->lenders = lendersOf(*t.kids[0]);
    nameArrays(h, *t.kids[0]);
    h->writable = writable(*t.kids[0]);
  }
  R out = genExpr(chain, expected);
  popScope();
  passLenders(n, chain);
  return out;
}

// `defer d; rest`: `d` runs at every exit from `rest` (ADR 0028). Each
// normal exit, the nodes whose value is `rest`'s value, gets a copy of
// `d` after it, and each `?` that leaves the scope runs it before its
// error goes on, so every exit's cleanup is ordinary code there, which
// the verifier walks like the rest.
//
// `defer? d; rest`, for a `d` that can fail, does the same, and the
// errors of its scope become a `cleanup_error` (genFallibleExit).
R Gen::genDefer(const Node &n, Type expected) {
  bool fallible = isFallibleDefer(*n.kids[0]);
  const Node *cleanup = fallible ? n.kids[0].get() : n.kids[0]->kids[0].get();
  if (fallible) {
    if (contract_ || ghost_ || frames_.empty())
      return fail(*n.kids[0], "'defer?' is code, not part of a contract");
    Frame &f = frames_.back();
    if (f.loops)
      return fail(*n.kids[0],
                  "a 'defer?' in a loop body needs a 'handle' on that body, "
                  "as in 'do defer? close f; step i handle | Cleanup c -> "
                  "() done': its error cannot leave the loop");
    if (!f.tails.count(&n))
      return fail(*n.kids[0],
                  "this 'defer?' cannot end its scope from here: the scope "
                  "still needs a value from the part it is in; give that "
                  "part its own 'handle'");
    if (!f.handle && !failableResult(*n.kids[0], f, Type()))
      return std::nullopt;
    if (f.handle) {
      syntax::NodePtr with = syntax::clone(*cleanup);
      with->add(armsAssigned(f));
      cleanup = keep(std::move(with));
    }
  }
  const Node &d = *cleanup;
  if (const Node *t = firstTry(d))
    return fail(*t, "cleanup cannot fail, so a 'defer' cannot pass an "
                    "error on with '?'; 'match' the result there");
  syntax::NodePtr rest = withCleanup(*n.kids[1], d);
  const Node &r = *rest;
  matchTrees_.push_back(std::move(rest)); // diagnostics may point into it
  if (frames_.empty()) {
    R out = genExpr(r, expected);
    passLenders(n, r);
    return out;
  }
  if (frames_.back().tails.count(&n))
    addTails(r);
  frames_.back().defers.push_back(&d);
  R out = genExpr(r, expected);
  frames_.back().defers.pop_back();
  passLenders(n, r);
  return out;
}

const Node *Gen::firstTry(const Node &root) {
  return firstNode(root, [](const Node &n) { return n.kind == NodeKind::Try; });
}

// A copy of `n` with `d` run after each node whose value is `n`'s value.
// An inner `defer`'s cleanup goes inside an outer one's, so they run in
// reverse order of registration.
syntax::NodePtr Gen::withCleanup(const Node &n, const Node &d) {
  auto copy = [&](std::initializer_list<size_t> exits) {
    auto c = std::make_unique<Node>();
    c->kind = n.kind;
    c->text = n.text;
    c->flags = n.flags;
    c->loc = n.loc;
    for (size_t i = 0; i < n.kids.size(); ++i) {
      bool exit = false;
      for (size_t e : exits)
        exit |= e == i;
      c->kids.push_back(exit ? withCleanup(*n.kids[i], d)
                             : syntax::clone(*n.kids[i]));
    }
    for (const syntax::NodePtr &k : n.comments)
      c->comments.push_back(syntax::clone(*k));
    return c;
  };
  switch (n.kind) {
  case NodeKind::LetIn:
    return copy({4});
  case NodeKind::Sequence:
  case NodeKind::Arm:
    return copy({1});
  // An exit: an inner cleanup runs right after its value, before the
  // cleanups registered earlier.
  case NodeKind::Cleanup: {
    auto c = copy({});
    c->kids.insert(c->kids.begin() + 1, syntax::clone(d));
    return c;
  }
  case NodeKind::If:
    if (n.kids.size() > 2 && n.kids[2]->kind != NodeKind::None)
      return copy({1, 2});
    break;
  case NodeKind::Match: {
    auto c = copy({});
    for (size_t i = 1; i < n.kids.size(); ++i)
      c->kids[i] = withCleanup(*n.kids[i], d);
    return c;
  }
  default:
    break;
  }
  auto c = syntax::makeNode(NodeKind::Cleanup, n.loc);
  c->add(syntax::clone(n));
  c->add(syntax::clone(d));
  return c;
}

// The handler's arms of `f`, beside an exit that chooses among them only
// when it is generated (genFallibleExit): the branches around the exit
// are asked before then which locals they assign.
syntax::NodePtr Gen::armsAssigned(const Frame &f) {
  auto arms = syntax::makeNode(NodeKind::Cleanup, f.handle->loc);
  arms->flags = "arms";
  for (size_t i = 1; i < f.handle->kids.size(); ++i)
    arms->add(syntax::clone(*f.handle->kids[i]->kids[1]));
  return arms;
}

// Whether the function of the frame `f`, whose scope has a `defer?` or
// passes the error type `err` on out of one, returns a `result` whose
// errors are a `cleanup_error` that takes `err`.
bool Gen::failableResult(const Node &at, const Frame &f, Type err) {
  std::string e = err ? typeName(err) : "e";
  auto wants = [&](const std::string &what) {
    fail(at,
         cat("a scope with a 'defer?' ends with 'Err' when a cleanup fails, "
             "so '",
             f.function, "' must return 'result t (cleanup_error ", e, " ",
             f.fallible > 1 ? "(result unit c1, .., result unit cn)" : "c",
             ")', where c is what the cleanup fails with",
             f.fallible > 1 ? ", in the order the cleanups run" : "",
             ", or the scope needs a 'handle'; ", what));
    return false;
  };
  if (!f.result)
    return wants("its return type is not written");
  const sema::Instance *set =
      isResultType(f.result)
          ? types_.instanceOf(types_.instanceOf(f.result)->args[1])
          : nullptr;
  if (!set || set->generic != "cleanup_error")
    return wants(cat("it returns ", typeName(f.result)));
  if (err && err != set->args[0] && !inErrorSet(err, set->args[0]))
    return wants(cat("its errors are ", typeName(set->args[0])));
  return true;
}

// The goal that the error the `?` bound to `hidden` raised is the one
// that goes on after the cleanup, scalar by scalar.
void Gen::errorKeptGoal(Location l, Value raised, Value now) {
  Value same = boolConst(l, true);
  std::function<void(Value, Value)> compare = [&](Value a, Value c) {
    auto rt = mlir::dyn_cast<RecordType>(a.getType());
    if (rt) {
      for (auto [name, t] : llvm::zip(rt.getFieldNames(), rt.getFieldTypes()))
        compare(create<FieldOp>(l, t, a, name), create<FieldOp>(l, t, c, name));
      return;
    }
    if (mlir::isa<IntType>(a.getType()))
      same =
          create<mlir::arith::AndIOp>(l, same, cmp(l, CmpPredicate::eq, a, c));
  };
  compare(raised, now);
  auto o = create<contract::ObligationOp>(l, contract::ObligationKind::cleanup,
                                          same);
  o->setAttr("pia.claim",
             b_.getStringAttr("the cleanup keeps the error in flight"));
}

// The arms of the frame's handler that take `kind`, one of
// `cleanup_error`'s constructors, as a match on its payload, the local
// `payload`: `| Failed Missing -> a | Failed e -> b` as `| Missing -> a
// | e -> b`. An arm that takes every error binds the whole value, made
// with the type `whole`. Null after an error.
syntax::NodePtr Gen::armsOfCleanup(const Node &at, Frame &f,
                                   const std::string &kind,
                                   const std::string &payload,
                                   const std::string &whole) {
  const Node &h = *f.handle;
  auto m = syntax::makeNode(NodeKind::Match, at.loc);
  m->add(syntax::makeNode(NodeKind::Name, at.loc, payload));
  bool all = false;
  for (size_t i = 1; i < h.kids.size() && !all; ++i) {
    const Node &arm = *h.kids[i];
    const Node &pat = corePattern(*arm.kids[0]);
    bool any = pat.kind == NodeKind::PVar && !types_.isCtorName(pat.text);
    if (!any && (pat.text != kind || pat.kids.size() != 1))
      continue;
    std::set<std::string> own;
    collectBinds(arm, own);
    if (const Node *late = unboundHere(*arm.kids[1], f, own)) {
      fail(*late, cat("this arm is reached from the exit at ", where(at),
                      ", where '", late->text,
                      "' is not bound; an arm may use only what is bound at "
                      "every exit that reaches it (ADR 0028)"));
      return nullptr;
    }
    f.armsUsed.insert(&arm);
    syntax::NodePtr body = syntax::clone(*arm.kids[1]);
    // `e -> ..` and `Failed x as e -> ..` name the whole error.
    std::string named = arm.kids[0]->kind == NodeKind::PAs
                            ? arm.kids[0]->text
                            : (any && pat.text != "_" ? pat.text : "");
    if (!named.empty()) {
      if (whole.empty()) {
        fail(*arm.kids[0],
             cat("no '?' before this exit says what '", named,
                 "' failed with, so its type is unknown there; add an arm "
                 "'| Cleanup c -> ...' before it"));
        return nullptr;
      }
      auto value = syntax::makeNode(NodeKind::Apply, at.loc);
      value->add(syntax::makeNode(NodeKind::Name, at.loc, kind));
      value->add(syntax::makeNode(NodeKind::Name, at.loc, payload));
      body = letOf(named, whole, std::move(value), std::move(body),
                   arm.kids[0]->loc);
    }
    auto a = syntax::makeNode(NodeKind::Arm, arm.loc);
    a->add(any ? syntax::makeNode(NodeKind::PVar, pat.loc, "_")
               : syntax::clone(*pat.kids[0]));
    a->add(std::move(body));
    const Node &inner = *a->kids[0];
    all =
        any || (inner.kind == NodeKind::PVar && !types_.isCtorName(inner.text));
    m->add(std::move(a));
  }
  if (m->kids.size() == 1) {
    fail(at,
         cat("this exit can raise ", kind, ", which no arm of the handler at ",
             where(h), " takes; add an arm '| ", kind,
             " x -> ...', or a catch-all '| _ -> ...'"));
    return nullptr;
  }
  return m;
}

// `let name : type = value in body`, for a type the scope names.
syntax::NodePtr Gen::letOf(const std::string &name, const std::string &type,
                           syntax::NodePtr value, syntax::NodePtr body,
                           syntax::SourceLoc at) {
  auto let = syntax::makeNode(NodeKind::LetIn, at, name);
  let->add(syntax::makeNode(NodeKind::Params, at));
  Node *ret = let->add(syntax::makeNode(NodeKind::RetAnnot, at));
  Node *annot = ret->add(syntax::makeNode(NodeKind::Annot, at));
  annot->add(syntax::makeNode(NodeKind::Modifiers, at));
  annot->add(syntax::makeNode(NodeKind::TypeName, at, type));
  annot->add(syntax::makeNode(NodeKind::None, at));
  ret->add(syntax::makeNode(NodeKind::Attrs, at));
  let->add(syntax::makeNode(NodeKind::Contracts, at));
  let->add(std::move(value));
  let->add(std::move(body));
  return let;
}

// An exit from a scope with a `defer?`: a normal one, whose first child
// is the exit's value, or a `raise`, whose first child names the result
// that a `?` found to be `Err`. Every cleanup registered so far runs,
// innermost first, and what each `defer?` returned is kept. Then:
//
//                    no cleanup failed    one did
//   a value          the value            Cleanup c
//   an error e       Failed e             Both { error = e; cleanup = c }
//
// `c` is the one `defer?`'s error, or, in a scope with several, the
// tuple of what each returned, in the order they run, with `Ok` for one
// not registered yet. So no error is lost, and none is allocated for.
R Gen::genFallibleExit(const Node &n, Type expected) {
  using syntax::makeNode;
  Frame &f = frames_.back();
  bool raise = n.flags == "raise";
  syntax::SourceLoc at = n.loc;
  std::string id = std::to_string(tryCounter_++);
  pushScope();
  struct Pop {
    Gen &g;
    bool types = false;
    ~Pop() {
      if (types)
        g.types_.popTypeScope();
      g.popScope();
    }
  } pop{*this};
  std::string value = raise ? n.kids[0]->text : cat("#exit", id);
  bool noValue = false;
  Type valueType = expected;
  if (!raise) {
    R v = genExpr(*n.kids[0], expected);
    if (!v)
      return v;
    if (!(noValue = isUnit(v->type))) {
      BindingPtr b = bind(value, v->value, v->type, false);
      b->lenders = lendersOf(*n.kids[0]);
      b->writable = writable(*n.kids[0]);
    }
    valueType = v->type;
  }
  std::vector<std::string> ran;
  std::vector<Type> ranTypes, errors;
  for (size_t i = 1; i < n.kids.size(); ++i) {
    if (n.kids[i]->flags == "arms")
      continue;
    bool fallible = isFallibleDefer(*n.kids[i]);
    const Node &d = fallible ? *n.kids[i]->kids[0] : *n.kids[i];
    R c = genExpr(d, Type());
    if (!c)
      return c;
    if (!fallible) {
      if (!isUnit(c->type))
        return fail(d, notUnit(c->type));
      continue;
    }
    const sema::Instance *inst =
        isResultType(c->type) ? types_.instanceOf(c->type) : nullptr;
    if (!inst || !isUnit(inst->args[0]))
      return fail(d, cat("a 'defer?' runs a cleanup that can fail, so its "
                         "expression must have type 'result unit c', but "
                         "this has type ",
                         typeName(c->type),
                         isUnit(c->type) ? "; use 'defer'" : ""));
    ran.push_back(cat("#ran", id, "_", ran.size()));
    bind(ran.back(), c->value, c->type, false);
    ranTypes.push_back(c->type);
    errors.push_back(inst->args[1]);
  }
  auto nameOf = [&](const std::string &text) {
    return makeNode(NodeKind::Name, at, text);
  };
  auto builtin = [&](const char *which, const std::string &of,
                     const char *ctor) {
    auto a = makeNode(NodeKind::Apply, at);
    a->add(makeNode(NodeKind::Name, at, which))->flags = "prelude";
    a->add(nameOf(of));
    a->add(nameOf(ctor));
    return a;
  };
  auto apply = [&](const char *ctor, syntax::NodePtr arg) {
    auto a = makeNode(NodeKind::Apply, at);
    a->add(nameOf(ctor));
    a->add(std::move(arg));
    return a;
  };
  // The cleanups not registered yet have the later-run places before
  // them empty: an inner `defer?` runs first.
  size_t missing = f.fallible - ran.size();
  auto failure = [&]() -> syntax::NodePtr {
    if (f.fallible == 1)
      return builtin("#payload", ran[0], "Err");
    auto t = makeNode(NodeKind::RecordLit, at);
    t->flags = "tuple";
    for (size_t i = 0; i < f.fallible; ++i) {
      Node *k = t->add(makeNode(NodeKind::FieldInit, at, cat("_", i)));
      k->add(i < missing ? apply("Ok", makeNode(NodeKind::Unit, at))
                         : nameOf(ran[i - missing]));
    }
    return t;
  };
  auto both = [&](syntax::NodePtr error) {
    auto rec = makeNode(NodeKind::RecordLit, at);
    rec->add(makeNode(NodeKind::FieldInit, at, "error"))->add(std::move(error));
    rec->add(makeNode(NodeKind::FieldInit, at, "cleanup"))->add(failure());
    return rec;
  };
  auto armOf = [&](Node &m, const char *ctor, const std::string &payload,
                   syntax::NodePtr body) {
    Node *a = m.add(makeNode(NodeKind::Arm, at));
    Node *p = a->add(makeNode(NodeKind::PCtor, at, ctor));
    p->add(makeNode(NodeKind::PVar, at, payload));
    a->add(std::move(body));
  };

  // What the exit gives when no cleanup failed, and when one did.
  syntax::NodePtr clean, failed;
  if (raise) {
    Value now =
        create<FieldOp>(loc(n), types_.instanceOf(lookup(value)->type)->args[1],
                        lookup(value)->value, b_.getStringAttr("Err"));
    if (!f.defers.empty())
      errorKeptGoal(loc(n),
                    create<FieldOp>(loc(n), now.getType(), raised_[value],
                                    b_.getStringAttr("Err")),
                    now);
  }
  if (!f.handle) {
    Type set = types_.instanceOf(f.result)->args[1];
    Type wants = types_.instanceOf(set)->args[1];
    if (!cleanupTypes(n, f, wants, ranTypes, errors, missing))
      return std::nullopt;
    if (raise) {
      clean = apply("Err", apply("Failed", builtin("#payload", value, "Err")));
      if (!ran.empty())
        failed = apply("Err",
                       apply("Both", both(builtin("#payload", value, "Err"))));
    } else {
      clean = nameOf(value);
      // The scope's own `Err (Failed e)` keeps `e` beside the cleanup's
      // error. One that already holds a cleanup's would lose it.
      auto inner = makeNode(NodeKind::Match, at);
      std::string own = cat("#own_error", id);
      inner->add(nameOf(own));
      armOf(*inner, "Failed", cat(own, "f"),
            apply("Err", apply("Both", both(nameOf(cat(own, "f"))))));
      for (const char *ctor : {"Cleanup", "Both"}) {
        auto lost = makeNode(NodeKind::Cleanup, at);
        lost->flags = "lost";
        armOf(*inner, ctor, "_", std::move(lost));
      }
      failed = makeNode(NodeKind::Match, at);
      failed->add(nameOf(value));
      Node *ok = failed->add(makeNode(NodeKind::Arm, at));
      if (isUnit(types_.instanceOf(f.result)->args[0])) {
        ok->add(makeNode(NodeKind::PVar, at, "Ok"));
      } else {
        Node *p = ok->add(makeNode(NodeKind::PCtor, at, "Ok"));
        p->add(makeNode(NodeKind::PVar, at, "_"));
      }
      ok->add(apply("Err", apply("Cleanup", failure())));
      armOf(*failed, "Err", own, std::move(inner));
    }
    valueType = f.result;
  } else {
    // The handler's arms, for this exit's own types.
    Type c;
    if (!ran.empty()) {
      if (f.fallible == 1) {
        c = errors[0];
      } else {
        std::vector<Type> all(missing, ranTypes[0]);
        all.insert(all.end(), ranTypes.begin(), ranTypes.end());
        c = types_.instantiate(cat("__pia_tuple", f.fallible), all, at);
        if (!c)
          return std::nullopt;
      }
    }
    std::string whole;
    std::map<std::string, Type> names;
    if (c)
      names[cat("#failure", id)] = c;
    if (c && f.raised) {
      Type args[] = {f.raised, c};
      whole = cat("#whole", id);
      names[whole] = types_.instantiate("cleanup_error", args, at);
      names[cat("#both", id)] = types_.instantiate("cleanup_both", args, at);
    }
    types_.pushTypeScope(names);
    pop.types = true;
    std::string part = cat("#part", id);
    if (raise) {
      std::string e = cat("#error", id);
      BindingPtr h = lookup(value);
      Type et = types_.instanceOf(h->type)->args[1];
      BindingPtr b = bind(
          e, create<FieldOp>(loc(n), et, h->value, b_.getStringAttr("Err")), et,
          false);
      b->lenders = h->lenders;
      b->writable = h->writable;
      clean = armsOfCleanup(n, f, "Failed", e, whole);
      if (!clean)
        return std::nullopt;
      if (!ran.empty()) {
        failed = armsOfCleanup(n, f, "Both", part, whole);
        if (!failed)
          return std::nullopt;
        failed = letOf(part, cat("#both", id), both(nameOf(e)),
                       std::move(failed), at);
      }
    } else {
      clean = noValue ? makeNode(NodeKind::Unit, at) : nameOf(value);
      failed = armsOfCleanup(n, f, "Cleanup", part, whole);
      if (!failed)
        return std::nullopt;
      failed =
          letOf(part, cat("#failure", id), failure(), std::move(failed), at);
    }
  }
  syntax::NodePtr chain = std::move(clean);
  if (failed) {
    // Whether any failed, from the last back.
    syntax::NodePtr any = builtin("#is", ran.back(), "Err");
    for (size_t i = ran.size() - 1; i-- > 0;) {
      auto either = makeNode(NodeKind::If, at);
      either->add(builtin("#is", ran[i], "Err"));
      either->add(makeNode(NodeKind::BoolLit, at, "true"));
      either->add(std::move(any));
      any = std::move(either);
    }
    auto choose = makeNode(NodeKind::If, at);
    choose->add(std::move(any));
    choose->add(std::move(failed));
    choose->add(std::move(chain));
    chain = std::move(choose);
  }
  const Node &made = *keep(std::move(chain));
  R out = genExpr(made, valueType);
  passLenders(n, made);
  return out;
}

// Whether the function's `cleanup_error e wants` holds what the cleanups
// at the exit `n` can fail with.
bool Gen::cleanupTypes(const Node &n, const Frame &f, Type wants,
                       const std::vector<Type> &ran,
                       const std::vector<Type> &errors, size_t missing) {
  if (ran.empty())
    return true;
  auto mismatch = [&](const std::string &has) {
    fail(n, cat("the errors of '", f.function, "' keep a failed cleanup as ",
                typeName(wants), ", but ", has));
    return false;
  };
  if (f.fallible == 1) {
    if (errors[0] == wants || inErrorSet(errors[0], wants))
      return true;
    return mismatch(
        cat("this scope's 'defer?' fails with ", typeName(errors[0])));
  }
  const sema::Instance *t = types_.instanceOf(wants);
  if (!t || t->generic != cat("__pia_tuple", f.fallible))
    return mismatch(cat("this scope has ", f.fallible,
                        " 'defer?'s: write a tuple of their results, in the "
                        "order they run, the last registered first"));
  for (size_t i = 0; i < ran.size(); ++i)
    if (t->args[missing + i] != ran[i])
      return mismatch(cat("the 'defer?' that runs in place ", missing + i + 1,
                          " returns ", typeName(ran[i])));
  return true;
}

std::string Gen::notUnit(Type t) {
  return cat("a 'defer' runs only for its effect, so its expression "
             "must have type unit, but this has type ",
             typeName(t));
}

// An exit from a `defer`'s scope: its value, then the cleanup.
R Gen::genCleanup(const Node &n, Type expected) {
  if (n.flags == "keep") {
    BindingPtr h = lookup(n.kids[1]->text);
    Location l = loc(n);
    Type e = types_.instanceOf(h->type)->args[1];
    errorKeptGoal(
        l, create<FieldOp>(l, e, raised_[h->name], b_.getStringAttr("Err")),
        create<FieldOp>(l, e, h->value, b_.getStringAttr("Err")));
    R v = genExpr(*n.kids[0], expected);
    passLenders(n, *n.kids[0]);
    return v;
  }
  if (n.flags == "lost") {
    auto o = create<contract::ObligationOp>(
        loc(n), contract::ObligationKind::cleanup, boolConst(loc(n), false));
    o->setAttr("pia.claim",
               b_.getStringAttr("no earlier cleanup's error is lost"));
    // Proved unreachable; the exit's type still wants a value.
    Value d = defaultValue(loc(n), expected);
    if (!d)
      return fail(n, cat("cannot build a value of ", typeName(expected)));
    return TV{d, expected};
  }
  if (n.flags == "raise" || llvm::any_of(n.kids, [](const NodePtr &k) {
        return isFallibleDefer(*k);
      }))
    return genFallibleExit(n, expected);
  R v = genExpr(*n.kids[0], expected);
  if (!v)
    return v;
  for (size_t i = 1; i < n.kids.size(); ++i) {
    R c = genExpr(*n.kids[i], Type());
    if (!c)
      return c;
    if (!isUnit(c->type))
      return fail(*n.kids[i], notUnit(c->type));
  }
  return v;
}

// `body handle | p -> e ...`: the body with its `?`s handled here.
R Gen::genHandle(const Node &n, Type expected) {
  if (frames_.empty())
    return fail(n, "'handle' is only supported in a function body for now");
  for (size_t i = 1; i < n.kids.size(); ++i)
    if (hasTry(*n.kids[i]->kids[1]))
      return fail(*n.kids[i]->kids[1],
                  "a '?' inside a handler arm is not supported yet; "
                  "'match' the result there instead");
  Frame f;
  f.handle = &n;
  f.result = frames_.back().result;
  f.function = frames_.back().function;
  f.fallible = fallibleDefers(*n.kids[0]);
  collectBinds(*n.kids[0], f.binds);
  frames_.push_back(std::move(f));
  addTails(*n.kids[0]);
  R r = genExpr(*n.kids[0], expected);
  Frame done = std::move(frames_.back());
  frames_.pop_back();
  if (!r)
    return r;
  if (!done.sites && !done.fallible)
    return fail(n, "nothing in this scope passes an error on with '?', so "
                   "its handler is never used");
  for (size_t i = 1; i < n.kids.size(); ++i) {
    const Node &arm = *n.kids[i];
    if (done.armsUsed.count(&arm))
      continue;
    const Node &pat = corePattern(*arm.kids[0]);
    if (pat.kind == NodeKind::PVar && !types_.isCtorName(pat.text))
      return fail(pat, "this arm is never reached: earlier arms take every "
                       "error the '?'s in its scope can raise");
    return fail(pat, cat("this arm is never reached: no '?' in its scope can "
                         "raise '",
                         pat.text,
                         "' before an earlier arm "
                         "takes it"));
  }
  return r;
}

} // namespace pia::irgen
