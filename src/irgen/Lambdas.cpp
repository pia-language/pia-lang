// Gen's methods for lambdas, closures and higher-order calls.
#include "irgen/Gen.h"

namespace pia::irgen {

// `() -> t` takes nothing, as `let f () : t` does, so its `()` is no
// parameter.
Gen::Arrow Gen::arrowOf(const Node &type) {
  Arrow a;
  const Node *cur = &type;
  for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get()) {
    a.domains.push_back(cur->kids[0].get());
    if (cur->kids.size() > 2)
      a.contracts = cur->kids[2].get();
  }
  a.result = cur;
  if (!a.domains.empty()) {
    const Node &first = *a.domains[0];
    a.effectful =
        !first.kids.empty() && sema::hasModifier(first.kids[0]->text, "inout");
    if (a.domains.size() == 1 && sema::isUnitDomain(first))
      a.domains.clear();
  }
  return a;
}

// Whether the parameter `d` of a function type is unit, written `()` or
// `unit`. It has no value, so no function's parameter is one.
bool Gen::takesUnit(const Node &d) {
  return d.kids[1]->kind == NodeKind::UnitType ||
         (d.kids[1]->kind == NodeKind::TypeName && d.kids[1]->text == "unit");
}

// Whether `arrow` is `() -> t`, the type of a function that takes
// nothing, as `let f () : t` does (#1109).
bool Gen::takesNothing(const Node &arrow) {
  const Node &d = *arrow.kids[0];
  return d.text.empty() && d.kids[1]->kind == NodeKind::UnitType &&
         d.kids[0]->text.empty() && arrow.kids[1]->kind != NodeKind::ArrowType;
}

std::string Gen::placeOf(const Node &n) const {
  return cat(llvm::sys::path::filename(file_.getValue()).str(), ":", n.loc.line,
             ":", n.loc.column);
}

// A lambda in a contract is named by what it says, not where, so the
// same lambda written in a cost clause, a loop invariant and a lemma call
// is one closure type, and the spec functions over it, such as
// `Pia.Math.Cost.total n f`, are the same function at each (ADR 0128,
// rung A). lambdaText is what it says, kind by kind.
std::string Gen::lambdaText(const Node &lam) {
  std::string text;
  std::function<void(const Node &)> write = [&](const Node &n) {
    text += cat("(", static_cast<int>(n.kind), " ", n.text, " ", n.flags);
    for (const NodePtr &k : n.kids) {
      if (k)
        write(*k);
      else
        text += "_";
    }
    text += ")";
  };
  write(lam);
  return text;
}

// The counter a contract lambda reads `cost of` under: its cost clause's
// or `spent` predicate's, else the function's only counter, else the
// one counter the same text was already read under, as in a lemma call
// repeating an invariant's lambda (ADR 0128, rung A).
std::string Gen::lambdaCounterFor(const Node &lam) const {
  if (!costCounter_.empty())
    return costCounter_;
  if (costs_.size() == 1 && !costs_[0].param)
    return costs_[0].name;
  auto it = lambdaCounters_.find(lambdaText(lam));
  if (it != lambdaCounters_.end() && it->second.size() == 1)
    return *it->second.begin();
  return "";
}

// Where a lambda is, for its symbol: its line and column, or in a
// contract its text and counter, so that the same text under two
// counters is two lambdas.
std::string Gen::lambdaPlace(const Node &lam) {
  if (!contract_ && !ghost_)
    return placeOf(lam);
  std::string text = lambdaText(lam);
  std::string counter = lambdaCounterFor(lam);
  if (!counter.empty())
    lambdaCounters_[text].insert(counter);
  text += cat("|", counter);
  return cat(llvm::sys::path::filename(file_.getValue()).str(), ":",
             llvm::utohexstr(llvm::xxh3_64bits(text)));
}

// The symbol of the function a lambda becomes, `lambda@f.pia:12:9`, or
// the name of its closure type when it captures. One lambda in the
// source is a different function in each copy of the body around it: a
// specialisation of a higher-order function names its own argument where
// the lambda names the function's parameter, an instance of a generic
// has its own types, and a proof captures a stand-in where neither does
// (#1700). What it says and the types it reads tell the copies apart,
// and each after the first is numbered, `lambda@f.pia:12:9#2`. One made
// for a proof over stand-ins is `lambda@f.pia:12:9#over`, so what runs
// keeps the plain name.
std::string Gen::lambdaName(const Node &lam, const Arrow *arrow,
                            const std::vector<std::string> &typeParams,
                            const std::map<std::string, Type> &bound,
                            const Captures *caps) {
  std::string base = cat("lambda@", lambdaPlace(lam));
  std::string key = lambdaText(lam);
  if (!contract_ && !ghost_)
    key += cat("|", adlModule_);
  // A proof's copy may name another's, such as a `let`-bound lambda.
  bool over = llvm::StringRef(key).contains("#over");
  auto reads = [&](llvm::StringRef what, Type t) {
    if (!t)
      return;
    key += cat("|", what, "=",
               reinterpret_cast<uintptr_t>(t.getAsOpaquePointer()));
    over |= valueStandIns_.contains(t) || mentionsStandIn(t);
  };
  // The type parameters it names.
  std::set<std::string> named;
  syntax::preorder(lam, [&](const Node &n) {
    if (!n.text.empty() && named.insert(n.text).second)
      reads(n.text, types_.scoped(n.text));
    return true;
  });
  // The types it leaves to the parameter it is passed for.
  auto left = [&](llvm::StringRef what, const Node &type) {
    if (!mentionsUnbound(type, typeParams, bound))
      reads(what, quietly([&] { return resolveUnder(type, bound); }));
  };
  if (arrow) {
    size_t i = 0;
    bool ret = false;
    for (const NodePtr &k : lam.kids) {
      ret |= k->kind == NodeKind::RetAnnot;
      if (k->kind != NodeKind::LParam)
        continue;
      bool typed = k->kids.size() > 1 && k->kids[1]->kind == NodeKind::Annot;
      if (!typed && i < arrow->domains.size())
        left(cat("arg#", i), *arrow->domains[i]->kids[1]);
      ++i;
    }
    if (!ret)
      left("result#", *arrow->result);
  }
  if (caps)
    for (const Capture &c : *caps)
      reads(cat(c.mode, " ", c.name), c.binding->type);
  if (caps)
    key += "|closure";
  LambdaCopies &copies = lambdaCopies_[base];
  auto [it, fresh] = copies.names.try_emplace(key);
  if (fresh) {
    unsigned n = over ? ++copies.over : ++copies.plain;
    it->second = cat(base, over ? "#over" : "");
    if (n > 1)
      it->second += over ? cat(n) : cat("#", n);
  }
  return it->second;
}

NodePtr Gen::annotOf(const Node &type, syntax::SourceLoc at) {
  if (type.kind == NodeKind::Annot)
    return syntax::clone(type);
  auto annot = syntax::makeNode(NodeKind::Annot, at);
  annot->add(syntax::makeNode(NodeKind::Modifiers, at));
  annot->add(syntax::clone(type));
  annot->add(syntax::makeNode(NodeKind::None, at));
  return annot;
}

NodePtr Gen::retAnnotNode(NodePtr annot, syntax::SourceLoc at) {
  auto ret = syntax::makeNode(NodeKind::RetAnnot, at);
  ret->add(std::move(annot));
  ret->add(syntax::makeNode(NodeKind::Attrs, at));
  return ret;
}

void Gen::relocateTree(Node &root, syntax::SourceLoc at) {
  syntax::preorder(root, [&](Node &n) {
    n.loc = at;
    return true;
  });
}

// Adds the contracts of `arrow` of kind `kind` to `to`, with the
// arrow's parameter names renamed. With `at`, they are placed there, so
// that a failure points at the argument that does not meet them.
void Gen::arrowContracts(const Arrow &arrow, NodeKind kind,
                         const std::map<std::string, std::string> &rename,
                         Node &to, std::optional<syntax::SourceLoc> at) {
  if (!arrow.contracts)
    return;
  for (const NodePtr &c : arrow.contracts->kids) {
    // Its cost bounds go with what it ensures, and what it tells, which is
    // read at entry, with what it requires.
    if (c->kind != kind &&
        !(kind == NodeKind::Ensures && c->kind == NodeKind::Costs) &&
        !(kind == NodeKind::Requires && c->kind == NodeKind::Tells))
      continue;
    NodePtr copy = syntax::clone(*c);
    if (at)
      relocateTree(*copy, *at);
    renameNames(*copy, rename, nullptr);
    if (copy->kids[0]->kind == NodeKind::Name)
      if (auto it = rename.find(copy->kids[0]->text); it != rename.end())
        copy->kids[0]->text = it->second;
    to.add(std::move(copy));
  }
}

// Makes the function a lambda stands for, once per lambda, and returns
// its symbol. `arrow` is the type it is passed as, or null when a `let`
// binds it. Its precondition is the arrow's, its own `requires` are
// asserted at the start of its body, so they must follow from the
// arrow's, and its postconditions are its own and the arrow's.
std::optional<std::string>
Gen::liftLambda(const Node &lam, const Arrow *arrow,
                const std::vector<std::string> &typeParams,
                const std::string &what, const Captures *caps,
                const std::map<std::string, Type> *bound) {
  static const std::map<std::string, Type> none;
  if (!bound)
    bound = &none;
  // A lambda that captures is the `apply` of its closure type, whose
  // first parameter holds the captures (ADR 0044, section 6).
  std::string closureType = lambdaName(lam, arrow, typeParams, *bound, caps);
  std::string symbol = caps ? cat("apply[", closureType, "]") : closureType;
  if (sigs_.count(symbol))
    return symbol;
  syntax::SourceLoc at = lam.loc;
  std::vector<const Node *> lparams;
  const Node *ret = nullptr, *contracts = nullptr;
  for (size_t i = 0; i + 1 < lam.kids.size(); ++i) {
    const Node &k = *lam.kids[i];
    if (k.kind == NodeKind::LParam)
      lparams.push_back(&k);
    else if (k.kind == NodeKind::RetAnnot)
      ret = &k;
    else if (k.kind == NodeKind::Contracts)
      contracts = &k;
  }
  // `let () => e` takes nothing.
  if (lparams.size() == 1 && lparams[0]->kids[0]->kind == NodeKind::Unit)
    lparams.clear();
  if (arrow && lparams.size() != arrow->domains.size()) {
    fail(lam, cat("this lambda takes ", plural(lparams.size(), "parameter"),
                  ", but ", what, " takes ",
                  plural(arrow->domains.size(), "argument"),
                  "; partial application comes later (ADR 0044, step 7)"));
    return std::nullopt;
  }
  auto item = syntax::makeNode(NodeKind::LetItem, at, caps ? "apply" : symbol);
  Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
  if (caps) {
    Node *self = params->add(syntax::makeNode(NodeKind::Param, at, kSelf));
    self->add(
        annotOf(*syntax::makeNode(NodeKind::TypeName, at, closureType), at));
    // A referenced capture is written through the closure, which the
    // call threads back to the caller.
    if (effectful(*caps)) {
      self->kids[0]->kids[0]->text = "inout mutable";
      effectful_.insert(symbol);
    }
  }
  // The captures its body takes over (#1866).
  std::vector<const Capture *> given;
  std::map<std::string, std::string> rename;
  // A lambda bound by `let` with untyped parameters is generic: each
  // untyped parameter has an implicit type parameter (ADR 0044, section
  // 2). Explicit ones, `(t : type where Ord t)`, are kept as written.
  std::vector<std::string> generics;
  for (size_t i = 0; i < lparams.size(); ++i) {
    const Node &lp = *lparams[i];
    const Node &pat = *lp.kids[0];
    bool typed = lp.kids.size() > 1 && lp.kids[1]->kind == NodeKind::Annot;
    if (pat.kind != NodeKind::PVar) {
      fail(lp, "a lambda's parameter must be a name for now, as in "
               "'let (x : u8) => x > 3'");
      return std::nullopt;
    }
    Node *p = params->add(syntax::makeNode(NodeKind::Param, lp.loc, pat.text));
    if (typed && lp.kids[1]->kids[1]->kind == NodeKind::TypeKind) {
      if (arrow || caps) {
        fail(lp, "a lambda with type parameters can only be bound by "
                 "'let' for now");
        return std::nullopt;
      }
      p->add(syntax::clone(*lp.kids[1]));
      generics.push_back(pat.text);
      continue;
    }
    if (typed) {
      p->add(syntax::clone(*lp.kids[1]));
    } else if (arrow) {
      // Its type comes from the parameter's type, with the type
      // parameters the other arguments bound.
      const Node &dom = *arrow->domains[i];
      if (mentionsUnbound(*dom.kids[1], typeParams, *bound)) {
        fail(lp, cat("cannot tell the type of '", pat.text, "' from ", what,
                     "; give it, as in '(", pat.text, " : u8)'"));
        return std::nullopt;
      }
      Type t = resolveUnder(*dom.kids[1], *bound);
      if (!t)
        return std::nullopt;
      p->add(
          annotOf(*syntax::makeNode(NodeKind::TypeName, lp.loc,
                                    typeAlias(t, cat(symbol, "#", pat.text))),
                  lp.loc));
    } else if (caps) {
      fail(lp, "a lambda that captures needs its parameters' types for "
               "now, as in 'let (x : u8) => x < lim'");
      return std::nullopt;
    } else {
      // An implicit type parameter, `x#type`.
      std::string t = cat(pat.text, "#type");
      Node *tp = params->kids
                     .insert(params->kids.end() - 1,
                             syntax::makeNode(NodeKind::Param, lp.loc, t))
                     ->get();
      auto annot = syntax::makeNode(NodeKind::Annot, lp.loc);
      annot->add(syntax::makeNode(NodeKind::Modifiers, lp.loc));
      annot->add(syntax::makeNode(NodeKind::TypeKind, lp.loc));
      annot->add(syntax::makeNode(NodeKind::None, lp.loc));
      tp->add(std::move(annot));
      p = params->kids.back().get();
      p->add(annotOf(*syntax::makeNode(NodeKind::TypeName, lp.loc, t), lp.loc));
      generics.push_back(t);
    }
    if (arrow && !arrow->domains[i]->text.empty())
      rename[arrow->domains[i]->text] = pat.text;
  }
  if (ret) {
    item->add(syntax::clone(*ret));
  } else if (arrow && !mentionsUnbound(*arrow->result, typeParams, *bound)) {
    Type t = resolveUnder(*arrow->result, *bound);
    if (!t)
      return std::nullopt;
    item->add(retAnnotNode(
        annotOf(*syntax::makeNode(NodeKind::TypeName, at,
                                  typeAlias(t, cat(symbol, "#result"))),
                at),
        at));
  } else {
    // Inferred from the body, which is generated on its own first.
    item->add(syntax::makeNode(NodeKind::None, at));
  }
  Node *cs = item->add(syntax::makeNode(NodeKind::Contracts, at));
  if (arrow)
    arrowContracts(*arrow, NodeKind::Requires, rename, *cs);
  std::vector<const Node *> asserted;
  if (contracts)
    for (const NodePtr &c : contracts->kids) {
      if (c->kind == NodeKind::Requires) {
        asserted.push_back(c->kids[0].get());
      } else if (c->kind == NodeKind::Ensures) {
        cs->add(syntax::clone(*c));
      } else {
        fail(*c, "a lambda takes only 'requires' and 'ensures'; a "
                 "recursive helper is a named 'let rec'");
        return std::nullopt;
      }
    }
  if (arrow)
    arrowContracts(*arrow, NodeKind::Ensures, rename, *cs, at);
  // The lambda's own preconditions hold wherever the arrow's do.
  NodePtr body = syntax::clone(*lam.kids.back());
  for (auto r = asserted.rbegin(); r != asserted.rend(); ++r) {
    auto check = syntax::makeNode(NodeKind::Assert, (*r)->loc);
    check->add(syntax::clone(**r));
    auto seq = syntax::makeNode(NodeKind::Sequence, (*r)->loc);
    seq->add(std::move(check));
    seq->add(std::move(body));
    body = std::move(seq);
  }
  item->add(std::move(body));
  // A lambda written in a contract is a spec function: it never runs,
  // and `cost of g x` in its body names g's bound on the counter of the
  // cost clause it is in, as in `total n (let ... => cost of same ...)`
  // (ADR 0128, rung A).
  if (contract_ || ghost_) {
    item->flags = item->flags.empty() ? "spec" : cat(item->flags, " spec");
    // Outside a cost clause or a predicate on one `spent`, as in a lemma
    // call, see lambdaCounterFor.
    if (std::string c = lambdaCounterFor(lam); !c.empty())
      lambdaCounter_[symbol] = c;
  }
  keepScope(*item);
  if (caps)
    for (const Capture &c : *caps)
      if (c.mode == "moved" && hasOneOwner(c.binding->type) &&
          (!hasDrop(c.binding->type) || takesOver(*item, *caps, c)))
        given.push_back(&c);
  // Who calls it gives up the closure, so it runs once.
  if (!given.empty()) {
    if (effectful(*caps)) {
      fail(lam, cat("this lambda takes over '", given.front()->name,
                    "', so it runs once, and one that runs once cannot write "
                    "what it captures yet: pass what it writes as an 'inout' "
                    "parameter, or return it"));
      return std::nullopt;
    }
    params->kids.front()->kids[0]->kids[0]->text = "moved";
  }
  // A capture is a field of the closure.
  if (caps) {
    // One that a lambda within captures again is a local here: `let m =
    // closure#.m in body`, or, for one it writes, `let { inout n; _ } =
    // closure# in body`. One moved in stays the closure's.
    std::set<std::string> again;
    syntax::preorder(*item->kids[3], [&](const Node &n) {
      if (n.kind == NodeKind::Captures)
        for (const NodePtr &k : n.kids)
          again.insert(k->text);
      return true;
    });
    Captures fields;
    for (const Capture &c : *caps) {
      if (c.mode == "moved")
        again.erase(c.name);
      if (!again.contains(c.name) && !llvm::is_contained(given, &c))
        fields.push_back(c);
    }
    throughSelf(item->kids[2], *caps);
    throughSelf(item->kids[3], fields);
    for (const Capture &c : *caps) {
      if (!again.contains(c.name))
        continue;
      auto self = syntax::makeNode(NodeKind::Name, at, kSelf);
      NodePtr let;
      if (c.mode == "inout") {
        let = syntax::makeNode(NodeKind::Match, at);
        let->flags = "let";
        let->add(std::move(self));
        Node *arm = let->add(syntax::makeNode(NodeKind::Arm, at));
        Node *fields = arm->add(syntax::makeNode(NodeKind::PRecord, at));
        fields->flags = "rest";
        Node *field =
            fields->add(syntax::makeNode(NodeKind::PField, at, c.name));
        field->add(syntax::makeNode(NodeKind::PVar, at, c.name))->flags =
            "inout";
        arm->add(std::move(item->kids[3]));
      } else {
        let = syntax::makeNode(NodeKind::LetIn, at, c.name);
        let->add(syntax::makeNode(NodeKind::Params, at));
        let->add(syntax::makeNode(NodeKind::None, at));
        let->add(syntax::makeNode(NodeKind::Contracts, at));
        Node *field = let->add(syntax::makeNode(NodeKind::Field, at, c.name));
        field->add(std::move(self));
        let->add(std::move(item->kids[3]));
      }
      item->kids[3] = std::move(let);
    }
    // One it takes over is a local of its own: `match closure# with
    // | { moved m; _ } -> body`.
    if (!given.empty()) {
      auto take = syntax::makeNode(NodeKind::Match, at);
      take->flags = "let";
      take->add(syntax::makeNode(NodeKind::Name, at, kSelf));
      Node *arm = take->add(syntax::makeNode(NodeKind::Arm, at));
      Node *rec = arm->add(syntax::makeNode(NodeKind::PRecord, at));
      rec->flags = "rest";
      for (const Capture *c : given) {
        Node *f = rec->add(syntax::makeNode(NodeKind::PField, at, c->name));
        f->add(syntax::makeNode(NodeKind::PVar, at, c->name))->flags = "moved";
      }
      arm->add(std::move(item->kids[3]));
      item->kids[3] = std::move(take);
    }
  }
  sema::FuncSig sig;
  sig.name = symbol;
  sig.item = item.get();
  sig.typeParams = generics;
  syntax::preorder(lam, [&](const Node &n) {
    if (Type t = n.text.empty() ? Type() : types_.scoped(n.text))
      sig.outerTypes[n.text] = t;
    return true;
  });
  synthesized_.push_back(std::move(item));
  if (!generics.empty()) {
    // Instantiated at each use. A constrained one is proved once, over
    // its type parameters (ADR 0043).
    bool constrained = false;
    for (const NodePtr &q : sig.item->kids[0]->kids)
      constrained |=
          sema::isTypeParam(*q) && q->kids[0]->kids[2]->kind != NodeKind::None;
    sigs_.emplace(symbol, std::move(sig));
    addOverload(symbol, symbol);
    if (constrained)
      pendingInstances_.push_back(kDefinition + symbol);
    return symbol;
  }
  if (!sema::resolveSignature(sig, types_, diags_))
    return std::nullopt;
  if (!sig.result && !inferResult(sig, lam))
    return std::nullopt;
  sigs_.emplace(symbol, std::move(sig));
  addOverload(caps ? "apply" : symbol, symbol);
  pendingInstances_.push_back(symbol);
  return symbol;
}

// Lists `symbol` as an overload of `name`, once: a function made again
// after a generic's definition check, which keeps no signatures, is the
// same overload, not a second one its calls could mean (#1794).
void Gen::addOverload(const std::string &name, const std::string &symbol) {
  std::vector<std::string> &set = overloads_[name];
  if (!llvm::is_contained(set, symbol))
    set.push_back(symbol);
}

// Puts the type parameters that the body of `sig` may name in scope.
void Gen::pushTypesOf(const sema::FuncSig &sig) {
  if (!sig.outerTypes.empty())
    types_.pushTypeScope(sig.outerTypes);
  if (!sig.typeArgs.empty())
    types_.pushTypeScope(sig.typeArgs);
}

// A written type with type parameters bound.
Type Gen::resolveUnder(const Node &type,
                       const std::map<std::string, Type> &bound) {
  if (!bound.empty())
    types_.pushTypeScope(bound);
  Type t = type.kind == NodeKind::Annot ? types_.resolveAnnot(type)
                                        : types_.resolve(type);
  if (!bound.empty())
    types_.popTypeScope();
  return t;
}

// How a synthesized item writes the type `t` of a function object: its
// name, or for a type parameter's stand-in in a definition check, an
// alias of it (ADR 0044, step 6). Empty when there is neither.
std::string Gen::writtenName(Type t) {
  std::string name = typeName(t);
  if (types_.named(name) == t)
    return name;
  if (standIns_.contains(t))
    return typeAlias(t, cat("standin#", name));
  return "";
}

// A name for a type, so a synthesized item can write it.
std::string Gen::typeAlias(Type t, const std::string &name) {
  std::string alias = cat("type#", name);
  types_.define(alias, t);
  return alias;
}

// The result type of a lambda's function that does not write one: its
// body is generated once on its own, in a function thrown away after,
// and its type is the result. Errors there come again when the function
// is generated, so they are dropped.
std::pair<Type, bool> Gen::tryBody(const sema::FuncSig &sig, const Node &at,
                                   bool asParams, bool report) {
  OpBuilder::InsertionGuard guard(b_);
  b_.setInsertionPointToEnd(module_.getBody());
  llvm::SmallVector<Type> argTypes;
  for (const sema::Param &p : sig.params)
    argTypes.push_back(p.type);
  auto tmp = create<mlir::func::FuncOp>(loc(at), "#infer",
                                        b_.getFunctionType(argTypes, {}));
  Block *entry = tmp.addEntryBlock();
  b_.setInsertionPointToStart(entry);
  auto savedScopes = std::move(scopes_);
  scopes_.clear();
  auto savedFrames = std::move(frames_);
  frames_.clear();
  frames_.emplace_back();
  auto savedMoved = std::move(moved_);
  moved_.clear();
  unsigned savedDepth = loopDepth_;
  loopDepth_ = 0;
  bool savedContract = contract_, savedGhost = ghost_;
  contract_ = false;
  ghost_ = false;
  // The lambda's calls are its own, not the enclosing function's.
  std::vector<Counter> savedCosts = std::move(costs_);
  costs_.clear();
  std::vector<std::map<std::string, Type>> savedTypes =
      types_.replaceTypeScopes({});
  pushTypesOf(sig);
  pushScope();
  for (size_t i = 0; i < sig.params.size(); ++i) {
    const sema::Param &p = sig.params[i];
    if (bindLiteral(sig, p))
      continue;
    BindingPtr b = bind(p.name, entry->getArgument(i), p.type,
                        asParams && sema::hasModifier(p.modifiers, "mutable"));
    if (asParams) {
      b->isParam = true;
      b->modifiers = p.modifiers;
      b->entry = b->value;
    }
  }
  size_t errors = diags_.count();
  R r = genExpr(*sig.item->kids[3], Type());
  const bool clean = diags_.count() == errors;
  if (r || !report)
    diags_.truncate(errors);
  types_.replaceTypeScopes(std::move(savedTypes));
  scopes_ = std::move(savedScopes);
  frames_ = std::move(savedFrames);
  moved_ = std::move(savedMoved);
  loopDepth_ = savedDepth;
  contract_ = savedContract;
  ghost_ = savedGhost;
  costs_ = std::move(savedCosts);
  tmp.erase();
  return {r ? r->type : Type(), clean};
}

bool Gen::inferResult(sema::FuncSig &sig, const Node &at) {
  Type result = tryBody(sig, at, /*asParams=*/false).first;
  if (!result || isUnit(result)) {
    if (sig.viewResult)
      fail(at, cat("cannot tell which view '", sig.source(),
                   "' returns: its body must build one, a key range "
                   "'m.[lo .. hi]' or filter and map stages over one"));
    else
      fail(at, "cannot tell what this lambda returns; give its result "
               "type, as in 'let (x : i32) : i32 => x * x'");
    return false;
  }
  sig.result = result;
  return true;
}

// Whether the body of the lambda `item` moves the capture `one`, whose type has
// a `drop`, on, so that it needs it for its own: it is refused where the lambda
// only borrows it, and not where it owns it. One that does not move it may be
// called again, and the closure's end drops what it holds.
bool Gen::takesOver(const Node &item, const Captures &caps,
                    const Capture &one) {
  auto fits = [&](bool owned) {
    sema::FuncSig sig;
    sig.name = "#takes";
    sig.item = &item;
    for (const Capture &c : caps) {
      sema::Param p;
      p.name = c.name;
      p.type = c.binding->type;
      p.modifiers = c.mode == "inout"              ? "inout mutable"
                    : c.mode != "moved"            ? ""
                    : c.name == one.name && !owned ? ""
                                                   : "moved";
      sig.params.push_back(std::move(p));
    }
    // Its own parameters follow the closure.
    const auto &ps = item.kids[0]->kids;
    for (size_t i = 1; i < ps.size(); ++i) {
      if (sema::isTypeParam(*ps[i]))
        return false;
      sema::Param p;
      p.name = ps[i]->text;
      p.type = types_.resolveAnnot(*ps[i]->kids[0]);
      p.modifiers = ps[i]->kids[0]->kids[0]->text;
      if (!p.type)
        return false;
      sig.params.push_back(std::move(p));
    }
    return tryBody(sig, item, /*asParams=*/true).second;
  };
  return !fits(false) && fits(true);
}

// `: borrowed(m) view` (ADR 0105, section 5): the result is the view the
// body built, which is also the part of it the caller holds by loan.
bool Gen::settleViewResult(sema::FuncSig &sig, const Node &at) {
  if (!sig.viewResult)
    return true;
  if (viewKind(sig.result) < 0) {
    fail(at, cat("'", sig.source(), "' returns a view, but its body gives ",
                 typeName(sig.result),
                 "; a view is a key range 'm.[lo .. hi]', or filter and "
                 "map stages over one or over a view"));
    return false;
  }
  // `view e` names the entries' type, which the body's view must give.
  if (sig.viewEntry) {
    Type e = viewElement(sig.result);
    if (e && e != sig.viewEntry) {
      fail(at, cat("'", sig.source(), "' returns a view of ",
                   typeName(sig.viewEntry), ", but its body's view gives ",
                   typeName(e)));
      return false;
    }
  }
  sig.lentType = sig.result;
  return true;
}

// Whether `item` is defined here, not read from an interface.
bool Gen::hasBody(const Node &item) {
  return item.flags.find("import from:") == std::string::npos &&
         item.kids.size() > 3 && item.kids[3]->kind != NodeKind::None;
}

std::string Gen::viewResultUnseen(const std::string &name) {
  return cat("'", name,
             "' returns a view, whose type comes from its body, "
             "and an importer does not see the body; name its entries' type, "
             "as in 'view u8', to export it as a box, or export a function "
             "that walks or consumes the view");
}

// Each captured name rewritten as a field of the closure parameter.
void Gen::throughSelf(NodePtr &n, const Captures &caps) {
  if (n->kind == NodeKind::Name && n->flags.empty())
    for (const Capture &c : caps)
      if (c.name == n->text) {
        auto f = syntax::makeNode(NodeKind::Field, n->loc, c.name);
        f->add(syntax::makeNode(NodeKind::Name, n->loc, kSelf));
        n = std::move(f);
        return;
      }
  for (NodePtr &k : n->kids)
    throughSelf(k, caps);
}

// What a lambda captures: the list it writes after `let`, each name
// copied, borrowed or referenced (ADR 0044, section 6). Every local the
// body uses must be listed, once, and every listed name used. A copied
// or borrowed capture cannot be assigned; a referenced one can.
std::optional<Gen::Captures> Gen::capturesOf(const Node &lam) {
  std::set<std::string> params;
  const Node *list = nullptr;
  for (const NodePtr &k : lam.kids) {
    if (k->kind == NodeKind::LParam && !k->kids.empty() &&
        k->kids[0]->kind == NodeKind::PVar)
      params.insert(k->kids[0]->text);
    if (k->kind == NodeKind::Captures)
      list = k.get();
  }
  Captures caps;
  std::set<std::string> rejected; // listed, and already reported
  bool ok = true;
  auto error = [&](const Node &at, std::string m) {
    fail(at, std::move(m));
    ok = false;
  };
  if (list)
    for (const NodePtr &c : list->kids) {
      rejected.insert(c->text);
      BindingPtr b = lookup(c->text);
      // A function parameter of a higher-order function, renamed to a
      // top-level function in its specialisation: nothing to capture.
      if (!b && !overloadSet(c->text).empty())
        continue;
      if (!b) {
        error(*c, cat("'", c->text,
                      "' is not a local, so there is nothing "
                      "to capture; top-level functions and constructors are "
                      "used without capturing them"));
        continue;
      }
      if (std::any_of(caps.begin(), caps.end(),
                      [&](const Capture &k) { return k.name == c->text; })) {
        error(*c, cat("'", c->text, "' is captured twice; list it once"));
        continue;
      }
      // A copy of a module state is of its value, and not of the buffer of
      // one element that it lies in (#2590).
      const Node *value = c->kids.empty() ? nullptr : c->kids[0].get();
      if (value)
        if (auto slot = mlir::dyn_cast<ArrayType>(b->type)) {
          BindingPtr copy = std::make_shared<Binding>();
          copy->name = b->name;
          copy->type = slot.getElementType();
          b = copy;
        }
      if (mlir::isa<AtomicType>(b->type)) {
        error(*c, cat("a lambda cannot capture the atomic cell '", c->text,
                      "' yet (ADR 0052); pass it as a borrowed parameter"));
        continue;
      }
      if (hasOneOwner(b->type) && c->flags != "moved" &&
          c->flags != "borrowed") {
        error(*c, cat("'", c->text, "' has the type ", typeName(b->type),
                      ", which is linear or has a 'drop'; move it into the "
                      "lambda, as in '[moved ",
                      c->text, "]', or borrow it"));
        continue;
      }
      std::function<bool(Type)> copyable = [&](Type t) {
        if (copied(t))
          return true;
        if (auto r = mlir::dyn_cast<RecordType>(t)) {
          for (Type f : r.getFieldTypes())
            if (!copyable(f))
              return false;
          return true;
        }
        return false;
      };
      if (c->flags.empty() && !copyable(b->type) && !isLinear(b->type) &&
          !hasDrop(b->type)) {
        error(*c, cat("'", c->text, "' is a ", typeName(b->type),
                      ", which cannot be copied into a lambda; borrow it, "
                      "as in '[borrowed ",
                      c->text, "]'"));
        continue;
      }
      if (c->flags == "inout" && !b->isMutable) {
        error(*c, cat("'", c->text,
                      "' is not mutable, so a lambda cannot "
                      "write it; capture it as '[",
                      c->text,
                      "]' (copied) "
                      "or '[borrowed ",
                      c->text, "]'"));
        continue;
      }
      caps.push_back({c->text, b, c->flags, value});
    }
  auto modeOf = [&](const std::string &name) -> const Capture * {
    for (const Capture &k : caps)
      if (k.name == name)
        return &k;
    return nullptr;
  };
  std::set<std::string> used, reported;
  std::function<void(const Node &)> walk = [&](const Node &k) {
    if (k.kind == NodeKind::LParam || k.kind == NodeKind::Captures)
      return;
    if (k.kind == NodeKind::Assign && !k.kids.empty()) {
      const Node *root = k.kids[0].get();
      while ((root->kind == NodeKind::Field || root->kind == NodeKind::Index) &&
             !root->kids.empty())
        root = root->kids[0].get();
      if (root->kind == NodeKind::Name && !params.count(root->text))
        if (const Capture *c = modeOf(root->text); c && c->mode != "inout")
          error(k, cat("'", root->text, "' is ",
                       (c->mode.empty()      ? "copied into"
                        : c->mode == "moved" ? "moved into"
                                             : "borrowed by"),
                       " this lambda, so it cannot assign it; capture it "
                       "as '[inout ",
                       root->text, "]' to write it"));
    }
    auto use = [&](const std::string &x) {
      if (modeOf(x)) {
        used.insert(x);
      } else if (lookup(x) && !rejected.count(x) && reported.insert(x).second) {
        error(k, cat("'", x,
                     "' is used but not captured: add it to the "
                     "capture list as [",
                     x, "] (copied), [borrowed ", x, "] or [inout ", x, "]"));
      }
    };
    if (k.kind == NodeKind::Name && k.flags.empty() && !params.count(k.text)) {
      use(k.text);
      // A function it calls takes module state from it: from its closure,
      // or, for a state threaded as a static is, from its own caller.
      if (!lookup(k.text))
        for (const sema::FuncSig *f : overloadSet(k.text))
          for (const std::string &s : sema::statesTaken(*f->item)) {
            const Capture *c = modeOf(s);
            if (c && c->copied && used.insert(s).second)
              error(k, cat("'", k.text, "' uses '", s,
                           "', which is copied into this lambda; capture it "
                           "as '[borrowed ",
                           s, "]' to call it"));
            else if ((c && !c->copied) || !staticFamily(s))
              use(s);
          }
    }
    for (const NodePtr &c : k.kids)
      walk(*c);
  };
  for (const NodePtr &k : lam.kids)
    walk(*k);
  if (list)
    for (const NodePtr &c : list->kids)
      if (modeOf(c->text) && !used.count(c->text) && lookup(c->text))
        error(*c, cat("'", c->text,
                      "' is captured but never used; remove it "
                      "from the list"));
  if (!ok)
    return std::nullopt;
  return caps;
}

bool Gen::effectful(const Captures &caps) {
  return std::any_of(caps.begin(), caps.end(),
                     [](const Capture &c) { return c.mode == "inout"; });
}

// A lambda's body is proved with its captures apart, so one it writes may
// not be what a slice in another's elements views (#1735).
bool Gen::capturesApart(const Node &lam, const Captures &caps) {
  if (contract_ || ghost_)
    return true;
  for (const Capture &x : caps)
    for (const Capture &y : caps) {
      if (x.mode != "inout" || x.binding == y.binding ||
          !viewsWritten(x.binding, x.binding->type, y.binding, y.binding->type))
        continue;
      fail(lam, cat("this lambda writes '", x.name,
                    "', and a slice kept in an element of '", y.name,
                    "', which it captures too, may view '", x.name, "'"));
      return false;
    }
  return true;
}

std::optional<Gen::Closure>
Gen::closureOf(const Node &lam, const Arrow *arrow,
               const std::vector<std::string> &typeParams,
               const std::string &what, const Captures &caps,
               const std::map<std::string, Type> *bound) {
  if (!capturesApart(lam, caps) || !captureSides(lam, caps))
    return std::nullopt;
  static const std::map<std::string, Type> none;
  // One lambda in the source may capture different things in different
  // copies of its body, such as a higher-order function's proof and its
  // specialisations: each gets its own closure type.
  std::string name =
      lambdaName(lam, arrow, typeParams, bound ? *bound : none, &caps);
  Closure c;
  llvm::SmallVector<mlir::StringAttr> names;
  llvm::SmallVector<Type> fields;
  // What has one owner stays with it: the closure's field holds a loan, as a
  // record's `src : borrowed c` does (ADR 0105).
  llvm::SmallVector<unsigned> lent;
  for (const Capture &k : caps) {
    if (k.mode == "borrowed" && hasOneOwner(k.binding->type))
      lent.push_back(fields.size());
    names.push_back(b_.getStringAttr(k.name));
    fields.push_back(k.binding->type);
  }
  c.type = types_.named(name);
  if (!c.type) {
    c.type = RecordType::get(&ctx_, name, names, fields,
                             llvm::ArrayRef<unsigned>{}, lent);
    types_.define(name, c.type);
  }
  if (effectful(caps)) {
    writingClosures_.insert(c.type.getAsOpaquePointer());
    // The closure is `inout` for what it writes, which makes nothing else in
    // it this lambda's to write (#2622).
    auto written = std::make_shared<Binding::Written>();
    std::set<std::string> &read = readCaptures_[c.type.getAsOpaquePointer()];
    for (const Capture &k : caps) {
      if (k.mode == "borrowed") {
        read.insert(k.name);
        continue;
      }
      Lenders from = {k.binding};
      addLenders(from, k.binding->lenders);
      if (k.binding->selfLoan)
        addLenders(from, {k.binding->selfLoan});
      written->emplace_back(k.binding->type, std::move(from));
    }
    c.written = std::move(written);
  }
  std::optional<std::string> symbol =
      liftLambda(lam, arrow, typeParams, what, &caps, bound);
  if (!symbol)
    return std::nullopt;
  c.apply = *symbol;
  // A closure that owns a value with a `drop` drops it when it is
  // dropped itself, like a record holding it (ADR 0044, step 7).
  bool owns = false;
  for (const Capture &k : caps)
    owns |= k.mode == "moved" && hasDrop(k.binding->type);
  if (owns && !sigs_.count(cat("drop[", name, "]"))) {
    syntax::SourceLoc at = lam.loc;
    auto item = syntax::makeNode(NodeKind::LetItem, at, "drop");
    Node *ps = item->add(syntax::makeNode(NodeKind::Params, at));
    Node *p = ps->add(syntax::makeNode(NodeKind::Param, at, kSelf));
    p->add(annotOf(*syntax::makeNode(NodeKind::TypeName, at, name), at));
    p->kids[0]->kids[0]->text = "moved";
    item->add(retAnnotNode(
        annotOf(*syntax::makeNode(NodeKind::TypeName, at, "unit"), at), at));
    item->add(syntax::makeNode(NodeKind::Contracts, at));
    // `match closure# with | { buf } -> ()`: each field is a local of
    // the arm, dropped at its end.
    auto m = syntax::makeNode(NodeKind::Match, at);
    m->add(syntax::makeNode(NodeKind::Name, at, kSelf));
    Node *arm = m->add(syntax::makeNode(NodeKind::Arm, at));
    Node *rec = arm->add(syntax::makeNode(NodeKind::PRecord, at));
    for (const Capture &k : caps) {
      Node *f = rec->add(syntax::makeNode(NodeKind::PField, at, k.name));
      f->add(syntax::makeNode(NodeKind::PVar, at, k.name));
    }
    arm->add(syntax::makeNode(NodeKind::Unit, at));
    item->add(std::move(m));
    sema::FuncSig sig;
    sig.name = cat("drop[", name, "]");
    sig.item = item.get();
    synthesized_.push_back(std::move(item));
    if (!sema::resolveSignature(sig, types_, diags_))
      return std::nullopt;
    std::string dsym = sig.name;
    sigs_.emplace(dsym, std::move(sig));
    addOverload("drop", dsym);
    pendingInstances_.push_back(dsym);
  }
  auto lit = syntax::makeNode(NodeKind::RecordLit, lam.loc);
  for (const Capture &k : caps) {
    Node *f = lit->add(syntax::makeNode(NodeKind::FieldInit, lam.loc, k.name));
    f->add(k.copied ? syntax::clone(*k.copied)
                    : syntax::makeNode(NodeKind::Name, lam.loc, k.name));
    // The lambda writes the variable's own array, not a copy (genRecordLit).
    if (k.mode == "inout")
      f->flags = "inout";
    // A loan, shared or exclusive, ends at the closure's last use; a
    // copy borrows nothing of the variable.
    if (!k.mode.empty() && k.mode != "moved")
      addLenders(c.lenders, {k.binding});
    addLenders(c.lenders, k.binding->lenders);
    if (k.mode == "inout")
      c.refs.emplace_back(k.name, k.binding);
  }
  c.value = keep(std::move(lit));
  return c;
}

// The symbol a top-level function passed as `arrow` is called by: its
// own, or, when the arrow has a contract, a wrapper's that has it, so
// the function's contract is checked against the arrow's.
std::optional<std::string> Gen::functionArgument(const Node &value,
                                                 const Arrow &arrow,
                                                 const std::string &what,
                                                 bool reference) {
  const bool given = value.kind == NodeKind::Instantiate;
  const Node &name = given ? *value.kids[0] : value;
  std::vector<sema::FuncSig *> set = overloadSet(name.text);
  if (set.size() != 1) {
    fail(name, cat("'", name.text,
                   "' is overloaded, and passing an overload "
                   "set as a function comes later (ADR 0044, step 2)"));
    return std::nullopt;
  }
  // One that a trusted module marks `@reenters` binds the statics it uses
  // when it is called, as a task's step does. Who calls it through the
  // reference is not told that they change: the module answers for that. An
  // imported generic was held to this when its own module was compiled.
  const bool imported = !adlModule_.empty() && adlModule_ != moduleName_;
  const bool binds =
      reference && (trusted_ || imported) && saysReenters(set[0]->item);
  if (!reference && refuseStateValue(name, *set[0]))
    return std::nullopt;
  if (set[0]->isGeneric() && !given) {
    fail(name, cat("'", name.text,
                   "' is generic, and only an instance of it is a function: "
                   "name its type arguments, as in '",
                   name.text, "<u32>', or pass a lambda that calls it"));
    return std::nullopt;
  }
  if (!set[0]->isGeneric() && given) {
    fail(value, cat("'", name.text,
                    "' is not generic, so it takes no type arguments"));
    return std::nullopt;
  }
  const sema::FuncSig *instance =
      given ? namedInstance(value, *set[0]) : nullptr;
  if (given && !instance)
    return std::nullopt;
  const sema::FuncSig &f = given ? *instance : *set[0];
  // A reference is called as its arrow says, with no buffers after the
  // arguments, so it may not reach a static either.
  ensureStaticParams(f);
  // Except one that each thread has its own of: the reference's code finds it
  // when it is called.
  bool holds = llvm::any_of(f.params, [&](const sema::Param &p) {
    return p.isStatic && !perThread(p.name);
  });
  if (!binds && writtenParams(f) == arrow.domains.size() && reference &&
      holds) {
    failStateValue(name, f);
    return std::nullopt;
  }
  if (writtenParams(f) != arrow.domains.size()) {
    fail(name, cat("'", name.text, "' takes ",
                   plural(writtenParams(f), "argument"), ", but ", what,
                   " takes ", plural(arrow.domains.size(), "argument")));
    return std::nullopt;
  }
  // An instance is called by its symbol, as any function is by its name.
  if (given && !overloads_.count(f.name))
    addOverload(f.name, f.name);
  // An arrow that says nothing says that the function tells nothing.
  if (!reference && !shownByCall(*f.item) &&
      (!arrow.contracts || arrow.contracts->kids.empty()))
    return f.name;
  std::string symbol =
      cat(given ? "reference to " : "", f.name, "@", placeOf(name));
  if (sigs_.count(symbol))
    return symbol;
  if (reference)
    references_.insert(symbol);
  const Node *fRet = retAnnotOf(f);
  if (!fRet) {
    fail(name, cat("'", name.text, "' needs its return type written to be ",
                   (reference ? "referred to"
                              : "passed as a function with a contract")));
    return std::nullopt;
  }
  syntax::SourceLoc at = name.loc;
  std::vector<const Node *> fParams = valueParamsOf(f);
  auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
  Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
  auto call = syntax::makeNode(NodeKind::Apply, at);
  call->add(syntax::makeNode(NodeKind::Name, at, given ? f.name : f.source()));
  // An instance's types are written with its generic's type parameters,
  // which the wrapper binds under names no contract of the arrow has.
  auto typeOf = [&](const Node &annot) {
    NodePtr copy = syntax::clone(annot);
    syntax::preorder(*copy, [&](Node &n) {
      if ((n.kind == NodeKind::TypeName || n.kind == NodeKind::Name) &&
          f.typeArgs.count(n.text))
        n.text = cat("pia$", n.text);
      return true;
    });
    return copy;
  };
  for (size_t i = 0; i < arrow.domains.size(); ++i) {
    std::string pname = arrow.domains[i]->text.empty() ? f.params[i].name
                                                       : arrow.domains[i]->text;
    Node *p = params->add(syntax::makeNode(NodeKind::Param, at, pname));
    p->add(typeOf(*fParams[i]->kids[0]));
    call->add(syntax::makeNode(NodeKind::Name, at, pname));
  }
  item->add(retAnnotNode(typeOf(*fRet), at));
  Node *cs = item->add(syntax::makeNode(NodeKind::Contracts, at));
  arrowContracts(arrow, NodeKind::Requires, {}, *cs);
  arrowContracts(arrow, NodeKind::Ensures, {}, *cs, at);
  item->add(std::move(call));
  if (reference) {
    item->flags = "reference_entry";
    if (options_.collect)
      options_.collect->binds.insert(symbol);
  }
  sema::FuncSig sig;
  sig.name = symbol;
  sig.item = item.get();
  for (const auto &[t, type] : f.typeArgs)
    sig.typeArgs[cat("pia$", t)] = type;
  synthesized_.push_back(std::move(item));
  if (!sema::resolveSignature(sig, types_, diags_))
    return std::nullopt;
  sigs_.emplace(symbol, std::move(sig));
  addOverload(symbol, symbol);
  pendingInstances_.push_back(symbol);
  wrappers_.insert(symbol);
  givenFunctions_[symbol] = {f.name};
  return symbol;
}

// Whether `n` names a top-level function, or an instance of a generic
// one, `f<u32>`, as a value.
bool Gen::namesFunction(const Node &n) {
  const Node &f = n.kind == NodeKind::Instantiate ? *n.kids[0] : n;
  return f.kind == NodeKind::Name && f.flags.empty() && !lookup(f.text) &&
         !overloadSet(f.text).empty();
}

// The instance `f<u32>` that `n` names as a value. Null after an error.
const sema::FuncSig *Gen::namedInstance(const Node &n,
                                        const sema::FuncSig &generic) {
  std::map<std::string, Type> bound;
  std::map<std::string, std::string> named;
  if (!bindTypeArgs(generic, &n, bound, &named))
    return nullptr;
  deduceFromConstraints(generic, bound);
  for (const std::string &t : generic.typeParams)
    if (!bound.count(t)) {
      fail(n, cat("cannot tell what '", t, "' is in this instance of '",
                  generic.name,
                  "'; a function given as a value names all "
                  "its type arguments"));
      return nullptr;
    }
  Choice choice;
  if (std::optional<std::string> why =
          constraintsUnmet(generic, bound, named, &choice)) {
    fail(n, *why);
    return nullptr;
  }
  return genericInstance(generic, bound, choice);
}

// The `apply` that makes a value of type `t` a function object of
// `arity` arguments (ADR 0044, section 4): a function in scope whose
// first parameter has type `t`. Any record or variant with one qualifies.
const sema::FuncSig *Gen::applyFor(Type t, size_t arity) {
  if (!mlir::isa<RecordType>(t))
    return nullptr;
  const sema::FuncSig *found = nullptr;
  for (const sema::FuncSig *s : overloadSet("apply")) {
    if (s->isGeneric() || s->params.size() != arity + 1 ||
        s->params[0].type != t)
      continue;
    if (found)
      return nullptr;
    found = s;
  }
  return found;
}

// What a function object passed as `arrow` is applied through: `apply`,
// or, when the arrow has a contract, a wrapper with it whose first
// parameter is the object, so `apply`'s contract is checked against it.
std::optional<std::string> Gen::objectApply(const Node &site,
                                            const sema::FuncSig &ap,
                                            const Arrow &arrow) {
  if (!shownByCall(*ap.item) &&
      (!arrow.contracts || arrow.contracts->kids.empty()))
    return "apply";
  std::string symbol = cat("apply@", placeOf(site));
  if (sigs_.count(symbol))
    return symbol;
  const Node *ret = retAnnotOf(ap);
  if (!ret) {
    fail(site, "'apply' needs its return type written for its object to be "
               "passed as a function with a contract");
    return std::nullopt;
  }
  syntax::SourceLoc at = site.loc;
  std::vector<const Node *> apParams = valueParamsOf(ap);
  auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
  Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
  auto call = syntax::makeNode(NodeKind::Apply, at);
  call->flags = kAppliesObject;
  call->add(syntax::makeNode(NodeKind::Name, at, "apply"));
  for (size_t i = 0; i < apParams.size(); ++i) {
    std::string pname = i == 0 ? ap.params[0].name
                        : arrow.domains[i - 1]->text.empty()
                            ? ap.params[i].name
                            : arrow.domains[i - 1]->text;
    Node *p = params->add(syntax::makeNode(NodeKind::Param, at, pname));
    p->add(syntax::clone(*apParams[i]->kids[0]));
    call->add(syntax::makeNode(NodeKind::Name, at, pname));
  }
  item->add(retAnnotNode(syntax::clone(*ret), at));
  Node *cs = item->add(syntax::makeNode(NodeKind::Contracts, at));
  arrowContracts(arrow, NodeKind::Requires, {}, *cs);
  arrowContracts(arrow, NodeKind::Ensures, {}, *cs, at);
  item->add(std::move(call));
  sema::FuncSig sig;
  sig.name = symbol;
  sig.item = item.get();
  synthesized_.push_back(std::move(item));
  if (!sema::resolveSignature(sig, types_, diags_))
    return std::nullopt;
  sigs_.emplace(symbol, std::move(sig));
  addOverload(symbol, symbol);
  pendingInstances_.push_back(symbol);
  wrappers_.insert(symbol);
  givenFunctions_[symbol] = {ap.name};
  return symbol;
}

// Makes each application `p x` in `n` call `via p x`.
// `spent p` in a specialisation reads the counter of what `p` is given.
void Gen::renameSpent(Node &root,
                      const std::map<std::string, std::string> &to) {
  syntax::preorder(root, [&](Node &n) {
    if (n.kind == NodeKind::Apply && n.kids.size() == 2 &&
        n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == "spent" &&
        n.kids[1]->kind == NodeKind::Name)
      if (auto it = to.find(n.kids[1]->text); it != to.end())
        n.kids[1]->text = it->second;
    return true;
  });
}

void Gen::applyThrough(Node &root, const std::string &p,
                       const std::string &via) {
  syntax::preorder(root, [&](Node &n) {
    if (n.kind == NodeKind::Apply && !n.kids.empty() &&
        n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == p &&
        n.kids[0]->flags.empty()) {
      if (passesNothing(n))
        n.kids.pop_back();
      n.kids.insert(n.kids.begin(),
                    syntax::makeNode(NodeKind::Name, n.kids[0]->loc, via));
      if (via == "apply")
        n.flags = kAppliesObject;
    }
    return true;
  });
}

// The higher-order functions, each after those its body names, and
// otherwise in the order they are written. A name is matched by its last
// component too, since a body from an interface names its module's
// functions unqualified, and by its name without an overload's line;
// matching too much only reorders.
std::vector<sema::FuncSig *> Gen::hofsCalleesFirst() {
  std::vector<sema::FuncSig *> all;
  for (auto &[name, list] : hofs_)
    for (sema::FuncSig &h : list)
      all.push_back(&h);
  std::stable_sort(all.begin(), all.end(),
                   [](const sema::FuncSig *a, const sema::FuncSig *b) {
                     return a->item->loc.offset < b->item->loc.offset;
                   });
  // An overload's name carries its line, `put_range#line80`, which the
  // body's `put_range` does not (#1434).
  auto last = [](llvm::StringRef n) {
    llvm::StringRef tail =
        n.rsplit('.').second.empty() ? n : n.rsplit('.').second;
    return tail.split('#').first;
  };
  std::map<std::string, std::vector<sema::FuncSig *>> byLast;
  for (sema::FuncSig *h : all)
    byLast[last(h->name).str()].push_back(h);
  std::vector<sema::FuncSig *> out;
  std::set<sema::FuncSig *> done, active;
  std::function<void(sema::FuncSig *)> visit = [&](sema::FuncSig *h) {
    if (done.count(h) || active.count(h))
      return;
    active.insert(h);
    syntax::preorder(*h->item, [&](const Node &n) {
      if (n.kind == NodeKind::Name)
        if (auto c = byLast.find(last(n.text).str()); c != byLast.end())
          for (sema::FuncSig *callee : c->second)
            if (callee != h)
              visit(callee);
      return true;
    });
    active.erase(h);
    done.insert(h);
    out.push_back(h);
  };
  for (sema::FuncSig *h : all)
    visit(h);
  return out;
}

// Proves a higher-order function once (ADR 0044, step 6, with ADR
// 0043): each pure function parameter `p` becomes a parameter of a type
// `p#type` that meets a concept made for it, whose one requirement is
// `apply` with the arrow's types and `ensures`. The copy is checked and
// proved like any generic, with `apply` uninterpreted, and each
// specialisation is then an instance of that proof: its argument was
// checked against the arrow's contract where it was passed. An
// effectful arrow, or one with a `requires`, is left to the
// specialisations, since the generic proof cannot assume it yet. Returns
// why when it is left to them, and nothing when it was tried, which notes
// its own reason if the proof is not kept.
std::string Gen::proveOnce(const sema::FuncSig &hof) {
  if (hasFlag(*hof.item, "import"))
    return "";
  // A spec function has no goals of its own to share.
  if (hasFlag(*hof.item, "spec"))
    return "a spec function that takes a function is unfolded at what it is "
           "given";
  // A value parameter has no stand-in (see checkDefinition).
  if (!hof.valueParams.empty())
    return onlyInstanceKnows(hof);
  syntax::SourceLoc at = hof.item->loc;
  std::vector<NodePtr> concepts;
  NodePtr proof = syntax::clone(*hof.item);
  std::string symbol = cat(hof.name, "#proof");
  proof->text = symbol;
  std::vector<NodePtr> params;
  for (NodePtr &q : proof->kids[0]->kids) {
    if (!sema::isFunctionParam(*q)) {
      params.push_back(std::move(q));
      continue;
    }
    Arrow arrow = arrowOf(*q->kids[0]->kids[1]);
    if (effectfulArrow(arrow))
      return cat("'", q->text, "' may write what it captured");
    if (arrow.contracts)
      for (const NodePtr &c : arrow.contracts->kids)
        if (c->kind != NodeKind::Ensures && c->kind != NodeKind::Requires)
          return cat("the type of '", q->text, "' ",
                     c->kind == NodeKind::Tells ? "says what it tells"
                                                : "bounds what it costs");
    // Named after the function too: two proofs must not share the
    // instances made at their stand-ins.
    std::string tp = cat(hof.name, "#", q->text, "#type");
    std::string cname = cat(hof.name, "#", q->text);
    // `let meta find#p (f : type) (t : type) : concept = sig
    //    let apply : (g : f) -> (x : t) -> bool ensures ... end`
    auto conceptItem = syntax::makeNode(NodeKind::LetItem, at, cname);
    conceptItem->flags = "meta";
    Node *cps = conceptItem->add(syntax::makeNode(NodeKind::Params, at));
    auto typeParam = [&](Node &into, const std::string &name) {
      Node *p = into.add(syntax::makeNode(NodeKind::Param, at, name));
      Node *a = p->add(syntax::makeNode(NodeKind::Annot, at));
      a->add(syntax::makeNode(NodeKind::Modifiers, at));
      a->add(syntax::makeNode(NodeKind::TypeKind, at));
      a->add(syntax::makeNode(NodeKind::None, at));
      return a;
    };
    // The concept's parameter has the copy's name for it, so the
    // requirement's contract reads the same in both.
    typeParam(*cps, tp);
    for (const std::string &t : hof.typeParams)
      typeParam(*cps, t);
    conceptItem->add(retAnnotNode(
        annotOf(*syntax::makeNode(NodeKind::TypeName, at, "concept"), at), at));
    conceptItem->add(syntax::makeNode(NodeKind::Contracts, at));
    Node *sig = conceptItem->add(syntax::makeNode(NodeKind::Sig, at));
    Node *req = sig->add(syntax::makeNode(NodeKind::SigVal, at, "apply"));
    NodePtr type = syntax::clone(*q->kids[0]->kids[1]);
    Node *inner = type.get();
    while (inner->kids[1]->kind == NodeKind::ArrowType)
      inner = inner->kids[1].get();
    NodePtr contracts = inner->kids.size() > 2
                            ? std::move(inner->kids[2])
                            : syntax::makeNode(NodeKind::Contracts, at);
    if (inner->kids.size() > 2)
      inner->kids.pop_back();
    // `() -> t` leaves only its result: `apply` takes the function.
    if (arrow.domains.empty())
      type = std::move(type->kids[1]);
    unsigned k = 0;
    for (Node *d = type.get(); d->kind == NodeKind::ArrowType;
         d = d->kids[1].get())
      if (d->kids[0]->text.empty())
        d->kids[0]->text = cat("x#", ++k);
    auto self = syntax::makeNode(NodeKind::ArrowType, at);
    Node *dom = self->add(syntax::makeNode(NodeKind::Domain, at, "g#"));
    dom->add(syntax::makeNode(NodeKind::Modifiers, at));
    dom->add(syntax::makeNode(NodeKind::TypeName, at, tp));
    dom->add(syntax::makeNode(NodeKind::None, at));
    self->add(std::move(type));
    req->add(annotOf(*self, at));
    req->add(syntax::makeNode(NodeKind::Attrs, at));
    req->add(std::move(contracts));
    // `(p#type : type where find#p p#type t)` and `(p : p#type)`.
    auto tparam = syntax::makeNode(NodeKind::Param, q->loc, tp);
    Node *ta = tparam->add(syntax::makeNode(NodeKind::Annot, q->loc));
    ta->add(syntax::makeNode(NodeKind::Modifiers, q->loc));
    ta->add(syntax::makeNode(NodeKind::TypeKind, q->loc));
    auto where = syntax::makeNode(NodeKind::Apply, q->loc);
    where->add(syntax::makeNode(NodeKind::Name, q->loc, cname));
    where->add(syntax::makeNode(NodeKind::Name, q->loc, tp));
    for (const std::string &t : hof.typeParams)
      where->add(syntax::makeNode(NodeKind::Name, q->loc, t));
    ta->add(std::move(where));
    params.push_back(std::move(tparam));
    q->kids[0] =
        annotOf(*syntax::makeNode(NodeKind::TypeName, q->loc, tp), q->loc);
    params.push_back(std::move(q));
    concepts.push_back(std::move(conceptItem));
  }
  proof->kids[0]->kids = std::move(params);
  for (NodePtr &c : concepts) {
    if (concepts_.count(c->text))
      return "";
    concepts_[c->text] = c.get();
    requirementIndex_.any = false;
    synthesized_.push_back(std::move(c));
  }
  sema::FuncSig sig;
  sig.name = symbol;
  sig.item = proof.get();
  for (const NodePtr &q : proof->kids[0]->kids)
    if (sema::isTypeParam(*q))
      sig.typeParams.push_back(q->text);
  synthesized_.push_back(std::move(proof));
  sigs_.emplace(symbol, std::move(sig));
  // A check that fails only means the specialisations are proved each.
  size_t errors = diags_.count(), notes = notParametric_.size();
  checkDefinition(symbol);
  bool kept =
      diags_.count() == errors && notParametric_.size() == notes &&
      module_.lookupSymbol<mlir::func::FuncOp>(cat("definition of ", symbol));
  // Why, as a note: a module with no specialisation of its own would
  // otherwise pass without proving the function at all.
  std::optional<NotParametric> why;
  if (diags_.count() > errors) {
    const syntax::Diagnostic &d = diags_.errors()[errors];
    why = NotParametric{
        cat(file_.str(), ":", d.loc.line, ":", d.loc.column), hof.name,
        cat("its check over any function argument failed here: ", d.message)};
  } else if (notParametric_.size() > notes) {
    why = notParametric_[notes];
    why->generic = hof.name;
  }
  diags_.truncate(errors);
  notParametric_.resize(notes);
  if (why)
    notParametric_.push_back(std::move(*why));
  if (kept)
    hofProof_[hof.name] = symbol;
  return "";
}

// Whether parameter `p` is written as a record type, or an instance of
// a generic one such as `flat_hash_map k v ...`, and `t` is another.
// Deduction (`unify`) lets that pass for coercion to judge, but it rules
// out a higher-order overload.
bool Gen::headClash(const Node &p, Type t,
                    const std::vector<std::string> &tps) {
  if (p.kids.empty() || p.kids[0]->kind != NodeKind::Annot ||
      p.kids[0]->kids.size() < 2)
    return false;
  const Node &w = *p.kids[0]->kids[1];
  auto last = [](llvm::StringRef s) {
    return s.contains('.') ? s.rsplit('.').second : s;
  };
  if (const sema::Instance *inst = types_.instanceOf(t))
    return w.kind == NodeKind::TypeApp && !w.kids.empty() &&
           last(w.kids[0]->text) != last(inst->generic);
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || w.kind != NodeKind::TypeName || llvm::is_contained(tps, w.text))
    return false;
  return last(w.text) != last(rt.getName());
}

// A call of a name with higher-order overloads (ADR 0044, section 4): a
// parameter of function type takes only a lambda, a named function or a
// function object, and a value parameter never takes a lambda or a named
// function, so `find xs 3` and `find xs (let (x : u8) => x > 3)` each
// have one candidate.
R Gen::genMixedCall(const Node &n, const std::string &name,
                    std::vector<sema::FuncSig> &hofs, const Node *targs,
                    const std::vector<const Node *> &args, Type expected) {
  // A lone higher-order function explains a wrong argument itself.
  if (hofs.size() == 1 && overloadSet(name).empty())
    return genHigherOrderCall(n, hofs[0], targs, args, expected);
  auto isFunction = [&](const Node &a) {
    if (a.kind == NodeKind::Lambda || partialOf(a))
      return true;
    if (a.kind != NodeKind::Name || !a.flags.empty() || lookup(a.text))
      return false;
    return !overloadSet(a.text).empty() || hofs_.count(a.text) > 0;
  };
  auto known = [&](const Node &a) -> Type {
    if (a.kind == NodeKind::Name && a.flags.empty())
      if (BindingPtr b = lookup(a.text))
        return b->type;
    return Type();
  };
  std::vector<std::pair<std::string, bool>> notes; // label, chosen
  std::vector<std::string> rejected;
  std::vector<sema::FuncSig *> viableHofs;
  for (sema::FuncSig &h : hofs) {
    std::string label =
        cat("the higher-order '", name, "' at line ", h.item->loc.line);
    std::vector<const Node *> vps = valueParamsOf(h);
    if (vps.size() != args.size()) {
      rejected.push_back(cat(label, " takes ", plural(vps.size(), "argument")));
      continue;
    }
    std::string why;
    for (size_t i = 0; i < args.size() && why.empty(); ++i) {
      const Node &p = *vps[i];
      if (sema::isFunctionParam(p)) {
        size_t arity = arrowOf(*p.kids[0]->kids[1]).domains.size();
        Type t = known(*args[i]);
        if (!isFunction(*args[i]) && !(t && applyFor(t, arity)))
          why = cat("'", p.text, "' takes a function, and argument ", i + 1,
                    " is not one");
      } else if (isFunction(*args[i])) {
        why = cat("'", p.text, "' takes a value, and argument ", i + 1,
                  " is a function");
      } else if (Type t = known(*args[i]); t && headClash(p, t, h.typeParams)) {
        // A map's `retain m f` and a set's `retain s f` differ only in
        // the container's type.
        why = cat("argument ", i + 1, " has type ", typeName(t),
                  ", which does not fit '", p.text, "'");
      }
    }
    if (!why.empty()) {
      rejected.push_back(cat(label, ": ", why));
      continue;
    }
    viableHofs.push_back(&h);
    notes.emplace_back(label, false);
  }
  // The other overloads take values only. A candidate whose parameter
  // types clash with the types of the named arguments does not fit.
  std::vector<sema::FuncSig *> values;
  for (sema::FuncSig *sig : overloadSet(name)) {
    // A closure's `apply` is not one the program wrote, so its own
    // higher-order `apply` is what `apply c x` names.
    if (!viableHofs.empty() && llvm::StringRef(sig->name).starts_with("apply["))
      continue;
    std::string label =
        sig->isGeneric()
            ? cat("the generic '", name, "' at line ", sig->item->loc.line)
            : cat("'", sig->name, "'");
    // A concept's requirement, `Assignable<c, v>.assign`, is declared by
    // a signature, not a definition with parameter nodes: its parameters
    // are those of the signature.
    std::vector<const Node *> vps;
    if (sig->isGeneric())
      vps = valueParamsOf(*sig);
    size_t arity = sig->isGeneric() ? vps.size() : sig->params.size();
    auto paramName = [&](size_t i) {
      return sig->isGeneric() ? vps[i]->text : sig->params[i].name;
    };
    std::string why;
    if (arity != args.size())
      why = cat("takes ", plural(arity, "argument"));
    std::map<std::string, Type> bound;
    for (size_t i = 0; i < args.size() && why.empty(); ++i) {
      if (isFunction(*args[i])) {
        why = cat("'", paramName(i), "' takes a value, and argument ", i + 1,
                  " is a function");
        break;
      }
      Type t = known(*args[i]);
      if (!t)
        continue;
      if (sig->isGeneric()) {
        const Node &q = *vps[i];
        if (!q.kids.empty() && q.kids[0]->kind == NodeKind::Annot &&
            !types_.unify(*q.kids[0], t, sig->typeParams, bound))
          why = cat("argument ", i + 1, " has type ", typeName(t),
                    ", which does not fit '", q.text, "'");
      } else if (t != sig->params[i].type &&
                 !converts(t, sig->params[i].type)) {
        why = cat("argument ", i + 1, " has type ", typeName(t));
      }
    }
    if (!why.empty()) {
      rejected.push_back(cat(label, ": ", why));
      continue;
    }
    values.push_back(sig);
    notes.emplace_back(label, false);
  }
  size_t viable = viableHofs.size() + values.size();
  std::string outcome;
  if (viable == 1)
    notes.back().second = true;
  else
    outcome = viable ? "it is ambiguous" : "no candidate is left";
  if (options_.explanations && !checking_ &&
      n.loc.line == options_.explainLine) {
    auto note = [&](std::string m) {
      options_.explanations->push_back({n.loc, std::move(m)});
    };
    note(cat("the call of '", name, "' has ",
             plural(viable + rejected.size(), "candidate")));
    for (auto &[label, chosen] : notes)
      note(cat("  ", label, (chosen ? ": viable, and chosen" : ": viable")));
    for (const std::string &r : rejected)
      note(cat("  removed: ", r));
    if (!outcome.empty())
      note(cat("  ", outcome));
  }
  if (viable == 0) {
    std::string list;
    for (const std::string &r : rejected)
      list += cat("\n  ", r);
    return fail(n, cat("no '", name, "' takes these arguments:", list));
  }
  if (viable > 1) {
    std::string list;
    for (auto &[label, chosen] : notes)
      list += cat("\n  ", label);
    return fail(n, cat("the call of '", name,
                       "' is ambiguous; these all "
                       "fit:",
                       list));
  }
  if (!viableHofs.empty())
    return genHigherOrderCall(n, *viableHofs[0], targs, args, expected);
  sema::FuncSig &sig = *values[0];
  if (sig.isGeneric())
    return genGenericCall(n, sig, targs, args, expected);
  if (targs)
    return fail(*targs, cat("'", name,
                            "' is not generic, so it takes no "
                            "type arguments"));
  return genCall(n, sig, args);
}

// The type parameters of a generic higher-order function that its
// arguments fix before any lambda is made: from named values, and from
// the written types of typed lambdas, function objects and named
// functions (ADR 0044, section 2). An untyped lambda then takes its
// parameter types from these.
std::map<std::string, Type>
Gen::deduceFromArguments(const sema::FuncSig &hof,
                         const std::vector<const Node *> &valueParams,
                         const std::vector<const Node *> &args) {
  std::map<std::string, Type> bound;
  if (hof.typeParams.empty())
    return bound;
  const std::vector<std::string> &tps = hof.typeParams;
  for (size_t i = 0; i < args.size() && i < valueParams.size(); ++i) {
    const Node &p = *valueParams[i];
    const Node &a = *args[i];
    if (p.kids.empty() || p.kids[0]->kind != NodeKind::Annot)
      continue;
    BindingPtr local =
        a.kind == NodeKind::Name && a.flags.empty() ? lookup(a.text) : nullptr;
    if (!sema::isFunctionParam(p)) {
      if (local)
        (void)types_.unify(*p.kids[0], local->type, tps, bound);
      continue;
    }
    Arrow arrow = arrowOf(*p.kids[0]->kids[1]);
    std::vector<Type> doms;
    Type result;
    if (a.kind == NodeKind::Lambda) {
      for (const NodePtr &k : a.kids) {
        if (k->kind == NodeKind::LParam)
          doms.push_back(k->kids.size() > 1 &&
                                 k->kids[1]->kind == NodeKind::Annot &&
                                 k->kids[1]->kids[1]->kind != NodeKind::TypeKind
                             ? quietResolve(*k->kids[1])
                             : Type());
        if (k->kind == NodeKind::RetAnnot && !k->kids.empty() &&
            k->kids[0]->kind == NodeKind::Annot)
          result = quietResolve(*k->kids[0]);
      }
    } else if (local) {
      if (const sema::FuncSig *ap =
              applyFor(local->type, arrow.domains.size())) {
        for (size_t j = 1; j < ap->params.size(); ++j)
          doms.push_back(ap->params[j].type);
        result = ap->result;
      }
    } else if (a.kind == NodeKind::Name && a.flags.empty()) {
      std::vector<sema::FuncSig *> set = overloadSet(a.text);
      if (set.size() == 1 && !set[0]->isGeneric()) {
        for (const sema::Param &q : set[0]->params)
          doms.push_back(q.type);
        result = set[0]->result;
      }
    }
    for (size_t j = 0; j < doms.size() && j < arrow.domains.size(); ++j)
      if (doms[j])
        (void)types_.unify(*arrow.domains[j]->kids[1], doms[j], tps, bound);
    if (result)
      (void)types_.unify(*arrow.result, result, tps, bound);
  }
  return bound;
}

// A written type resolved without reporting errors: a deduction that
// does not work out is reported where the type is used.
Type Gen::quietResolve(const Node &annot) {
  size_t errors = diags_.count();
  Type t = types_.resolveAnnot(annot);
  diags_.truncate(errors);
  return t;
}

// The function a partial application `f a` applies: a lone top-level
// function of more parameters than the arguments given (ADR 0044, step
// 7).
const sema::FuncSig *Gen::partialOf(const Node &n) {
  if (n.kind != NodeKind::Apply || n.kids.size() < 2 ||
      n.kids[0]->kind != NodeKind::Name || !n.kids[0]->flags.empty() ||
      lookup(n.kids[0]->text))
    return nullptr;
  std::vector<sema::FuncSig *> set = overloadSet(n.kids[0]->text);
  if (set.size() != 1 || set[0]->isGeneric() || set[0]->isHigherOrder())
    return nullptr;
  ensureStaticParams(*set[0]);
  return writtenParams(*set[0]) > n.kids.size() - 1 ? set[0] : nullptr;
}

// The parameters a call writes arguments for: all but the buffers of
// statics' instances, which the caller passes for it (ADR 0120).
size_t Gen::writtenParams(const sema::FuncSig &sig) {
  return static_cast<size_t>(llvm::count_if(
      sig.params, [](const sema::Param &p) { return !p.isStatic; }));
}

// An error for a function that uses module state given as a value:
// whoever calls it would write the state without saying so.
bool Gen::refuseStateValue(const Node &at, const sema::FuncSig &f) {
  // Another module's state is moved by that module's code, whoever calls it,
  // and the entry of a reference binds it as it does a static.
  if (!f.item ||
      llvm::all_of(sema::statesTaken(*f.item), [&](const std::string &s) {
        return options_.moduleState->states.at(s)->foreign;
      }))
    return false;
  failStateValue(at, f);
  return true;
}

void Gen::failStateValue(const Node &at, const sema::FuncSig &f) {
  fail(at, cat("'", f.source(),
               "' uses its module's state, so it cannot be passed as a "
               "function yet: call it where the state is in scope"));
}

// `f a` with parameters left is `let [a] (x : t) => f a x`: a local
// argument is captured (copied, or borrowed when it cannot be), a
// literal is written in, and anything else must be bound first.
const Node *Gen::partialLambda(const Node &n, const sema::FuncSig &f) {
  if (refuseStateValue(n, f))
    return nullptr;
  syntax::SourceLoc at = n.loc;
  auto lam = syntax::makeNode(NodeKind::Lambda, at);
  auto caps = syntax::makeNode(NodeKind::Captures, at);
  auto body = syntax::makeNode(NodeKind::Apply, at);
  body->add(syntax::makeNode(NodeKind::Name, at, f.source()));
  for (size_t i = 1; i < n.kids.size(); ++i) {
    const Node &a = *n.kids[i];
    if (a.kind == NodeKind::Name && a.flags.empty()) {
      if (BindingPtr b = lookup(a.text)) {
        Node *c = caps->add(syntax::makeNode(NodeKind::Capture, a.loc, a.text));
        if (!copied(b->type))
          c->flags = "borrowed";
      }
    } else if (!isLiteral(a) && a.kind != NodeKind::Unit) {
      fail(a, cat("a partial application captures its arguments: bind this "
                  "one with 'let' first, as in 'let k = ... in ",
                  f.source(), " k'"));
      return nullptr;
    }
    body->add(syntax::clone(a));
  }
  if (!caps->kids.empty())
    lam->add(std::move(caps));
  std::vector<const Node *> fps = valueParamsOf(f);
  for (size_t j = n.kids.size() - 1; j < fps.size(); ++j) {
    std::string name = cat("arg#", j);
    Node *lp = lam->add(syntax::makeNode(NodeKind::LParam, at));
    lp->add(syntax::makeNode(NodeKind::PVar, at, name));
    lp->add(syntax::clone(*fps[j]->kids[0]));
    body->add(syntax::makeNode(NodeKind::Name, at, name));
  }
  if (const Node *ret = retAnnotOf(f))
    lam->add(retAnnotNode(syntax::clone(*ret), at));
  lam->add(std::move(body));
  return keep(std::move(lam));
}

// A call of a higher-order function: to its specialisation at these
// function arguments, `find[lambda@f.pia:12:9]`, made on first use, with
// the other arguments.
R Gen::genHigherOrderCall(const Node &n, const sema::FuncSig &hof,
                          const Node *targs,
                          const std::vector<const Node *> &args,
                          Type expected) {
  // A spec function over function values, such as a law, is what
  // contracts call (ADR 0044, section 5).
  // A lemma over function values is ghost code too, called as a step
  // of a proof, as `map_split` is in Pia.Exec's join theorem (ADR 0106).
  if ((contract_ || ghost_) && !hasFlag(*hof.item, "spec") &&
      !hasFlag(*hof.item, "lemma"))
    return fail(n, "only a spec function or a lemma that takes a "
                   "function can be called in a contract (ADR 0044)");
  std::vector<const Node *> valueParams = valueParamsOf(hof);
  if (args.size() != valueParams.size())
    return fail(n,
                cat("'", hof.source(), "' takes ",
                    plural(valueParams.size(), "argument"), ", given ",
                    args.size(), "; partial application is not supported yet"));
  std::map<std::string, Type> bound =
      deduceFromArguments(hof, valueParams, args);
  std::vector<std::string> symbols, given;
  std::map<std::string, std::string> rename;
  // A cost clause on a function parameter counts the calls of what it
  // is given: the lambda, or the named function, through the wrapper
  // with the arrow's contract too, and for an object or a closure its
  // `apply`, which counts every `apply` and so never undercounts (ADR
  // 0062, section 2).
  std::map<std::string, std::string> counted;
  // The parameters given a lambda without captures, which nothing else
  // can call: the proof over any function argument counts its calls.
  std::set<std::string> lambdaGiven;
  // Function objects: each parameter's type, and what its applications
  // call, `apply` or a wrapper with the arrow's contract.
  std::map<std::string, std::pair<Type, std::string>> objects;
  // The function parameters given closures that write a capture: the
  // specialisation takes them `inout`, and each call writes back.
  std::set<std::string> writing;
  struct ScopeGuard {
    Gen &g;
    bool pushed = false;
    ~ScopeGuard() {
      if (pushed)
        g.popScope();
    }
  } hidden{*this};
  std::vector<const Node *> rest;
  for (size_t i = 0; i < args.size(); ++i) {
    const Node &p = *valueParams[i];
    if (!sema::isFunctionParam(p)) {
      rest.push_back(args[i]);
      continue;
    }
    Arrow arrow = arrowOf(*p.kids[0]->kids[1]);
    std::string what = cat("'", p.text, "' of '", hof.source(), "'");
    // `lt 3`, a partial application, is a lambda of what is left.
    const Node *argNode = args[i];
    if (const sema::FuncSig *f = partialOf(*argNode)) {
      argNode = partialLambda(*argNode, *f);
      if (!argNode)
        return std::nullopt;
    }
    const Node &a = *argNode;
    std::optional<std::string> symbol;
    BindingPtr g =
        a.kind == NodeKind::Name && a.flags.empty() ? lookup(a.text) : nullptr;
    if (g && mlir::isa<RecordType>(g->type)) {
      const sema::FuncSig *ap = applyFor(g->type, arrow.domains.size());
      if (!ap)
        return fail(a, cat(what, " is a function, and '", a.text,
                           "' has "
                           "type ",
                           typeName(g->type),
                           ", which has no "
                           "'apply' taking ",
                           plural(arrow.domains.size(), "argument"),
                           " after it, so it is not a function object"));
      std::string tname = writtenName(g->type);
      if (tname.empty())
        return fail(a, cat("a function object of the generic type ",
                           typeName(g->type), " cannot be passed yet"));
      if (!g->refs.empty()) {
        if (!effectfulArrow(arrow))
          return fail(a, cat("'", a.text,
                             "' writes a captured variable, "
                             "and ",
                             what,
                             " is not a function type that "
                             "may: write it as '(",
                             p.text,
                             " : inout t -> "
                             "unit)' (ADR 0044, section 6)"));
        writing.insert(p.text);
      }
      std::optional<std::string> via = objectApply(a, *ap, arrow);
      if (!via)
        return std::nullopt;
      objects[p.text] = {g->type, *via};
      given.push_back(ap->name);
      counted[p.text] = "apply";
      // A stand-in's `apply` is the parameter of the function proved
      // over any argument: the body here cannot name it, and what it
      // calls is that function's cost, not this one's.
      if (standIns_.contains(g->type))
        lambdaGiven.insert(p.text);
      symbols.push_back(tname);
      rest.push_back(args[i]);
      continue;
    }
    if (a.kind == NodeKind::Lambda) {
      std::optional<Captures> caps = capturesOf(a);
      if (!caps)
        return std::nullopt;
      if (!caps->empty()) {
        // A lambda that captures is passed as its closure, a function
        // object whose fields are the captures.
        std::optional<Closure> c =
            closureOf(a, &arrow, hof.typeParams, what, *caps, &bound);
        if (!c)
          return std::nullopt;
        std::optional<std::string> via =
            objectApply(a, sigs_.at(c->apply), arrow);
        if (!via)
          return std::nullopt;
        objects[p.text] = {c->type, *via};
        counted[p.text] = "apply";
        lambdaGiven.insert(p.text);
        symbols.push_back(typeName(c->type));
        given.push_back(c->apply);
        if (effectful(*caps)) {
          if (!effectfulArrow(arrow))
            return fail(a, cat("this lambda writes a captured variable, and ",
                               what,
                               " is not a function type that may: "
                               "write it as '(",
                               p.text,
                               " : inout t -> "
                               "unit)' (ADR 0044, section 6)"));
          // Made here, in a hidden mutable local the call threads, so
          // its writes reach the captured variables after the call.
          R v = genExpr(*c->value, c->type);
          if (!v)
            return std::nullopt;
          if (!hidden.pushed) {
            pushScope();
            hidden.pushed = true;
          }
          std::string name = std::string(kSelf) + placeOf(a);
          BindingPtr hb = bind(name, v->value, c->type, true);
          hb->refs = c->refs;
          hb->lenders = c->lenders;
          hb->written = c->written;
          writing.insert(p.text);
          rest.push_back(keep(syntax::makeNode(NodeKind::Name, a.loc, name)));
          continue;
        }
        rest.push_back(c->value);
        continue;
      }
      symbol = liftLambda(a, &arrow, hof.typeParams, what, nullptr, &bound);
      lambdaGiven.insert(p.text);
    } else if (namesFunction(a)) {
      symbol = functionArgument(a, arrow, what);
      // A lambda passed on by the specialisation it was given to: only
      // the parameter reaches it, as when it was given.
      if (symbol && llvm::StringRef(*symbol).starts_with("lambda@"))
        lambdaGiven.insert(p.text);
    } else if (a.kind == NodeKind::Name && a.flags.empty() &&
               hofs_.count(a.text)) {
      return fail(a, cat("'", a.text,
                         "' is a higher-order function, and "
                         "passing one comes later (ADR 0044)"));
    } else {
      return fail(a, cat(what, " is a function: pass a lambda, as in "
                               "'(let (x : u8) => x > 3)', or the name of a "
                               "top-level function; other function values come "
                               "later (ADR 0044)"));
    }
    if (!symbol)
      return std::nullopt;
    symbols.push_back(*symbol);
    given.push_back(*symbol);
    rename[p.text] = *symbol;
    counted[p.text] = *symbol;
    if (namesFunction(a))
      if (std::vector<sema::FuncSig *> set = overloadSet(
              a.kind == NodeKind::Instantiate ? a.kids[0]->text : a.text);
          set.size() == 1)
        counted[p.text] = set[0]->source();
  }
  // A specialisation of the program's own `apply` at a closure must not
  // take the name of the closure's, `apply[lambda@f.pia:12:9]` (#1833).
  std::string key =
      cat(hof.name == "apply" && !objects.empty() ? "apply#own" : hof.name, "[",
          llvm::join(symbols, ", "), "]");
  auto it = sigs_.find(key);
  if (it == sigs_.end()) {
    NodePtr item = syntax::clone(*hof.item);
    item->text = key;
    std::vector<NodePtr> &ps = item->kids[0]->kids;
    // A function object stays a parameter, of its own type, and each
    // application of it calls its `apply`.
    for (NodePtr &q : ps)
      if (auto o = objects.find(q->text);
          sema::isFunctionParam(*q) && o != objects.end()) {
        q->kids[0]->kids[1] = syntax::makeNode(NodeKind::TypeName, q->loc,
                                               writtenName(o->second.first));
        if (writing.count(q->text))
          q->kids[0]->kids[0]->text = "inout mutable";
      }
    for (auto &[name, object] : objects)
      applyThrough(*item, name, object.second);
    ps.erase(std::remove_if(
                 ps.begin(), ps.end(),
                 [](const NodePtr &q) { return sema::isFunctionParam(*q); }),
             ps.end());
    renameSpent(*item, counted);
    renameNames(*item, rename, nullptr);
    if (item->kids.size() > 2 && item->kids[2]->kind == NodeKind::Contracts)
      for (NodePtr &c : item->kids[2]->kids)
        if (auto to = counted.find(c->text);
            c->kind == NodeKind::Costs && to != counted.end())
          c->text = to->second;
    sema::FuncSig sig;
    sig.name = key;
    sig.item = item.get();
    sig.typeParams = hof.typeParams;
    sig.valueParams = hof.valueParams;
    synthesized_.push_back(std::move(item));
    if (!sig.isGeneric()) {
      if (!sema::resolveSignature(sig, types_, diags_))
        return std::nullopt;
      pendingInstances_.push_back(key);
    }
    it = sigs_.emplace(key, std::move(sig)).first;
    givenFunctions_[key] = given;
    addOverload(key, key);
    // Discharged by the higher-order function's proof, unless a closure
    // writes through it, which the proof does not cover, or a cost
    // clause counts a function the body may call besides through the
    // parameter, or that calls itself: the proof counts applications.
    // A lambda, a closure or a stand-in is reached only through the
    // parameter, since the body cannot name it, and it cannot call
    // itself; a named function or another object's `apply` may do
    // either.
    bool countsMore = false;
    if (hof.item->kids.size() > 2 &&
        hof.item->kids[2]->kind == NodeKind::Contracts)
      for (const NodePtr &c : hof.item->kids[2]->kids)
        countsMore |= c->kind == NodeKind::Costs && counted.count(c->text) &&
                      !lambdaGiven.count(c->text);
    if (auto p = hofProof_.find(hof.name);
        p != hofProof_.end() && writing.empty() && !countsMore)
      provedBy_[key] = p->second;
  }
  sema::FuncSig &spec = it->second;
  if (spec.isGeneric())
    return genGenericCall(n, spec, targs, rest, expected, &bound);
  if (targs)
    return fail(*targs, cat("'", hof.source(),
                            "' is not generic, so it takes "
                            "no type arguments"));
  return genCall(n, spec, rest);
}

} // namespace pia::irgen
