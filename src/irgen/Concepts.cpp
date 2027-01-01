// Gen's methods for concepts and their requirements.
#include "irgen/Gen.h"

namespace pia::irgen {

// A `where` predicate as written: `size_of t <= 8`. Only an argument of
// a call is parenthesised.
std::string Gen::predicateText(const Node &n, bool nested) {
  static const std::map<std::string, std::string> infix = {
      {"eq", "="},  {"ne", "<>"},       {"lt", "<"},     {"gt", ">"},
      {"le", "<="}, {"ge", ">="},       {"add", "+"},    {"sub", "-"},
      {"mul", "*"}, {"div", "/"},       {"rem", "%"},    {"and", "&&"},
      {"or", "||"}, {"implies", "==>"}, {"iff", "<==>"},
  };
  switch (n.kind) {
  case NodeKind::Name:
  case NodeKind::IntLit:
  case NodeKind::BoolLit:
  case NodeKind::TypeName:
    return n.text;
  case NodeKind::StringLit:
    return cat("\"", n.text, "\"");
  case NodeKind::Apply: {
    std::string out;
    auto op = n.kids[0]->kind == NodeKind::Name ? infix.find(n.kids[0]->text)
                                                : infix.end();
    if (op != infix.end() && n.kids.size() == 3)
      out = cat(predicateText(*n.kids[1]), " ", op->second, " ",
                predicateText(*n.kids[2]));
    else
      for (size_t i = 0; i < n.kids.size(); ++i)
        out += (i ? " " : "") + predicateText(*n.kids[i], true);
    return nested ? cat("(", out, ")") : out;
  }
  default:
    return "...";
  }
}

// Why the predicate `q` of a `where` is false for the type arguments
// `bound`, or nothing when it holds. With a stand-in among them, it holds
// only when the generic being defined promises the same predicate.
std::optional<std::string>
Gen::predicateUnmet(const Node &q, const std::map<std::string, Type> &bound,
                    const std::set<std::string> &valueNames) {
  std::string text = predicateText(q);
  std::vector<const Node *> metas;
  metaNamesIn(q, metas);
  for (const Node *m : metas)
    if (reportNotTotal(m->text, m->loc, "a constraint"))
      return cat("its constraint '", text, "' may not terminate");
  bool abstract = false;
  std::map<std::string, std::string> rename;
  for (auto &[name, t] : bound)
    if (archetypes_.count(t)) {
      abstract = true;
      rename[name] = archetypes_.at(t).name;
    }
  if (abstract) {
    auto dumped = [](const Node &n) {
      std::ostringstream os;
      syntax::dump(os, n);
      return os.str();
    };
    NodePtr copy = syntax::clone(q);
    renameNames(*copy, rename, nullptr);
    std::string want = dumped(*copy);
    for (auto &[t, a] : archetypes_)
      for (const Node *p : a.predicates)
        if (dumped(*p) == want)
          return std::nullopt;
    return cat("the constraint '", text,
               "' is not promised by the "
               "constraints of the function being defined");
  }
  std::vector<std::pair<std::string, meta::ValuePtr>> env;
  std::string forTypes;
  for (auto &[name, t] : bound) {
    // A type's value parameter, `k`, is its integer (ADR 0087).
    auto single = mlir::dyn_cast<IntType>(t);
    if (valueNames.count(name) && single) {
      meta::Value n;
      n.kind = meta::Value::Kind::Int;
      n.i = single.getLo().getSExtValue();
      env.emplace_back(name, std::make_shared<const meta::Value>(std::move(n)));
      forTypes += cat((forTypes.empty() ? "" : ", "), name, " = ",
                      llvm::toString(single.getLo(), 10, true));
      continue;
    }
    env.emplace_back(name, typeValue(t));
    forTypes +=
        cat((forTypes.empty() ? "" : ", "), name, " = ", sema::typeName(t));
  }
  interp_.setSite(q.loc);
  try {
    meta::ValuePtr v = interp_.evalWith(q, env);
    if (v->kind != meta::Value::Kind::Bool) {
      diags_.error(q.loc, cat("the constraint '", text,
                              "' must be a bool, "
                              "but it is ",
                              meta::Interpreter::kindName(v->kind)));
      return cat("its constraint '", text, "' is not a bool");
    }
    if (v->b)
      return std::nullopt;
    return cat("the constraint '", text, "' is false for ", forTypes);
  } catch (const meta::MetaError &e) {
    // The metaprograms a constraint uses terminate, so a failure removes
    // the candidate, with the reason (ADR 0035). Running out of steps
    // anyway is the compiler's fault.
    std::string why = cat("the constraint '", text,
                          "' cannot be checked "
                          "for ",
                          forTypes, ": ", metaFailure(e));
    if (isInternal(e))
      diags_.error(q.loc, why);
    return why;
  } catch (const meta::Deferred &d) {
    diags_.error(q.loc, cat("the constraint '", text, "' needs the type '",
                            d.type, "'"));
  }
  return cat("its constraint '", text, "' cannot be checked");
}

// Records every concept and checks its form, then checks that each
// generic function's constraints name concepts with the right number of
// type arguments.
void Gen::collectConcepts(const Node &program) {
  // Reported in source order once everything is checked.
  std::vector<std::pair<syntax::SourceLoc, std::string>> errors;
  auto error = [&](syntax::SourceLoc at, std::string message) {
    errors.emplace_back(at, std::move(message));
  };
  std::vector<const syntax::NodePtr *> items;
  if (knownConcepts_)
    for (const syntax::NodePtr &item : knownConcepts_->kids)
      items.push_back(&item);
  for (const syntax::NodePtr &item : program.kids)
    items.push_back(&item);
  for (const syntax::NodePtr *itemPtr : items) {
    const syntax::NodePtr &item = *itemPtr;
    if (!syntax::isConceptItem(*item))
      continue;
    const std::string &name = item->text;
    if (overloads_.count(name) || types_.named(name) || types_.generic(name) ||
        concepts_.count(name)) {
      error(item->loc, cat("'", name, "' is already defined"));
      continue;
    }
    bool ok = true;
    for (const syntax::NodePtr &p : item->kids[0]->kids)
      if (!sema::isTypeParam(*p)) {
        error(p->loc, "a concept's parameters are types, as in "
                      "'(t : type)'");
        ok = false;
      }
    const Node &body = *item->kids[3];
    if (body.kind != NodeKind::Sig) {
      error(body.loc, "a concept's body must be a 'sig ... end' "
                      "for now");
      continue;
    }
    for (const syntax::NodePtr &r : body.kids) {
      if (r->kind == NodeKind::SigVal) {
        const Node &annot = *r->kids[0];
        // A requirement that is not an arrow is a constant, as a
        // monoid's `let empty : t`: met by a top-level `let` of that
        // type, a function of no parameters (ADR 0106, section 4).
        for (const Node *a = annot.kids[1].get();
             a->kind == NodeKind::ArrowType; a = a->kids[1].get())
          if (takesUnit(*a->kids[0]) &&
              !(a == annot.kids[1].get() && takesNothing(*a)))
            error(a->kids[0]->loc,
                  cat("the requirement '", r->text,
                      "' takes unit, which no function's parameter is; a "
                      "function that takes nothing has type '() -> t', "
                      "and is called by its name"));
        if (annot.kids[1]->kind != NodeKind::ArrowType) {
        } else if (!r->kids[2]->kids.empty()) {
          for (const Node *d = annot.kids[1].get();
               d->kind == NodeKind::ArrowType; d = d->kids[1].get())
            if (d->kids[0]->text.empty()) {
              error(r->loc, cat("the requirement '", r->text,
                                "' has a contract, so it must name "
                                "its parameters, as in '(a : t) -> "
                                "bool'"));
              ok = false;
              break;
            }
        }
      } else if (r->kind == NodeKind::SigInclude) {
        // Checked once every concept is known.
      } else if (r->kind == NodeKind::SigLemma) {
      } else {
        error(r->loc, "a concept may hold functions, laws and "
                      "'include' for now; type requirements are not "
                      "supported yet");
        ok = false;
      }
    }
    if (ok) {
      concepts_[name] = item.get();
      requirementIndex_.any = false;
    }
  }
  for (auto &[name, item] : concepts_)
    for (const syntax::NodePtr &r : item->kids[3]->kids)
      if (r->kind == NodeKind::SigInclude)
        checkConceptUse(r->text, r->kids.size(), r->loc, errors);
  // Adapters: `let adapter name : C u8 = struct ... end`.
  for (const syntax::NodePtr &item : program.kids) {
    if (item->kind != NodeKind::Adapter)
      continue;
    const std::string &name = item->text;
    const Node &target = *item->kids[0];
    std::string cname;
    std::vector<const Node *> argNodes;
    if (target.kind == NodeKind::TypeApp) {
      cname = target.kids[0]->text;
      for (size_t i = 1; i < target.kids.size(); ++i)
        argNodes.push_back(target.kids[i].get());
    } else if (target.kind == NodeKind::TypeName) {
      cname = target.text;
    }
    if (overloads_.count(name) || concepts_.count(name) ||
        adapters_.count(name) || types_.named(name)) {
      error(item->loc, cat("'", name, "' is already defined"));
      continue;
    }
    size_t before = errors.size();
    checkConceptUse(cname, argNodes.size(), target.loc, errors);
    if (errors.size() != before)
      continue;
    AdapterInfo a;
    a.name = name;
    std::vector<Type> args;
    bool ok = true;
    for (const Node *n : argNodes) {
      Type t = types_.resolve(*n);
      ok = ok && t;
      args.push_back(t);
    }
    if (!ok)
      continue;
    a.key = cat(cname, "<", spellTypes(args), ">");
    a.spelled = cname;
    for (Type t : args)
      a.spelled += cat(" ", typeName(t));
    for (auto &[symbol, sig] : sigs_) {
      if (sig.adapter != name)
        continue;
      if (sig.isGeneric()) {
        error(sig.item->loc, "an adapter's functions are not generic for "
                             "now");
        ok = false;
      }
      a.fns[sig.source()].push_back(symbol);
    }
    if (ok)
      adapters_[name] = std::move(a);
  }
  for (auto &[symbol, sig] : sigs_) {
    if (!sig.isGeneric())
      continue;
    for (const syntax::NodePtr &p : sig.item->kids[0]->kids) {
      const Node *pred = wherePredicate(*p);
      if (!pred)
        continue;
      std::vector<const Node *> cs, preds;
      if (!constraintsOf(*pred, cs, &preds)) {
        error(pred->loc, "a 'where' on a type parameter names "
                         "concepts, as in 'where Ord t' or "
                         "'where Eq t && Hash t', or states a "
                         "predicate, as in 'where size_of t <= 8'");
        continue;
      }
      // A metaprogram a constraint uses must terminate (ADR 0035).
      for (const Node *q : preds) {
        std::vector<const Node *> metas;
        metaNamesIn(*q, metas);
        for (const Node *m : metas)
          reportNotTotal(m->text, m->loc, "a constraint");
      }
      // A concept is met or not, and only '&&' joins it to the rest.
      for (const Node *q : preds)
        if (const Node *c = conceptIn(*q))
          error(c->loc, cat("the concept '", c->text,
                            "' can only be "
                            "joined to other constraints by '&&'"));
      for (const Node *c : cs) {
        checkConceptUse(c->kids[0]->text, c->kids.size() - 1, c->loc, errors);
        for (size_t i = 1; i < c->kids.size(); ++i)
          if (!conceptArgNode(*c->kids[i]))
            error(c->kids[i]->loc,
                  "a concept's argument is a type: a name, a generic "
                  "type's application, or a tuple of types, as in "
                  "'(u8, u16)'");
      }
    }
  }
  std::stable_sort(errors.begin(), errors.end(), [](auto &a, auto &b) {
    return std::make_pair(a.first.line, a.first.column) <
           std::make_pair(b.first.line, b.first.column);
  });
  for (auto &[at, message] : errors)
    diags_.error(at, message);
}

void Gen::checkConceptUse(
    const std::string &name, size_t given, syntax::SourceLoc at,
    std::vector<std::pair<syntax::SourceLoc, std::string>> &errors) {
  auto error = [&](syntax::SourceLoc l, std::string message) {
    errors.emplace_back(l, std::move(message));
  };
  auto it = concepts_.find(name);
  if (it == concepts_.end()) {
    error(at, cat("'", name, "' is not a concept"));
    return;
  }
  size_t want = 0;
  for (const syntax::NodePtr &p : it->second->kids[0]->kids)
    if (sema::isTypeParam(*p))
      ++want;
  if (want != given)
    error(at, cat("'", name, "' takes ", plural(want, "type argument"),
                  ", given ", given));
}

// The `where` of a type parameter, `(t : type where Ord t)`, or null.
const Node *Gen::wherePredicate(const Node &param) {
  if (!sema::isTypeParam(param))
    return nullptr;
  const Node &annot = *param.kids[0];
  return annot.kids.size() > 2 && annot.kids[2]->kind != NodeKind::None
             ? annot.kids[2].get()
             : nullptr;
}

// The constraints of a `where`, joined by `&&` (which expands to
// `and`): concepts, `C t`, go to `out`, and predicates over types, such
// as `size_of t <= 8` (ADR 0035), to `preds`. False for anything else.
bool Gen::constraintsOf(const Node &pred, std::vector<const Node *> &out,
                        std::vector<const Node *> *preds) {
  if (isPredicate(pred)) {
    if (preds)
      preds->push_back(&pred);
    return true;
  }
  if (pred.kind != NodeKind::Apply || pred.kids.empty() ||
      pred.kids[0]->kind != NodeKind::Name)
    return false;
  if (pred.kids[0]->text == "and" && pred.kids.size() == 3)
    return constraintsOf(*pred.kids[1], out, preds) &&
           constraintsOf(*pred.kids[2], out, preds);
  out.push_back(&pred);
  return true;
}

// A name of a concept inside `n`, or null.
const Node *Gen::conceptIn(const Node &root) const {
  return firstNode(root, [&](const Node &n) {
    return n.kind == NodeKind::Name && concepts_.count(n.text);
  });
}

// Whether a conjunct of a `where` is a predicate over types rather than
// a concept: a comparison or a connective other than `&&`, a bool, or a
// call of a type-level metaprogram that returns a bool.
bool Gen::isPredicate(const Node &n) const {
  if (n.kind == NodeKind::BoolLit)
    return true;
  if (n.kind != NodeKind::Apply || n.kids.empty() ||
      n.kids[0]->kind != NodeKind::Name)
    return false;
  static const std::set<std::string> ops = {
      "eq", "ne", "lt", "gt", "le", "ge", "or", "implies", "iff",
  };
  const std::string &head = n.kids[0]->text;
  return ops.count(head) || typePredicates_.count(head);
}

std::string Gen::spellTypes(const std::vector<Type> &ts) {
  std::string out;
  for (size_t i = 0; i < ts.size(); ++i)
    out += (i ? ", " : "") + sema::typeName(ts[i]);
  return out;
}

// Why the type arguments `bound` do not meet the constraints of
// `generic`, or nothing when they do (the use check).
std::optional<std::string> Gen::constraintsUnmet(
    const sema::FuncSig &generic, const std::map<std::string, Type> &bound,
    const std::map<std::string, std::string> &named, Choice *choice) {
  for (auto &[cname, adapter] : named) {
    bool constrains = false;
    for (const syntax::NodePtr &p : generic.item->kids[0]->kids)
      if (const Node *pred = wherePredicate(*p)) {
        std::vector<const Node *> cs;
        constraintsOf(*pred, cs);
        for (const Node *c : cs)
          constrains |= c->kids[0]->text == cname;
      }
    if (!constrains)
      return cat("'", generic.name, "' has no constraint '", cname, "' for '",
                 adapter, "' to adapt");
  }
  for (const syntax::NodePtr &p : generic.item->kids[0]->kids) {
    const Node *pred = wherePredicate(*p);
    if (!pred)
      continue;
    std::vector<const Node *> cs, preds;
    constraintsOf(*pred, cs, &preds);
    for (const Node *q : preds)
      if (std::optional<std::string> why = predicateUnmet(*q, bound))
        return why;
    for (const Node *c : cs) {
      std::vector<Type> args;
      if (!constraintArgs(*c, bound, args))
        return "a type in its constraints cannot be formed";
      const std::string &cname = c->kids[0]->text;
      if (std::optional<std::string> why =
              meetOrAdapt(generic, cname, args, named, choice))
        return why;
    }
  }
  return std::nullopt;
}

// Meets `cname` for `args` directly, or through an adapter: the one the
// call names, the one the function being generated chose, or else the
// only adapter for them in scope (ADR 0034, "Adapters"). Records the
// adapter in `choice`. The reason when neither works.
std::optional<std::string>
Gen::meetOrAdapt(const sema::FuncSig &generic, const std::string &cname,
                 const std::vector<Type> &args,
                 const std::map<std::string, std::string> &named,
                 Choice *choice) {
  std::string key = cat(cname, "<", spellTypes(args), ">");
  std::string types = spellTypes(args);
  std::string meet =
      cat(types, (args.size() > 1 ? " do" : " does"), " not meet ", cname);
  std::string chosen;
  if (auto n = named.find(cname); n != named.end()) {
    auto a = adapters_.find(n->second);
    if (a == adapters_.end())
      return cat("'", n->second, "' is not an adapter");
    if (a->second.key != key)
      return cat("'", n->second, "' adapts ", a->second.spelled, ", not ",
                 cname, " ", types);
    chosen = n->second;
  } else if (auto f = adapterFor_.find(key); f != adapterFor_.end()) {
    chosen = f->second;
  } else {
    std::optional<std::string> why = unmet(cname, args);
    if (!why)
      return std::nullopt;
    std::vector<std::string> found;
    for (auto &[name, a] : adapters_)
      if (a.key == key)
        found.push_back(name);
    if (found.empty())
      return cat(meet, ": ", *why);
    if (found.size() > 1)
      return cat(types, " meets ", cname, " through both '", found[0],
                 "' and '", found[1], "'; name one, as in '", generic.name, "<",
                 cname, " = ", found[0], ">'");
    chosen = found[0];
  }
  const AdapterInfo &a = adapters_.at(chosen);
  if (std::optional<std::string> why = unmet(cname, args, &a))
    return cat(meet, " through '", chosen, "': ", *why);
  if (choice) {
    choice->adapterFor[key] = chosen;
    for (auto &[name, symbols] : a.fns)
      for (const std::string &sym : symbols)
        if (!llvm::is_contained(choice->adapted[name], sym))
          choice->adapted[name].push_back(sym);
  }
  return std::nullopt;
}

// Whether `t` is a type made from type parameters, a record such as
// `Heap.global<t>`, whose module's generic functions may meet a concept
// for every argument (#849).
bool Gen::isBlanketSubject(Type t) {
  auto rec = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rec)
    return false;
  llvm::StringRef name = rec.getName();
  // A lambda's closure inside a generic body is made from that body's
  // type parameters, as `let [x] (e : k) : usize => cost of less e x`
  // over k: its own apply meets Function for them.
  return name.contains('<') || name.starts_with("lambda@");
}

// Why `args` do not meet the concept `cname`, or nothing when they do. Decided
// once per concept and arguments; laws and requirement contracts become
// lemmas, proved for those arguments.
std::optional<std::string> Gen::unmet(const std::string &cname,
                                      const std::vector<Type> &args,
                                      const AdapterInfo *via) {
  std::string key = cat(cname, "<", spellTypes(args), ">");
  if (via)
    key += cat(" by ", via->name);
  if (promised_.count(key))
    return std::nullopt;
  // A concept the generic's constraints do not promise is decided like
  // any other: its requirements are met by functions generic in the type
  // parameters, whose own constraints the promises meet, or not (#849).
  // So `Freeing (Heap.global t) t` holds for every t, and `Same t` for
  // every t with `Ord t` when a `same (t : type where Ord t)` is in
  // scope. Where nothing meets one at a type parameter itself, what is
  // missing is the constraint.
  auto notMet = [&](std::optional<std::string> why) {
    if (why && !args.empty() && !isBlanketSubject(args[0]))
      for (Type t : args)
        if (archetypes_.count(t))
          return std::optional<std::string>(
              cat("it is not promised by ", constraintsText(t)));
    return why;
  };
  if (fieldConcepts_.count(cname) && args.size() == 1)
    return notMet(whyStays(args[0], cname == "Sendable"
                                        ? &Crossing::sendable
                                        : &Crossing::shareable));
  // A generic that meets a requirement only if its own arguments already
  // meet the concept would be circular (genericMeeting).
  if (deciding_.count(key) && meetingGeneric_)
    return "it would meet it only through itself";
  if (auto it = met_.find(key); it != met_.end())
    return notMet(it->second);
  // An `include` that comes back to this concept adds nothing new.
  met_[key] = std::nullopt;
  deciding_.insert(key);
  const Node &item = *concepts_.at(cname);
  // An imported concept's requirements are met by functions of its
  // module too, as `Pia.Core.Order.less` meets Ord's `less` (ADR 0039).
  AdlScope adl(adlModule_, fromModule(item));
  // The modules of the records it is checked at, whose functions meet
  // its requirements by their own names (overloadSet).
  std::vector<std::string> outerModules =
      std::exchange(argModules_, recordModules(args));
  std::map<std::string, Type> scope;
  size_t i = 0;
  for (const syntax::NodePtr &p : item.kids[0]->kids)
    if (sema::isTypeParam(*p) && i < args.size())
      scope[p->text] = args[i++];
  std::vector<std::map<std::string, Type>> saved =
      types_.replaceTypeScopes({scope});
  size_t queued = queuedLog_.size(), matched = matchedLog_.size();
  std::string outer =
      std::exchange(requirer_, cat("the concept '", cname, "'"));
  std::optional<std::string> why = requirementsUnmet(item, key, scope, via);
  requirer_ = std::move(outer);
  argModules_ = std::move(outerModules);
  types_.replaceTypeScopes(std::move(saved));
  deciding_.erase(key);
  met_[key] = why;
  if (!why && !via)
    certify(fromModule(item), args, queued, matched);
  // What the use check queued, its laws and requirement contracts at
  // `args`, is what a generic's proof that took them as axioms rests on
  // at these types (trustItems). An included concept's own keep its name.
  if (!why)
    for (size_t i = queued; i < queuedLog_.size(); ++i)
      useChecks_.emplace(queuedLog_[i], key);
  return notMet(why);
}

// An imported concept met at types of its own module, or built-in ones,
// by functions of that module alone was checked there: a module proves
// every such instance its interfaces allow (checkModule). So the laws and
// requirement contracts queued for it are its module's proofs, which
// this program does not repeat (ADR 0039, step 6).
void Gen::certify(const std::string &from, const std::vector<Type> &args,
                  size_t queued, size_t matched) {
  if (from.empty())
    return;
  for (Type t : args) {
    if (mlir::isa<ArrayType, SliceType>(t))
      return;
    if (auto rec = mlir::dyn_cast<RecordType>(t))
      if (!llvm::StringRef(rec.getName()).starts_with(cat(from, ".")))
        return;
  }
  for (size_t i = matched; i < matchedLog_.size(); ++i) {
    const sema::FuncSig &sig = sigs_.at(matchedLog_[i]);
    if (!sig.item || fromModule(*sig.item) != from)
      return;
  }
  for (size_t i = queued; i < queuedLog_.size(); ++i)
    certified_[queuedLog_[i]] = from;
}

// Proves, in a module, each instance of the concepts its interfaces list
// that its exported functions meet at its own types or built-in ones, so
// importers can rely on it (certify). A type that does not meet a
// concept is no error, and leaves nothing to prove.
void Gen::proveExportedConcepts(const std::vector<std::string> &concepts) {
  llvm::SetVector<Type> types;
  auto candidate = [&](Type t) {
    if (!t || mlir::isa<ArrayType, SliceType>(t))
      return;
    if (auto rec = mlir::dyn_cast<RecordType>(t)) {
      llvm::StringRef name = rec.getName();
      if (name.contains('<') || name.contains('.'))
        return;
    }
    types.insert(t);
  };
  for (const auto &[symbol, path] : exports_) {
    const sema::FuncSig &sig = sigs_.at(symbol);
    for (const sema::Param &p : sig.params)
      candidate(p.type);
    candidate(sig.result);
  }
  for (const std::string &cname : concepts) {
    auto c = concepts_.find(cname);
    if (c == concepts_.end())
      continue;
    size_t params = 0;
    for (const syntax::NodePtr &p : c->second->kids[0]->kids)
      params += sema::isTypeParam(*p);
    if (params != 1)
      continue;
    for (Type t : types) {
      size_t queued = queuedLog_.size();
      std::vector<std::string> before(pendingInstances_.begin(),
                                      pendingInstances_.end());
      if (!unmet(cname, {t}))
        continue;
      // Unmet: what it queued for the requirements it did meet goes.
      for (size_t i = queued; i < queuedLog_.size(); ++i)
        sigs_.erase(queuedLog_[i]);
      pendingInstances_.assign(before.begin(), before.end());
      queuedLog_.resize(queued);
    }
  }
}

std::optional<std::string>
Gen::requirementsUnmet(const Node &item, const std::string &key,
                       const std::map<std::string, Type> &scope,
                       const AdapterInfo *via) {
  size_t matched = matchedLog_.size();
  for (const syntax::NodePtr &r : item.kids[3]->kids) {
    if (r->kind == NodeKind::SigInclude) {
      std::vector<Type> args;
      for (const syntax::NodePtr &a : r->kids) {
        Type t = types_.resolve(*a);
        if (!t)
          return "a type it includes cannot be formed";
        args.push_back(t);
      }
      if (std::optional<std::string> why = unmet(r->text, args, via))
        return cat(*why, " (from 'include ", r->text, "')");
    } else if (r->kind == NodeKind::SigVal) {
      if (std::optional<std::string> why =
              sigValUnmet(*r, key, scope, via, nullptr))
        return why;
    } else if (r->kind == NodeKind::SigLemma) {
      NodePtr contracts = syntax::clone(*r->kids[1]);
      // A law holds of a box over a concept when it is full, as the
      // requirements do (queueContractLemma).
      for (const syntax::NodePtr &p : r->kids[0]->kids) {
        if (p->kids.empty() || p->kids[0]->kind != NodeKind::Annot ||
            p->kids[0]->kids[1]->kind != NodeKind::TypeName)
          continue;
        auto t = scope.find(p->kids[0]->kids[1]->text);
        auto rt = t == scope.end() ? RecordType()
                                   : mlir::dyn_cast<RecordType>(t->second);
        if (!rt || !isConceptBox(rt.getName().str()))
          continue;
        Node *req =
            contracts->add(syntax::makeNode(NodeKind::Requires, r->loc));
        Node *full = req->add(syntax::makeNode(NodeKind::Apply, r->loc));
        full->add(syntax::makeNode(NodeKind::Name, r->loc, "full"));
        full->add(syntax::makeNode(NodeKind::Name, r->loc, p->text));
      }
      // A law that fails is the instance's fault, not the concept's, so
      // it is reported at the first function that met a requirement, in
      // this program, and named, since an imported concept's law has no
      // line here (ADR 0106, section 3).
      syntax::SourceLoc at = r->loc;
      NodePtr params = syntax::clone(*r->kids[0]);
      if (matchedLog_.size() > matched) {
        const sema::FuncSig &by = sigs_.at(matchedLog_[matched]);
        if (by.item && fromModule(*by.item).empty()) {
          at = by.item->loc;
          relocateTree(*params, at);
          relocateTree(*contracts, at);
        }
      }
      std::string symbol = cat(key, ".", r->text);
      lawClaims_[symbol] = cat("the law '", r->text, "' of ", key, " holds");
      queueLemma(symbol, std::move(params), std::move(contracts),
                 syntax::makeNode(NodeKind::Unit, at), scope, at, via);
    }
  }
  return std::nullopt;
}

// Whether a parameter taken with modifiers `have` meets a requirement's
// `want`. They must be the same, except that `moved` and a plain copy are
// one for a type that is copied: nothing @linear, no drop, no slice. So a
// container whose insert moves its keys, for keys that own bytes, still
// meets a concept that copies them at u32, and the other way round. A
// plain copy of a value that owns nothing also meets `borrowed`. A value
// that holds slices is only read by a function that takes it plain, so that
// function meets `moved`, and not the other way round.
bool Gen::modesMeet(const std::string &have, const std::string &want, Type t) {
  if (have == want)
    return true;
  // A function that only reads a value that holds slices also takes one it
  // was given to keep, as a lambda that borrows a slice does its closure:
  // nothing in it is anyone's to drop, and what it borrows stays borrowed.
  if (have.empty() && want == "moved" && holdsSlices(t))
    return !isLinear(t) && !hasDrop(t) &&
           !writingClosures_.contains(t.getAsOpaquePointer());
  bool movedOrCopied =
      (have.empty() && want == "moved") || (have == "moved" && want.empty());
  if (movedOrCopied)
    return !isLinear(t) && !hasDrop(t) && !holdsSlices(t);
  // A requirement that only borrows, as Pia.Range's Walk borrows its
  // container, is met by a function that takes a plain copy of a value
  // that owns nothing: the copy changes nothing the caller holds.
  if (have.empty() && want == "borrowed")
    return !isLinear(t) && !hasDrop(t);
  return false;
}

bool Gen::dropsNothing(const Node &req, llvm::ArrayRef<Type> ptypes,
                       llvm::ArrayRef<std::string> mods, Type result) {
  return req.text == "drop" && ptypes.size() == 1 && mods[0] == "moved" &&
         isUnit(result) && dropsNothing(ptypes[0]);
}

// Whether a `t` may go out of scope and nothing in it has a drop, a
// variant's payloads included.
bool Gen::dropsNothing(Type t) {
  if (isLinear(t) || hasDrop(t))
    return false;
  if (auto rt = mlir::dyn_cast<RecordType>(t))
    for (auto [j, ft] : llvm::enumerate(rt.getFieldTypes()))
      if (!rt.isSpecField(j) && !rt.isLentField(j) && !dropsNothing(ft))
        return false;
  return true;
}

// Why no function meets the requirement `r`, a `let name : type`
// contracts item of a concept or an interface, or nothing when one does:
// a function with that name, exactly that type and modifiers, and a
// contract at least as strong, which is queued as a lemma. `matched`, if
// given, gets the function's symbol.
std::optional<std::string>
Gen::sigValUnmet(const Node &req, const std::string &key,
                 const std::map<std::string, Type> &scope,
                 const AdapterInfo *via, std::string *matched, bool strict) {
  const Node *r = &req;
  std::vector<std::string> names, mods;
  std::vector<bool> unlent;
  std::vector<Type> ptypes;
  // `(r : range) -> (xs : [t; r])`, as a definition's parameters
  // (ADR 0086).
  std::set<std::string> ranges;
  for (const Node *a = r->kids[0]->kids[1].get();
       a->kind == NodeKind::ArrowType; a = a->kids[1].get()) {
    const Node &d = *a->kids[0];
    if (d.kids[1]->kind == NodeKind::TypeName && d.kids[1]->text == "range")
      ranges.insert(d.text);
  }
  types_.setRangeParams(ranges);
  struct ClearRanges {
    sema::TypeResolver &types;
    ~ClearRanges() { types.setRangeParams({}); }
  } clearRanges{types_};
  const Node *cur = r->kids[0]->kids[1].get();
  for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get()) {
    const Node &d = *cur->kids[0];
    if (names.empty() && takesNothing(*cur))
      continue;
    names.push_back(d.text);
    mods.push_back(d.kids[0]->text);
    unlent.push_back(d.flags == "unlent");
    Type t = types_.resolve(*d.kids[1]);
    if (!t)
      return cat("the type of '", r->text, "' cannot be formed");
    // `(f : borrowed (u8 -> u8))` may hold a closure, as a definition's
    // parameter may (ADR 0071, section 4).
    if (sema::hasModifier(d.kids[0]->text, "borrowed"))
      if (Type b = types_.borrowedReference(t, d.kids[1].get()))
        t = b;
    ptypes.push_back(t);
  }
  Type result = types_.resolve(*cur);
  if (!result)
    return cat("the type of '", r->text, "' cannot be formed");
  std::string spelled = cat(r->text, " : ");
  for (Type t : ptypes)
    spelled += cat(typeName(t), " -> ");
  spelled += typeName(result);
  const sema::FuncSig *found = nullptr;
  const bool states = sema::speaksOfStates(*r);
  const sema::FuncSig *stateful = nullptr; // one that it does not allow for
  // An adapter's own functions come first.
  std::vector<sema::FuncSig *> cands;
  if (via)
    if (auto f = via->fns.find(r->text); f != via->fns.end())
      for (const std::string &sym : f->second)
        cands.push_back(&sigs_.at(sym));
  if (!strict)
    for (sema::FuncSig *cand : meetingSet(r->text))
      cands.push_back(cand);
  // The entry wrapper of an exported function binds the states itself, so it
  // meets a requirement that says nothing of states. An instance that calls it
  // takes them from its caller, and is proved on its own (Generics.cpp).
  for (sema::FuncSig *cand : overloadSet(r->text))
    if ((strict || !states) && !llvm::is_contained(cands, cand))
      cands.push_back(cand);
  for (sema::FuncSig *cand : cands) {
    if (found)
      break;
    if (cand->isGeneric() || writtenParams(*cand) != ptypes.size() ||
        cand->result != result)
      continue;
    bool same = true;
    for (size_t i = 0; i < ptypes.size(); ++i)
      same = same && cand->params[i].type == ptypes[i] &&
             modesMeet(cand->params[i].modifiers, mods[i], ptypes[i]);
    // Generic code and a box's table call a requirement with its own
    // arguments, so a function that takes module state meets one only where
    // the requirement says that a call may change states.
    if (same && !states && !sema::statesTaken(*cand->item).empty())
      stateful = cand;
    else if (same)
      found = cand;
  }
  // A generic function meets it at the type arguments its parameters
  // deduce, as a generic `alloc` over `bump t` meets `Allocator (bump
  // u16) u16` at t = u16.
  for (sema::FuncSig *cand : cands) {
    if (found)
      break;
    if (!cand->isGeneric())
      continue;
    found = genericMeeting(*cand, ptypes, mods, result);
  }
  // Dropping a value of a type with no drop does nothing, so such a type
  // meets a concept's `drop` (genApply makes the call nothing).
  if (!found && !strict && dropsNothing(*r, ptypes, mods, result))
    return std::nullopt;
  if (!found && stateful)
    return cat("'", sema::behindWrapper(stateful->name), "' uses the state '",
               sema::statesTaken(*stateful->item).front(),
               "', and the requirement '", r->text,
               "' does not say that a call may: add '@changes(...)' after its "
               "result type, with the states that one may change");
  if (!found)
    return cat("no function '", spelled, "'");
  // What an interface's entry promises, checkChanges in piac holds it to.
  if (states && !strict)
    if (std::string s = changesBeyond(*found, *r); !s.empty())
      return cat("'", sema::behindWrapper(found->name), "' may change '", s,
                 "', which an interface lists, and the requirement '", r->text,
                 "' does not name it in a '@changes'");
  // A parameter the concept's requirements only read lends nothing to
  // its regions, so generic code lets its argument outlive what the
  // concept's values hold (Regions.cpp, conceptShapeOf). A function
  // that may keep a loan from it in a region does not meet it (#1454).
  for (size_t i = 0; i < unlent.size() && i < found->params.size(); ++i)
    if (unlent[i] && !found->params[i].regions.empty())
      return cat("'", found->params[i].name, "' of '", found->name,
                 "' is in the region '", found->params[i].regions[0],
                 "', where '", r->text, "' only reads it");
  if (matched)
    *matched = found->name;
  matchedLog_.push_back(found->name);
  // An interface is all its importers will see (ADR 0039), so a
  // function's own `requires` must follow from the interface's even when
  // the interface states none.
  bool ownRequires = false;
  for (const syntax::NodePtr &c : found->item->kids[2]->kids)
    ownRequires = ownRequires || c->kind == NodeKind::Requires;
  // A function that took the interface's contract meets it as stated:
  // every interface of its file that lists it gives the same one (ADR
  // 0077), so the lemma would prove each clause from itself, and a
  // quantified one can time out doing it (#1293). For a collective the
  // lemma, a call outside a spread, could not be formed at all (ADR 0086).
  if (found->item->kids[2]->flags == "inherited")
    return std::nullopt;
  if (!r->kids[2]->kids.empty() || (strict && ownRequires) ||
      shownByCall(*found->item))
    queueContractLemma(*r, key, names, *found, scope, via);
  return std::nullopt;
}

// Binds the type parameters of `generic` that its value parameters
// leave out from its constraints: a requirement of a concept whose
// parameter types are known says what its result is, so `View v e` with
// `v` bound binds `e` to the result of v's `item`, and `Function g a r`
// with `g` bound binds `a` and `r` from g's `apply`. So an adaptor over
// a view, `more (x : filter_view v f)`, needs no `e` written: the entry
// type is a function of the view's (ADR 0105, section 5). Only a
// function that meets the requirement alone binds anything.
void Gen::deduceFromConstraints(const sema::FuncSig &generic,
                                std::map<std::string, Type> &bound, int depth) {
  if (depth > 8 || !generic.item)
    return;
  auto unbound = [&] {
    return llvm::any_of(generic.typeParams,
                        [&](const std::string &t) { return !bound.count(t); });
  };
  for (bool progress = true; progress && unbound();) {
    progress = false;
    for (const syntax::NodePtr &p : generic.item->kids[0]->kids) {
      const Node *pred = wherePredicate(*p);
      if (!pred)
        continue;
      std::vector<const Node *> cs;
      constraintsOf(*pred, cs);
      for (const Node *c : cs)
        progress |= deduceFromConstraint(generic, *c, bound, depth);
    }
  }
}

// One constraint `C a1 .. an` of `generic` for deduceFromConstraints:
// true when it bound a type parameter.
bool Gen::deduceFromConstraint(const sema::FuncSig &generic, const Node &c,
                               std::map<std::string, Type> &bound, int depth) {
  auto found = concepts_.find(c.kids[0]->text);
  if (found == concepts_.end())
    return false;
  const Node &item = *found->second;
  std::vector<std::string> cparams;
  for (const syntax::NodePtr &k : item.kids[0]->kids)
    if (sema::isTypeParam(*k))
      cparams.push_back(k->text);
  if (cparams.size() + 1 != c.kids.size())
    return false;
  // The concept's parameters: known types, or the generic's unbound
  // parameters they stand for.
  std::map<std::string, Type> known;
  std::map<std::string, std::string> wanted;
  for (size_t i = 0; i < cparams.size(); ++i) {
    const Node &a = *c.kids[i + 1];
    if (llvm::is_contained(generic.typeParams, a.text)) {
      if (auto b = bound.find(a.text); b != bound.end())
        known[cparams[i]] = b->second;
      else
        wanted[cparams[i]] = a.text;
    }
  }
  if (wanted.empty() || known.empty())
    return false;
  bool progress = false;
  for (const syntax::NodePtr &r : item.kids[3]->kids) {
    if (r->kind != NodeKind::SigVal)
      continue;
    // The requirement's parameter types, which must all be known.
    const Node *cur = r->kids[0]->kids[1].get();
    std::vector<Type> ptypes;
    bool open = false;
    {
      std::vector<std::map<std::string, Type>> saved =
          types_.replaceTypeScopes({known});
      for (; cur->kind == NodeKind::ArrowType && !open;
           cur = cur->kids[1].get()) {
        const Node &d = *cur->kids[0];
        if (mentionsUnbound(*d.kids[1], cparams, known)) {
          open = true;
          break;
        }
        Type t = types_.resolve(*d.kids[1]);
        open = !t;
        ptypes.push_back(t);
      }
      types_.replaceTypeScopes(std::move(saved));
    }
    // `Function g a r`: a's type is apply's parameter, from g alone, and
    // so are those of an `apply` that takes more, as a coroutine's body.
    if (open && r->text == "apply" && !ptypes.empty() &&
        cur->kind == NodeKind::ArrowType) {
      const size_t first = ptypes.size();
      size_t arity = first;
      for (const Node *t = cur; t->kind == NodeKind::ArrowType;
           t = t->kids[1].get())
        ++arity;
      const sema::FuncSig *ap = applyFor(ptypes[0], arity - 1);
      if (!ap || ap->params.size() != arity)
        continue;
      std::map<std::string, Type> more = known;
      bool fits = true;
      for (size_t i = first; fits && i < arity; ++i, cur = cur->kids[1].get())
        fits = types_.unify(*cur->kids[0]->kids[1], ap->params[i].type, cparams,
                            more);
      if (!fits || !types_.unify(*cur, ap->result, cparams, more))
        continue;
      progress |= bindWanted(more, wanted, bound);
      continue;
    }
    if (open || ptypes.empty() || !mentionsUnbound(*cur, cparams, known))
      continue;
    Type result = requirementResult(r->text, ptypes, depth);
    if (!result)
      continue;
    std::map<std::string, Type> more = known;
    if (types_.unify(*cur, result, cparams, more))
      progress |= bindWanted(more, wanted, bound);
  }
  return progress;
}

// Copies to `bound` what `found` says of the concept parameters in
// `wanted`; true when it bound something.
bool Gen::bindWanted(const std::map<std::string, Type> &found,
                     const std::map<std::string, std::string> &wanted,
                     std::map<std::string, Type> &bound) {
  bool progress = false;
  for (auto &[cparam, mine] : wanted)
    if (auto f = found.find(cparam); f != found.end() && f->second)
      progress |= bound.emplace(mine, f->second).second;
  return progress;
}

// The result type of the one function `name` that takes exactly
// `ptypes`, a generic one at the type arguments they and its
// constraints deduce, or null when there is none or more than one.
Type Gen::requirementResult(const std::string &name,
                            const std::vector<Type> &ptypes, int depth) {
  std::vector<std::string> outerModules =
      std::exchange(argModules_, recordModules(ptypes));
  Type found;
  int count = 0;
  for (sema::FuncSig *cand : meetingSet(name)) {
    if (!cand->isGeneric()) {
      if (writtenParams(*cand) != ptypes.size() || !cand->result)
        continue;
      bool same = true;
      for (size_t i = 0; same && i < ptypes.size(); ++i)
        same = cand->params[i].type == ptypes[i];
      if (same && found != cand->result) {
        found = cand->result;
        ++count;
      }
      continue;
    }
    std::vector<const Node *> written = valueParamsOf(*cand);
    if (written.size() != ptypes.size())
      continue;
    std::map<std::string, Type> b;
    bool ok = true;
    for (size_t i = 0; ok && i < written.size(); ++i)
      ok = !written[i]->kids.empty() &&
           written[i]->kids[0]->kind == NodeKind::Annot &&
           types_.unify(*written[i]->kids[0], ptypes[i], cand->typeParams, b);
    if (!ok)
      continue;
    deduceFromConstraints(*cand, b, depth + 1);
    if (llvm::any_of(cand->typeParams,
                     [&](const std::string &t) { return !b.count(t); }))
      continue;
    sema::FuncSig trial = *cand;
    trial.typeArgs = b;
    trial.result = Type();
    std::optional<std::string> soft;
    if (!substitute(trial, soft) || !trial.result)
      continue;
    bool same = writtenParams(trial) == ptypes.size();
    for (size_t i = 0; same && i < ptypes.size(); ++i)
      same = trial.params[i].type == ptypes[i];
    if (same && found != trial.result) {
      found = trial.result;
      ++count;
    }
  }
  argModules_ = std::move(outerModules);
  return count == 1 ? found : Type();
}

// The instance of `generic` with exactly the parameter types `ptypes`,
// modifiers `mods` and result `result`, deduced from them, or null.
sema::FuncSig *Gen::genericMeeting(const sema::FuncSig &generic,
                                   const std::vector<Type> &ptypes,
                                   const std::vector<std::string> &mods,
                                   Type result) {
  std::vector<const Node *> written = valueParamsOf(generic);
  if (written.size() != ptypes.size())
    return nullptr;
  std::map<std::string, Type> bound;
  for (size_t i = 0; i < written.size(); ++i) {
    const Node &p = *written[i];
    if (p.kids.empty() || p.kids[0]->kind != NodeKind::Annot ||
        !types_.unify(*p.kids[0], ptypes[i], generic.typeParams, bound))
      return nullptr;
  }
  if (const Node *ret = retAnnotOf(generic))
    if (!types_.unify(*ret, result, generic.typeParams, bound))
      return nullptr;
  deduceFromConstraints(generic, bound);
  for (const std::string &t : generic.typeParams)
    if (!bound.count(t))
      return nullptr;
  bool outer = std::exchange(meetingGeneric_, true);
  bool unmetHere = constraintsUnmet(generic, bound).has_value();
  meetingGeneric_ = outer;
  if (unmetHere)
    return nullptr;
  sema::FuncSig *inst = genericInstance(generic, bound);
  if (!inst || inst->result != result)
    return nullptr;
  for (size_t i = 0; i < ptypes.size(); ++i)
    if (inst->params[i].type != ptypes[i] ||
        !modesMeet(inst->params[i].modifiers, mods[i], ptypes[i]))
      return nullptr;
  return inst;
}

// The first state that an interface lists and `fn` may change, itself or
// through a call, and that the `@changes` of the requirement it meets leaves
// out (ADR 0144, section 2). Empty for none, and in the first run, which
// is the one that finds what each function changes.
std::string Gen::changesBeyond(const sema::FuncSig &fn, const Node &req) {
  const Node *mark = sema::changesMark(req);
  const Options::StaticFootprints *fp = options_.footprints;
  if (!fp || !options_.moduleState)
    return "";
  auto changed = fp->assigned.find(fn.name);
  if (changed == fp->assigned.end())
    return "";
  for (const std::string &key : changed->second) {
    auto d = options_.moduleState->states.find(key);
    if (d != options_.moduleState->states.end() &&
        (d->second->listed || d->second->foreign) &&
        !(mark && llvm::any_of(mark->kids, [&](const syntax::NodePtr &a) {
            return llvm::StringRef(a->text).trim('"') == key;
          })))
      return key;
  }
  return "";
}

// A requirement's contract is honoured by the function that meets it
// when the requirement's precondition implies the function's, and the
// function's postcondition implies the requirement's. Both are proved by
// a lemma over the function's parameters: it asserts the function's
// preconditions under the requirement's, and ensures the requirement's
// postcondition of a call.
void Gen::queueContractLemma(const Node &req, const std::string &key,
                             const std::vector<std::string> &names,
                             const sema::FuncSig &found,
                             const std::map<std::string, Type> &scope,
                             const AdapterInfo *via) {
  // A cost bound is honoured when a call of the function, under the
  // requirement's precondition, spends within it: the call adds the
  // function's own bound, so this is ADR 0062's refinement goal. Only
  // code has a cost, so the proof is a function, not a lemma.
  // What the function tells of a secret is shown by a call too (ADR 0104).
  bool costs = llvm::any_of(req.kids[2]->kids,
                            [](const NodePtr &c) {
                              return c->kind == NodeKind::Costs ||
                                     c->kind == NodeKind::Tells;
                            }) ||
               !lentClauses(&req).empty() || shownByCall(*found.item);
  // A postcondition that names `result` more than once, as a `forall`
  // over it does, must mean one call: the lemma's copies of the call
  // would each be a fresh value when the function is not pure (#1394).
  // As a function, the call is made once and `result` is its value.
  unsigned results = 0;
  if (!hasFlag(*found.item, "lemma") && !hasFlag(*found.item, "spec"))
    for (const syntax::NodePtr &c : req.kids[2]->kids)
      if (c->kind == NodeKind::Ensures)
        syntax::preorder(*c, [&](const Node &n) {
          if (n.kind == NodeKind::Name && n.text == "result")
            ++results;
          return true;
        });
  // An exported function that waits has no wrapper to bind the statics it
  // reaches, so its proof is a call that takes them. The run that finds who
  // reaches what must see that call too (#1969).
  const bool finds = options_.collect && hasFlag(*found.item, kSuspends);
  if (writesParam(*req.kids[0]->kids[1]) || costs ||
      sema::speaksOfStates(req) || results > 1 || finds ||
      reachesStatics(found)) {
    queueContractCall(req, key, names, found, scope, via);
    return;
  }
  syntax::SourceLoc at = req.loc;
  std::map<std::string, std::string> rename;
  auto params = syntax::makeNode(NodeKind::Params, at);
  auto call = syntax::makeNode(NodeKind::Apply, at);
  call->flags = kAppliesObject;
  call->add(syntax::makeNode(
      NodeKind::Name, at,
      llvm::StringRef(found.name).starts_with(sema::kStatefulPrefix)
          ? sema::kStatefulPrefix + req.text
          : req.text));
  const Node *cur = req.kids[0]->kids[1].get();
  for (size_t i = 0; i < names.size(); ++i, cur = cur->kids[1].get()) {
    const std::string &mine = found.params[i].name;
    rename[names[i]] = mine;
    Node *p = params->add(syntax::makeNode(NodeKind::Param, at, mine));
    p->flags = cur->kids[0]->flags; // its regions (ADR 0042)
    Node *annot = p->add(syntax::makeNode(NodeKind::Annot, at));
    annot->add(syntax::makeNode(NodeKind::Modifiers, at));
    annot->add(syntax::clone(*cur->kids[0]->kids[1]));
    annot->add(syntax::makeNode(NodeKind::None, at));
    call->add(syntax::makeNode(NodeKind::Name, at, mine));
  }
  auto contracts = syntax::makeNode(NodeKind::Contracts, at);
  for (const syntax::NodePtr &c : req.kids[2]->kids) {
    NodePtr copy = syntax::clone(*c);
    renameNames(*copy, rename,
                c->kind == NodeKind::Ensures ? call.get() : nullptr);
    contracts->add(std::move(copy));
  }
  // A box over a concept meets it when full: a call of generic code
  // passes only full boxes (fullForGeneric).
  for (size_t i = 0; i < names.size(); ++i)
    if (auto rt = mlir::dyn_cast<RecordType>(found.params[i].type);
        rt && isConceptBox(rt.getName().str())) {
      Node *r = contracts->add(syntax::makeNode(NodeKind::Requires, at));
      Node *full = r->add(syntax::makeNode(NodeKind::Apply, at));
      full->add(syntax::makeNode(NodeKind::Name, at, "full"));
      full->add(syntax::makeNode(NodeKind::Name, at, found.params[i].name));
    }
  // The body asserts the function's own preconditions, in its own names.
  // A lemma's postcondition names no `result`, so the body ends with a
  // call of it, which assumes what the lemma proved (#305).
  NodePtr body = hasFlag(*found.item, "lemma")
                     ? syntax::clone(*call)
                     : syntax::makeNode(NodeKind::Unit, at);
  const Node &own = *found.item->kids[2];
  for (size_t i = own.kids.size(); i-- > 0;) {
    if (own.kids[i]->kind != NodeKind::Requires)
      continue;
    auto seq = syntax::makeNode(NodeKind::Sequence, at);
    Node *a = seq->add(syntax::makeNode(NodeKind::Assert, own.kids[i]->loc));
    a->add(syntax::clone(*own.kids[i]->kids[0]));
    seq->add(std::move(body));
    body = std::move(seq);
  }
  // Each overload of a name meets its own requirement, so its lemma is
  // named after the overload's symbol, as `eq(u8, u8)`: a lemma whose
  // symbol is already queued is not queued again.
  std::string what = overloadSet(req.text).size() > 1 ? found.name : req.text;
  std::string symbol = cat(key, ".", what, ".contract");
  // Its assertions say whose precondition they check, and what gives it.
  if (!requirer_.empty())
    assertClaims_.emplace(
        symbol, cat(requirer_, " gives the precondition of '", req.text, "'"));
  queueLemma(symbol, std::move(params), std::move(contracts), std::move(body),
             scope, at, via);
}

// A function that writes its parameters honours a requirement's contract
// when a call of it, under the requirement's precondition, meets the
// requirement's postcondition, which may name the parameters after the
// call and, with `old`, before it. A lemma cannot say that, so the proof
// is a function with the requirement's contract and the parameters'
// modifiers, whose body is the call. Nothing calls it.
void Gen::queueContractCall(const Node &req, const std::string &key,
                            const std::vector<std::string> &names,
                            const sema::FuncSig &found,
                            const std::map<std::string, Type> &scope,
                            const AdapterInfo *via) {
  syntax::SourceLoc at = req.loc;
  std::string what = overloadSet(req.text).size() > 1 ? found.name : req.text;
  std::string symbol = cat(key, ".", what, ".contract");
  if (sigs_.count(symbol))
    return;
  std::map<std::string, std::string> rename;
  auto params = syntax::makeNode(NodeKind::Params, at);
  params->flags = req.kids[0]->flags; // the states its contract speaks of
  auto call = syntax::makeNode(NodeKind::Apply, at);
  call->flags = kAppliesObject;
  call->add(syntax::makeNode(
      NodeKind::Name, at,
      llvm::StringRef(found.name).starts_with(sema::kStatefulPrefix)
          ? sema::kStatefulPrefix + req.text
          : req.text));
  const Node *cur = req.kids[0]->kids[1].get();
  for (size_t i = 0; i < names.size(); ++i, cur = cur->kids[1].get()) {
    const std::string &mine = found.params[i].name;
    rename[names[i]] = mine;
    Node *p = params->add(syntax::makeNode(NodeKind::Param, at, mine));
    p->flags = cur->kids[0]->flags; // its regions (ADR 0042)
    // A requirement's parameter whose type names a concept's region,
    // as `(l : moved option (lease u8 r))`, has no region flag of its
    // own, so it would get a region of its own; it has the function's,
    // which the result may hold, as the function's own result does.
    if (regionsOfFlags(p->flags).empty() && !found.params[i].regions.empty())
      p->flags =
          (llvm::StringRef(p->flags).starts_with("keeps") ? "keeps;" : "") +
          (cat("regions:", llvm::join(found.params[i].regions, ",")));
    Node *annot = p->add(syntax::makeNode(NodeKind::Annot, at));
    annot->add(syntax::clone(*cur->kids[0]->kids[0]));
    annot->add(syntax::clone(*cur->kids[0]->kids[1]));
    annot->add(syntax::makeNode(NodeKind::None, at));
    call->add(syntax::makeNode(NodeKind::Name, at, mine));
  }
  auto contracts = syntax::makeNode(NodeKind::Contracts, at);
  for (const syntax::NodePtr &c : req.kids[2]->kids) {
    NodePtr copy = syntax::clone(*c);
    renameNames(*copy, rename, nullptr);
    contracts->add(std::move(copy));
  }
  auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
  if (!adlModule_.empty())
    item->flags = cat("from:", adlModule_);
  // It goes with what it calls once the proof is done: a function that waits
  // has no code but in those that wait on it.
  if (hasFlag(*found.item, kSuspends))
    item->flags += item->flags.empty() ? kSuspends : cat(" ", kSuspends);
  item->add(std::move(params));
  Node *ret = item->add(syntax::makeNode(NodeKind::RetAnnot, at));
  if (const Node *l = sema::findLender(*cur); l && l->flags == "region")
    ret->flags = cat("regions:", l->text);
  // A result whose type mentions a region, as `result (lease u8 r) oom`
  // does, borrows from it as the function's own result does.
  else if (found.item && found.item->kids.size() > 1 &&
           found.item->kids[1]->kind == NodeKind::RetAnnot)
    ret->flags = found.item->kids[1]->flags;
  Node *annot = ret->add(syntax::makeNode(NodeKind::Annot, at));
  annot->add(syntax::makeNode(NodeKind::Modifiers, at));
  annot->add(syntax::clone(*cur));
  annot->add(syntax::makeNode(NodeKind::None, at));
  ret->add(syntax::makeNode(NodeKind::Attrs, at));
  item->add(std::move(contracts));
  item->add(std::move(call));
  sema::FuncSig sig;
  sig.name = symbol;
  sig.item = item.get();
  sig.typeArgs = scope;
  for (auto &[name, type] : scope)
    sig.typeParams.push_back(name);
  if (via)
    sig.adapted = via->fns;
  synthesized_.push_back(std::move(item));
  if (!sema::resolveSignature(sig, types_, diags_))
    return;
  sigs_.emplace(symbol, std::move(sig));
  pendingInstances_.push_back(symbol);
  queuedLog_.push_back(symbol);
}

// Renames free names in a contract; `result` becomes `call` when given.
void Gen::renameNames(Node &root, const std::map<std::string, std::string> &to,
                      const Node *call) {
  // The copies of `call`, which the walk leaves as they are.
  std::set<const Node *> copies;
  syntax::preorder(root, [&](Node &n) {
    if (copies.count(&n))
      return false;
    for (syntax::NodePtr &k : n.kids) {
      if (k->kind == NodeKind::Name && call && k->text == "result") {
        k = syntax::clone(*call);
        copies.insert(k.get());
        continue;
      }
      // A capture list names locals too, `[f, g]` (ADR 0044).
      if (k->kind == NodeKind::Name || k->kind == NodeKind::Capture)
        if (auto it = to.find(k->text); it != to.end())
          k->text = it->second;
    }
    return true;
  });
}

// Makes a lemma for a concept's arguments and queues it to be generated
// and proved like any other function.
void Gen::queueLemma(const std::string &symbol, NodePtr params,
                     NodePtr contracts, NodePtr body,
                     const std::map<std::string, Type> &scope,
                     syntax::SourceLoc at, const AdapterInfo *via) {
  if (sigs_.count(symbol))
    return;
  auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
  item->flags = "lemma";
  if (!adlModule_.empty())
    item->flags += cat(" from:", adlModule_);
  item->add(std::move(params));
  Node *ret = item->add(syntax::makeNode(NodeKind::RetAnnot, at));
  Node *annot = ret->add(syntax::makeNode(NodeKind::Annot, at));
  annot->add(syntax::makeNode(NodeKind::Modifiers, at));
  annot->add(syntax::makeNode(NodeKind::TypeName, at, "unit"));
  annot->add(syntax::makeNode(NodeKind::None, at));
  ret->add(syntax::makeNode(NodeKind::Attrs, at));
  item->add(std::move(contracts));
  item->add(std::move(body));
  sema::FuncSig sig;
  sig.name = symbol;
  sig.item = item.get();
  sig.typeArgs = scope;
  for (auto &[name, type] : scope)
    sig.typeParams.push_back(name);
  // A law of a concept met through an adapter is about its functions.
  if (via)
    sig.adapted = via->fns;
  synthesized_.push_back(std::move(item));
  if (!sema::resolveSignature(sig, types_, diags_))
    return;
  sigs_.emplace(symbol, std::move(sig));
  pendingInstances_.push_back(symbol);
  queuedLog_.push_back(symbol);
}

} // namespace pia::irgen
