// Gen's methods for overloaded calls and type functions.
#include "irgen/Gen.h"

namespace pia::irgen {

// The functions a written name may call: one, or an overload set.
// The higher-order functions named `name`: in code from another module,
// that module's by their own names too.
std::map<std::string, std::vector<sema::FuncSig>>::iterator
Gen::findHof(const std::string &name) {
  // A name that module defines is its own, never the importer's (#870).
  if (!adlModule_.empty() && name.find('.') == std::string::npos)
    if (auto own = hofs_.find(cat(adlModule_, ".", name)); own != hofs_.end())
      return own;
  auto h = hofs_.find(name);
  if (h == hofs_.end() && !adlModule_.empty() &&
      name.find('.') == std::string::npos)
    h = hofs_.find(cat(adlModule_, ".", name));
  return h;
}

// The values a name may be when it names more than one, as each
// monoid's `empty` (ADR 0106): an argument of an overloaded call is
// then made at its parameter's type, which picks one. Empty otherwise.
std::vector<sema::FuncSig *> Gen::valuesOf(const Node &a) {
  if (a.kind != NodeKind::Name || !a.flags.empty() || lookup(a.text))
    return {};
  std::vector<sema::FuncSig *> set = overloadSet(a.text);
  if (set.size() < 2 || !llvm::all_of(set, [](const sema::FuncSig *s) {
        return !s->isGeneric() && s->params.empty() && s->item &&
               s->item->kids[0]->kids.empty();
      }))
    return {};
  return set;
}

std::vector<sema::FuncSig *> Gen::overloadSet(const std::string &name) {
  std::vector<sema::FuncSig *> out;
  // A function entered from outside is renamed behind its wrapper, with
  // the calls of its name. A call of the name may still mean another
  // function: a requirement that a generic's constraints promise, or
  // another module's. The wrapper is for callers with no state (#2423).
  if (llvm::StringRef written = name;
      written.consume_front(sema::kStatefulPrefix)) {
    if (auto it = overloads_.find(name); it != overloads_.end())
      for (const std::string &symbol : it->second)
        if (auto s = sigs_.find(symbol); s != sigs_.end())
          out.push_back(&s->second);
    for (sema::FuncSig *sig : overloadSet(written.str()))
      if (!(sig->item && isStateEntry(*sig->item)) &&
          !llvm::is_contained(out, sig))
        out.push_back(sig);
    return out;
  }
  // An instance made through an adapter calls the adapter's functions,
  // in place of any with the same parameter types.
  if (auto a = adapted_.find(name); a != adapted_.end())
    for (const std::string &symbol : a->second)
      if (auto s = sigs_.find(symbol); s != sigs_.end())
        out.push_back(&s->second);
  auto replaced = [&](const sema::FuncSig &f) {
    for (const sema::FuncSig *o : out) {
      if (o->params.size() != f.params.size() || f.isGeneric())
        continue;
      bool same = true;
      for (size_t i = 0; same && i < f.params.size(); ++i)
        same = o->params[i].type == f.params[i].type;
      if (same)
        return true;
    }
    return false;
  };
  size_t adapters = out.size();
  // In code from another module, a name that module defines means its
  // own functions, as it did where it was written and proved: a
  // function of the importer's with the same name is no candidate
  // (#870), or it could capture the call. A name some concept requires
  // is the exception, since a type meets the concept through a function
  // of the importer's, such as `before` at u16 (tests/modules/generics).
  const std::vector<std::string> *own = nullptr;
  if (!adlModule_.empty() && name.find('.') == std::string::npos &&
      !isRequirementName(name))
    if (auto m = overloads_.find(cat(adlModule_, ".", name));
        m != overloads_.end())
      own = &m->second;
  auto it = overloads_.find(name);
  if (it != overloads_.end())
    for (const std::string &symbol : it->second)
      if (!own || llvm::is_contained(*own, symbol))
        if (auto s = sigs_.find(symbol); s != sigs_.end())
          if (!adapters || !replaced(s->second))
            out.push_back(&s->second);
  // In a generic body, the requirements its constraints promise.
  if (auto r = promisedFns_.find(name); r != promisedFns_.end())
    for (sema::FuncSig *sig : r->second)
      out.push_back(sig);
  // An imported generic's call of a name its module also defines reads
  // `M.name`, and still means the requirement its constraints promise:
  // Pia.Range's `rest_len x.inner` over a View v.
  if (llvm::StringRef(name).starts_with(cat(adlModule_, ".")) &&
      !adlModule_.empty())
    if (auto r = promisedFns_.find(name.substr(adlModule_.size() + 1));
        r != promisedFns_.end())
      for (sema::FuncSig *sig : r->second)
        if (!llvm::is_contained(out, sig))
          out.push_back(sig);
  // In code from another module, that module's functions by their own
  // names (ADR 0039, section 6).
  if (!adlModule_.empty() && name.find('.') == std::string::npos)
    if (auto m = overloads_.find(cat(adlModule_, ".", name));
        m != overloads_.end())
      for (const std::string &symbol : m->second)
        if (auto s = sigs_.find(symbol); s != sigs_.end())
          if (!llvm::is_contained(out, &s->second))
            out.push_back(&s->second);
  // While a concept is checked at a record of another module, that
  // module's functions by their own names too: Pia.Mem.HashMap's
  // flat_hash_map meets Pia.Mem.Map's Map in an importer with
  // Pia.Mem.HashMap.valid, as argument-dependent lookup finds them in C++.
  if (name.find('.') == std::string::npos)
    for (const std::string &module : argModules_)
      if (auto m = overloads_.find(cat(module, ".", name));
          m != overloads_.end())
        for (const std::string &symbol : m->second)
          if (auto s = sigs_.find(symbol); s != sigs_.end())
            if (!llvm::is_contained(out, &s->second))
              out.push_back(&s->second);
  // A concept's function, called by its own name in a generic over an
  // imported concept, is also found in the concept's module: a generic of
  // Pia.Core.Algo.Search calls `same`, which Pia.Core.Order defines for
  // u8 as Pia.Core.Order.same (ADR 0039, section 6). The arguments'
  // types choose among them and this module's own (genOverloadedCall),
  // as when Pia.Core.Option's generic `same` over options calls Eq's
  // `same` on its elements; one with the parameter types of a function
  // already found is left out, so it never makes a call ambiguous.
  auto shadowed = [&](const sema::FuncSig &f) {
    for (const sema::FuncSig *o : out) {
      if (o->isGeneric() || f.isGeneric() ||
          o->params.size() != f.params.size())
        continue;
      bool same = true;
      for (size_t i = 0; same && i < f.params.size(); ++i)
        same = o->params[i].type == f.params[i].type;
      if (same)
        return true;
    }
    return false;
  };
  if (name.find('.') == std::string::npos)
    if (auto req = requirementIndex().modules.find(name);
        req != requirementIndex().modules.end())
      for (const std::string &module : req->second) {
        if (auto m = overloads_.find(cat(module, ".", name));
            m != overloads_.end())
          for (const std::string &symbol : m->second)
            if (auto s = sigs_.find(symbol); s != sigs_.end())
              if (!llvm::is_contained(out, &s->second) && !shadowed(s->second))
                out.push_back(&s->second);
      }
  return out;
}

// The functions that may meet a requirement `name`: those behind their
// wrappers, which say what states they take, in place of the wrappers.
std::vector<sema::FuncSig *> Gen::meetingSet(const std::string &name) {
  std::string behind = sema::kStatefulPrefix + name;
  return overloadSet(overloads_.contains(behind) ? behind : name);
}

// The module an imported item came from: its `from:M` flag.
std::string Gen::fromModule(const Node &item) {
  llvm::SmallVector<llvm::StringRef> words;
  llvm::StringRef(item.flags).split(words, ' ', -1, false);
  for (llvm::StringRef w : words)
    if (w.consume_front("from:"))
      return w.str();
  return "";
}

// The module whose functions the body of `item` calls by their own names:
// the one it came from, or, for a function made from a lambda in another
// module's generic, the module of the generic, in its `in:M` flag. The
// lambda's function does not say `from:M`, because M did not prove it: it
// is made and proved here (#1772).
std::string Gen::scopeModule(const Node &item) {
  if (std::string from = fromModule(item); !from.empty())
    return from;
  llvm::SmallVector<llvm::StringRef> words;
  llvm::StringRef(item.flags).split(words, ' ', -1, false);
  for (llvm::StringRef w : words)
    if (w.consume_front("in:"))
      return w.str();
  return "";
}

// Marks `item`, made from code of the module being generated for, so its
// own body finds that module's functions too (scopeModule).
void Gen::keepScope(Node &item) const {
  if (adlModule_.empty())
    return;
  item.flags = item.flags.empty() ? cat("in:", adlModule_)
                                  : cat(item.flags, " in:", adlModule_);
}

// The modules of the records among `types`, by their qualified names:
// `Pia.Mem.HashMap` for `Pia.Mem.HashMap.flat_hash_map<u16, ...>`.
std::vector<std::string> Gen::recordModules(llvm::ArrayRef<Type> types) {
  std::vector<std::string> out;
  for (Type t : types)
    if (auto rec = mlir::dyn_cast<RecordType>(t)) {
      llvm::StringRef name = llvm::StringRef(rec.getName()).split('<').first;
      auto [module, rest] = name.rsplit('.');
      if (!rest.empty() && !llvm::is_contained(out, module.str()))
        out.push_back(module.str());
    }
  return out;
}

// A call of an overloaded name (ADR 0034). Each argument that is not an
// integer literal is generated once, at its own type. A candidate is
// viable if it takes that many arguments, its type parameters can be
// deduced, and each argument converts to its parameter. A candidate beats
// another if it is as good for every argument and better for one (an
// exact type over a conversion), or equal on all of them and not
// generic while the other is. The unique candidate that beats every
// other viable one is called.
R Gen::genOverloadedCall(const Node &n, const std::string &called,
                         const std::vector<sema::FuncSig *> &set,
                         const Node *targs,
                         const std::vector<const Node *> &args, Type expected) {
  const std::string name(sema::behindWrapper(called)); // as written
  // A lemma's arguments are spec, `spent c` included, when every
  // candidate is a lemma, as they are once one is chosen.
  bool lemmas = llvm::all_of(set, [](const sema::FuncSig *s) {
    return s->item && hasFlag(*s->item, "lemma");
  });
  struct Restore {
    bool &flag, value;
    ~Restore() { flag = value; }
  } restoreGhost{ghost_, ghost_}, restoreSpent{spentOk_, spentOk_};
  if (lemmas) {
    ghost_ = true;
    spentOk_ = true;
    if (!set.empty())
      if (std::set<std::string> counters = lemmaCounters(*set[0], args);
          !counters.empty()) {
        R last = std::nullopt;
        for (const std::string &c : counters) {
          std::string saved = std::exchange(costCounter_, c);
          last = genOverloadedCall(n, called, set, targs, args, expected);
          costCounter_ = saved;
          if (!last)
            return std::nullopt;
        }
        return last;
      }
  }
  std::vector<std::optional<TV>> early(args.size());
  Operands made(*this);
  // A function's name or a lambda where some candidate takes a borrowed
  // reference is matched by its parameter and result types, and made
  // only for the candidate that wins (ADR 0071, section 4).
  std::vector<std::optional<Callable>> callable(args.size());
  for (size_t i = 0; i < args.size(); ++i) {
    bool borrowedHere = false;
    for (const sema::FuncSig *cand : set)
      borrowedHere |= !cand->isGeneric() && i < cand->params.size() &&
                      types_.borrowedArrow(cand->params[i].type);
    if (borrowedHere)
      callable[i] = callableOf(*args[i]);
    if (callable[i])
      continue;
    if (!isLiteral(*args[i]) && !untypedRecord(*args[i]) &&
        valuesOf(*args[i]).empty()) {
      // Where every candidate takes a spec-only scalar here, such as
      // Heap.make's `id : int`, the argument is spec, as it is once a
      // candidate is chosen (ADR 0041).
      Type spec;
      bool allSpec = !set.empty();
      for (const sema::FuncSig *cand : set) {
        Type t = !cand->isGeneric() && i < cand->params.size()
                     ? cand->params[i].type
                     : Type();
        allSpec &= t && isSpecScalar(t) && (!spec || spec == t);
        spec = t;
      }
      // Where every candidate takes a spec parameter here, the argument
      // is specification (ADR 0058), as it is once one is chosen: a spec
      // local passed to it reads no spec state in code (#1297, as #1215
      // for a deduced argument). A generic candidate's parameter is read
      // from its node.
      bool specParam = llvm::all_of(set, [&](const sema::FuncSig *cand) {
        if (!cand->isGeneric())
          return i < cand->params.size() && cand->params[i].spec;
        std::vector<const Node *> vps = valueParamsOf(*cand);
        return i < vps.size() && vps[i]->flags == "spec";
      });
      bool savedContract = contract_;
      if (specParam && !set.empty())
        contract_ = true;
      early[i] = genExpr(*args[i], allSpec ? spec : Type());
      contract_ = savedContract;
      if (!early[i])
        return std::nullopt;
      if (!specParam || set.empty())
        made.add(*args[i], *early[i]);
      notePlaceRead(*args[i]);
      // Made before a candidate is chosen, a linear name reads as
      // consumed, so a later argument could not borrow it (`has c c.n`,
      // #951). Where no candidate moves it, it is only borrowed; where
      // one does, the winner's call moves it again (moveArgument). A
      // generic candidate has no parameters of its own until an instance
      // is made, so its modifiers are read from its parameter nodes
      // (`begin a a 0` over an imported set, #1063). A candidate that
      // takes another number of arguments cannot be chosen.
      bool movedHere = llvm::any_of(set, [&](const sema::FuncSig *cand) {
        if (!cand->isGeneric())
          return writtenParams(*cand) == args.size() &&
                 sema::hasModifier(cand->params[i].modifiers, "moved");
        std::vector<const Node *> vps = valueParamsOf(*cand);
        if (vps.size() != args.size())
          return false;
        const Node &p = *vps[i];
        if (p.kids.empty() || p.kids[0]->kind != NodeKind::Annot ||
            p.kids[0]->kids.empty())
          return true;
        return sema::hasModifier(p.kids[0]->kids[0]->text, "moved");
      });
      if (!movedHere)
        unconsume(*args[i]);
    }
  }
  if (lemmas) {
    ghost_ = restoreGhost.value;
    spentOk_ = restoreSpent.value;
  }
  // A borrowed parameter's argument is made by genBorrowedArgument.
  auto unmade = [&](const sema::FuncSig &callee) {
    for (size_t i = 0; i < args.size() && i < callee.params.size(); ++i)
      if (types_.borrowedArrow(callee.params[i].type))
        early[i].reset();
  };
  struct Candidate {
    sema::FuncSig *sig; // the candidate, or a generic's instance
    bool generic = false;
    std::map<std::string, Type> bound;
    std::vector<int> score; // per argument: 2 exact, 1 conversion
    const sema::FuncSig *origin = nullptr; // the overload itself
    Choice choice;                         // its adapters
    std::string label;
    // Whether a type argument came from a constraint rather than the
    // arguments (deduceFromConstraints).
    bool constrained = false;
  };
  // The signatures of generic instances that are only being considered:
  // an instance is made, and so generated and proved, only if it wins.
  std::deque<sema::FuncSig> trial;
  size_t generics = 0;
  for (sema::FuncSig *cand : set)
    generics += cand->isGeneric();
  std::vector<Candidate> viable;
  std::vector<std::string> rejected;
  auto argTypes = [&] {
    std::string out = "(";
    for (size_t i = 0; i < args.size(); ++i)
      out +=
          (i ? ", " : "") + (early[i] ? typeName(early[i]->type)
                             : untypedRecord(*args[i]) ? "a record literal"
                                                       : "an integer literal");
    return cat(out, ")");
  };
  for (sema::FuncSig *cand : set) {
    std::string label =
        !cand->isGeneric() ? cat("'", sema::behindWrapper(cand->name), "'")
        : generics == 1
            ? cat("the generic '", name, "'")
            : cat("the generic '", name, "' at line ", cand->item->loc.line);
    sema::FuncSig *sig = cand;
    std::map<std::string, Type> bound;
    bool constrained = false;
    // The adapters the call names, and those this candidate uses.
    std::map<std::string, std::string> named;
    Choice choice;
    if (cand->isGeneric()) {
      std::vector<const Node *> vps = valueParamsOf(*cand);
      if (vps.size() != args.size()) {
        rejected.push_back(
            cat(label, " takes ", plural(vps.size(), "argument")));
        continue;
      }
      // `empty<u32, u64>` beside `empty<u32>`: a candidate with fewer
      // type parameters than the call gives is another overload's, not
      // an error.
      if (targs) {
        size_t positional = 0;
        for (size_t i = 1; i < targs->kids.size(); ++i)
          positional += targs->kids[i]->kind != NodeKind::NamedArg;
        if (positional > cand->typeParams.size()) {
          rejected.push_back(
              cat(label, " takes ",
                  plural(cand->typeParams.size(), "type argument")));
          continue;
        }
      }
      if (!bindTypeArgs(*cand, targs, bound, &named))
        return std::nullopt;
      bool clash = false;
      for (size_t i = 0; i < args.size() && !clash; ++i) {
        const Node &p = *vps[i];
        if (!early[i] || p.kids.empty() || p.kids[0]->kind != NodeKind::Annot)
          continue;
        if (sema::isLiteral(*p.kids[0], types_)) {
          std::optional<std::string> t = literalText(*args[i]);
          clash = !t;
          if (t)
            bound.emplace(sema::literalParam(p.text), literalType(*t));
          continue;
        }
        clash =
            !types_.unify(*p.kids[0], early[i]->type, cand->typeParams, bound);
      }
      if (const Node *ra = retAnnotOf(*cand))
        if (expected && !isUnit(expected))
          types_.unify(*ra, expected, cand->typeParams, bound);
      size_t fromArguments = bound.size();
      if (!clash)
        deduceFromConstraints(*cand, bound);
      constrained = bound.size() > fromArguments;
      std::string unknown;
      for (const std::string &t : cand->typeParams)
        if (!bound.count(t))
          unknown = t;
      if (clash || !unknown.empty()) {
        rejected.push_back(
            label + (clash ? " does not fit these types"
                           : cat(": '", unknown, "' cannot be deduced")));
        continue;
      }
      // A type that does not meet a constraint removes the candidate.
      if (std::optional<std::string> why =
              constraintsUnmet(*cand, bound, named, &choice)) {
        rejected.push_back(cat(label, ": ", *why));
        continue;
      }
      trial.push_back(*cand);
      sig = &trial.back();
      sig->typeArgs = bound;
      sig->result = Type();
      // A signature that cannot be formed for these types removes the
      // candidate (ADR 0035, "What may fail softly").
      std::optional<std::string> soft;
      bool formed = substitute(*sig, soft);
      if (!formed && soft) {
        rejected.push_back(cat(label, ": ", *soft));
        continue;
      }
      if (!formed)
        return std::nullopt;
    } else if (targs) {
      rejected.push_back(cat(label, " is not generic"));
      continue;
    } else if (size_t written = writtenParams(*sig); written != args.size()) {
      rejected.push_back(cat(label, " takes ", plural(written, "argument")));
      continue;
    }
    Candidate c{sig,   cand->isGeneric(), bound, {}, cand, choice,
                label, constrained};
    bool fits = true;
    for (size_t i = 0; i < args.size() && fits; ++i) {
      Type want = sig->params[i].type;
      int score = 0;
      if (types_.borrowedArrow(want))
        score = takesBorrowed(want, callable[i], early[i]) ? 2 : 0;
      else if (callable[i])
        score = 0;
      else if (!early[i] && untypedRecord(*args[i]))
        score = hasExactlyFields(want, *args[i]) ? 2 : 0;
      else if (!early[i] && !valuesOf(*args[i]).empty())
        score = llvm::any_of(
                    valuesOf(*args[i]),
                    [&](const sema::FuncSig *v) { return v->result == want; })
                    ? 2
                    : 0;
      else if (!early[i])
        score = mlir::isa<IntType>(want) ? 2 : 0;
      else if (early[i]->type == want)
        score = 2;
      else if (converts(early[i]->type, want))
        score = 1;
      fits = score > 0;
      c.score.push_back(score);
    }
    if (!fits) {
      rejected.push_back(cat(label, " does not take these types"));
      continue;
    }
    viable.push_back(std::move(c));
  }
  // A candidate viable only through a type argument a constraint gave
  // gives way to one the arguments alone make viable, so overloads that
  // resolved before deduction from constraints still do.
  if (llvm::any_of(viable, [](const Candidate &c) { return !c.constrained; }))
    llvm::erase_if(viable, [](const Candidate &c) { return c.constrained; });
  // `--explain-overloads`: every candidate, why each one that was
  // removed was, and which one the call chose (ADR 0035).
  auto explain = [&](const Candidate *chosen, const std::string &outcome) {
    if (!options_.explanations || checking_ ||
        n.loc.line != options_.explainLine)
      return;
    auto note = [&](std::string m) {
      options_.explanations->push_back({n.loc, std::move(m)});
    };
    note(cat("the call of '", name, "' with ", argTypes(), " has ",
             plural(viable.size() + rejected.size(), "candidate")));
    for (const Candidate &c : viable)
      note(cat("  ", c.label, ": ",
               (&c == chosen ? std::string("viable, and chosen")
                             : std::string("viable"))));
    for (const std::string &r : rejected)
      note(cat("  removed: ", r));
    if (!outcome.empty())
      note(cat("  ", outcome));
  };
  if (viable.empty())
    explain(nullptr, "no candidate is left");
  if (viable.empty() && checking_) {
    std::vector<Type> abstract;
    for (const std::optional<TV> &e : early)
      if (e && archetypes_.count(e->type))
        abstract.push_back(e->type);
    if (!abstract.empty())
      return fail(n, notPromised(name, abstract));
  }
  if (viable.empty()) {
    std::string why = cat("no overload of '", name, "' takes ", argTypes());
    for (const std::string &r : rejected)
      why += cat("; ", r);
    return fail(n, why);
  }
  // A call with no arguments, as of the constant a concept requires
  // (a monoid's `empty`), is told apart by the type its context expects
  // (ADR 0106, section 4).
  // With no type expected, a generic body means its own requirement,
  // whose type is one of its type parameters.
  if (args.empty() && viable.size() > 1) {
    auto fits = [&](const Candidate &c) {
      return expected ? c.sig->result == expected
                      : checking_ && archetypes_.count(c.sig->result) > 0;
    };
    if (llvm::any_of(viable, fits))
      llvm::erase_if(viable, [&](const Candidate &c) { return !fits(c); });
  }
  // So is `widen b` or `make h v` of a type the module boxes as two
  // concepts: each concept has its own, and they differ only in the box they
  // return (ADR 0046, #2312).
  auto boxes = [&] {
    return viable.size() > 1 && llvm::all_of(viable, [](const Candidate &c) {
             return c.origin->item && hasFlag(*c.origin->item, "box_widen");
           });
  };
  if (expected && boxes()) {
    auto fits = [&](const Candidate &c) { return c.sig->result == expected; };
    if (llvm::any_of(viable, fits))
      llvm::erase_if(viable, [&](const Candidate &c) { return !fits(c); });
  }
  auto beats = [&](const Candidate &a, const Candidate &b) {
    bool better = false;
    for (size_t i = 0; i < a.score.size(); ++i) {
      if (a.score[i] < b.score[i])
        return false;
      better = better || a.score[i] > b.score[i];
    }
    if (better || (!a.generic && b.generic))
      return true;
    // Between generics, the more specific parameter patterns, then the
    // stronger constraints.
    return a.generic && b.generic && moreSpecific(*a.origin, *b.origin) > 0;
  };
  const Candidate *best = nullptr;
  for (const Candidate &c : viable) {
    bool all = true;
    for (const Candidate &o : viable)
      if (&o != &c && !beats(c, o))
        all = false;
    if (all)
      best = &c;
  }
  if (!best) {
    // Candidates no other beats, all with the same parameter types:
    // overloads told apart by their preconditions (ADR 0034). The call
    // goes to the least specific; the verifier may choose a more
    // specific one whose precondition it proves at the call.
    std::vector<const Candidate *> top;
    for (const Candidate &c : viable) {
      bool beaten = false;
      for (const Candidate &o : viable)
        if (&o != &c && beats(o, c))
          beaten = true;
      if (!beaten)
        top.push_back(&c);
    }
    auto twins = top.empty() ? preconditionOrder_.end()
                             : preconditionOrder_.find(top[0]->sig->name);
    bool tied = top.size() > 1 && twins != preconditionOrder_.end();
    for (const Candidate *c : top)
      tied = tied && !c->generic &&
             llvm::is_contained(twins->second, c->sig->name);
    if (tied) {
      std::vector<std::string> order;
      for (const std::string &sym : twins->second)
        for (const Candidate *c : top)
          if (c->sig->name == sym)
            order.push_back(sym);
      sema::FuncSig &general = sigs_.at(order.back());
      // A contract means the same in every build: it uses the general
      // overload.
      if (!contract_) {
        llvm::SmallVector<mlir::Attribute> refs;
        for (const std::string &sym : order)
          refs.push_back(mlir::FlatSymbolRefAttr::get(&ctx_, sym));
        openCandidates_ = b_.getArrayAttr(refs);
        openFor_ = order.back();
      }
      explain(nullptr, "the verifier chooses among them by precondition, "
                       "most specific first");
      unmade(general);
      return genCall(n, general, args, &early);
    }
    if (boxes()) {
      std::string made;
      for (size_t i = 0; i < viable.size(); ++i) {
        if (i)
          made += i + 1 == viable.size() ? " or " : ", ";
        made += typeName(viable[i].sig->result);
      }
      explain(nullptr, "they differ only in the box they make");
      return fail(n,
                  cat("this '", name, "' could make a ", made,
                      "; say which, as in 'let b : box C = ", name, " ...'"));
    }
    std::string why = cat("the call of '", name, "' with ", argTypes(),
                          " is ambiguous between");
    bool generic = false;
    for (size_t i = 0; i < viable.size(); ++i) {
      const std::string &l = viable[i].label;
      bool quoted = !l.empty() && l[0] == '\'';
      why += (i ? (i + 1 == viable.size() ? " and " : ", ") : " ") +
             (quoted ? l : l.substr(4));
      generic = generic || viable[i].generic;
    }
    explain(nullptr, "none of them is the most specific");
    return fail(n, why + (generic ? "; neither is more specific than the "
                                    "other"
                                  : "; give the arguments' types, as in "
                                    "'let x : u8 = ...'"));
  }
  explain(best, "");
  sema::FuncSig *callee = best->sig;
  if (best->generic) {
    callee = genericInstance(*best->origin, best->bound, best->choice);
    if (!callee)
      return std::nullopt;
  }
  unmade(*callee);
  return genCall(n, *callee, args, &early);
}

std::optional<Gen::Callable> Gen::callableOf(const Node &a) {
  const Node *fn = &a;
  if (a.kind == NodeKind::RecordLit && a.kids.size() == 1 &&
      a.kids[0]->kind == NodeKind::FieldInit &&
      llvm::StringRef(a.kids[0]->text).starts_with("raw#") &&
      a.kids[0]->kids.size() == 1)
    fn = a.kids[0]->kids[0].get();
  if (fn->kind == NodeKind::Name && fn->flags.empty() && !lookup(fn->text)) {
    std::vector<sema::FuncSig *> set = overloadSet(fn->text);
    if (set.size() != 1 || set[0]->isGeneric())
      return std::nullopt;
    const sema::FuncSig &f = *set[0];
    llvm::SmallVector<Type> in;
    for (const sema::Param &p : f.params)
      in.push_back(p.type);
    llvm::SmallVector<Type> out;
    if (f.result && !isUnit(f.result))
      out.push_back(f.result);
    return Callable{in.size(), mlir::FunctionType::get(&ctx_, in, out)};
  }
  // A local that holds a lambda.
  if (fn->kind == NodeKind::Name && fn->flags.empty())
    if (BindingPtr b = lookup(fn->text))
      for (const sema::FuncSig *f : overloadSet("apply")) {
        if (f->isGeneric() || f->params.empty() ||
            f->params[0].type != b->type || !f->result)
          continue;
        llvm::SmallVector<Type> in, out;
        for (const sema::Param &p : llvm::drop_begin(f->params))
          in.push_back(p.type);
        if (!isUnit(f->result))
          out.push_back(f->result);
        return Callable{in.size(), mlir::FunctionType::get(&ctx_, in, out)};
      }
  if (fn->kind != NodeKind::Lambda)
    return std::nullopt;
  Callable c;
  llvm::SmallVector<Type> in, out;
  bool typed = true;
  const Node *ret = nullptr;
  for (const NodePtr &k : fn->kids) {
    if (k->kind == NodeKind::RetAnnot)
      ret = k.get();
    if (k->kind != NodeKind::LParam)
      continue;
    ++c.arity;
    if (k->kids.size() < 2 || k->kids[1]->kind != NodeKind::Annot) {
      typed = false;
      continue;
    }
    Type t = types_.resolveAnnot(*k->kids[1]);
    if (!t)
      return std::nullopt;
    in.push_back(t);
  }
  if (typed && ret && !ret->kids.empty() &&
      ret->kids[0]->kind == NodeKind::Annot) {
    Type r = types_.resolveAnnot(*ret->kids[0]);
    if (!r)
      return std::nullopt;
    if (!isUnit(r))
      out.push_back(r);
    c.type = mlir::FunctionType::get(&ctx_, in, out);
  }
  return c;
}

// Whether a borrowed parameter of type `want` takes the argument: one
// of the same function type, or a lambda of as many parameters whose
// types are not written; a stored reference of the same function type;
// or a borrowed reference of the same arrow.
bool Gen::takesBorrowed(Type want, const std::optional<Callable> &c,
                        const std::optional<TV> &e) {
  auto rt = mlir::cast<RecordType>(want);
  auto code = mlir::cast<mlir::FunctionType>(rt.getFieldTypes()[0]);
  auto own = mlir::FunctionType::get(&ctx_, code.getInputs().drop_front(),
                                     code.getResults());
  if (c)
    return c->type ? c->type == own : c->arity == own.getNumInputs();
  if (!e)
    return false;
  if (e->type == want || e->type == own)
    return true;
  if (std::optional<std::string> field = arrowField(e->type))
    return mlir::cast<RecordType>(e->type).getFieldTypes()[0] == own;
  return false;
}

// Whether `coerce` accepts a value of type `from` where `to` is wanted.
bool Gen::converts(Type from, Type to) {
  if (mlir::isa<IntType>(from) && mlir::isa<IntType>(to))
    return true;
  if (auto a = mlir::dyn_cast<ArrayType>(from))
    if (auto sl = mlir::dyn_cast<SliceType>(to))
      return a.getElementType() == sl.getElementType();
  return false;
}

// The value parameters of a function as written: not `()` and not the
// type parameters.
std::vector<const Node *> Gen::valueParamsOf(const sema::FuncSig &sig) {
  std::vector<const Node *> out;
  for (const syntax::NodePtr &p : sig.item->kids[0]->kids)
    if (p->kind != NodeKind::ParamUnit && !sema::isTypeParam(*p))
      out.push_back(p.get());
  return out;
}

const Node *Gen::retAnnotOf(const sema::FuncSig &sig) {
  const Node &ret = *sig.item->kids[1];
  return ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
                 ret.kids[0]->kind == NodeKind::Annot
             ? ret.kids[0].get()
             : nullptr;
}

// Resolves a candidate's signature for its type arguments. A type that a
// metaprogram cannot form leaves its reason in `soft` instead of an
// error, so the caller can remove the candidate (ADR 0035).
bool Gen::substitute(sema::FuncSig &sig, std::optional<std::string> &soft) {
  std::optional<std::string> *saved = softFailure_;
  softFailure_ = &soft;
  bool ok = sema::resolveSignature(sig, types_, diags_);
  softFailure_ = saved;
  return ok;
}

// Makes every type-level metaprogram callable from types and `where`
// predicates.
void Gen::collectTypeFunctions(const Node &program) {
  for (const syntax::NodePtr &item : program.kids) {
    if (!syntax::isTypeLevelMetaItem(*item))
      continue;
    const Node &ret = *item->kids[1]->kids[0]->kids[1];
    // One that makes a type or a type's value argument is called from
    // types; one that decides is called from constraints.
    bool value = ret.kind == NodeKind::TypeName && ret.text == "usize";
    auto &table =
        ret.kind == NodeKind::TypeKind || value ? typeFns_ : typePredicates_;
    if (typeFns_.count(item->text) || typePredicates_.count(item->text)) {
      diags_.error(item->loc, cat("'", item->text, "' is already defined"));
      continue;
    }
    table[item->text] = item.get();
    interp_.define(*item);
  }
  checkTotality();
  meta::TypeHost host;
  host.named = [this](const std::string &name) -> std::optional<std::string> {
    Type t = types_.builtin(name);
    if (!t)
      t = types_.named(name);
    if (!t)
      return std::nullopt;
    return typeValue(t)->s;
  };
  host.info = [this](const std::string &spelling) {
    return typeInfo(typeValues_.at(spelling));
  };
  // `target_value "vector_bits"`, for the target being compiled for
  // (ADR 0087).
  host.target = [this](const std::string &name) {
    return targetModelValue(options_.triple, name, options_.targetValues);
  };
  interp_.setTypeHost(std::move(host));
  types_.setTypeFunctions(
      [this](const std::string &name) { return typeFns_.count(name) != 0; },
      [this](const std::string &name, llvm::ArrayRef<Type> args,
             syntax::SourceLoc at) {
        return callTypeFunction(name, args, at);
      });
  types_.setTypePredicates(
      [this](const std::string &name) {
        return typePredicates_.count(name) != 0;
      },
      [this](const Node &q, const std::map<std::string, Type> &bound,
             const std::set<std::string> &valueNames)
          -> std::optional<std::string> {
        // A stand-in stands for every argument, so an instance formed to
        // rank overloads meets every constraint.
        for (auto &[name, t] : bound)
          if (standIns_.contains(t) || valueStandIns_.contains(t))
            return std::nullopt;
        return predicateUnmet(q, bound, valueNames);
      });
  types_.setOnStandIn([this](Type t) {
    if (standIns_.contains(t) || valueStandIns_.contains(t)) {
      if (checking_)
        opaqueStandIn_ = true;
      return true;
    }
    return false;
  });
  types_.setOnTypeTheory([this](const sema::Generic &g,
                                llvm::ArrayRef<Type> args,
                                syntax::SourceLoc at) {
    if (!discoveredTypeTheories_)
      return;
    for (Type a : args)
      if (standIns_.contains(a) || valueStandIns_.contains(a))
        return;
    TypeTheoryReq req;
    req.generic = g.name;
    req.at = at;
    for (size_t i = 0; i < args.size(); ++i) {
      const Node *vt = i < g.valueTypes.size() ? g.valueTypes[i] : nullptr;
      if (vt) {
        auto single = mlir::dyn_cast<IntType>(args[i]);
        if (!single || single.getLo() != single.getHi())
          return;
        req.args.push_back(llvm::toString(single.getLo(), 10, true));
        req.isValue.push_back(true);
      } else {
        req.args.push_back(sema::typeName(args[i]));
        req.isValue.push_back(false);
      }
    }
    discoveredTypeTheories_->push_back(std::move(req));
  });
}

// `lanes_theory<t, k>.lane` or `M.lanes_theory<f32, 4>.lane`: resolves a
// member of a generated theory instance (ADR 0088, section 3), or nullopt
// when `field` is an ordinary record field access.
std::optional<std::string> Gen::resolveTheoryInstanceMember(const Node &field) {
  if (field.kind != NodeKind::Field || field.kids.size() != 1 ||
      field.kids[0]->kind != NodeKind::Instantiate ||
      field.kids[0]->kids.size() < 2)
    return std::nullopt;
  const Node &inst = *field.kids[0];
  std::function<std::string(const Node &)> dotted =
      [&](const Node &e) -> std::string {
    if (e.kind == NodeKind::Name)
      return e.text;
    if (e.kind == NodeKind::Field && e.kids.size() == 1) {
      std::string b = dotted(*e.kids[0]);
      return b.empty() ? "" : cat(b, ".", e.text);
    }
    return "";
  };
  std::string gen = dotted(*inst.kids[0]);
  if (gen.empty())
    return std::nullopt;
  std::string args;
  for (size_t i = 1; i < inst.kids.size(); ++i) {
    const Node &a = *inst.kids[i];
    std::string piece;
    if (a.kind == NodeKind::IntLit || a.kind == NodeKind::FloatLit ||
        a.kind == NodeKind::BoolLit || a.kind == NodeKind::StringLit) {
      piece = a.text;
    } else if (a.kind == NodeKind::Name || a.kind == NodeKind::TypeName) {
      if (const sema::TypeResolver::ValueArg *vp = types_.valueParam(a.text)) {
        piece = llvm::toString(vp->value, 10, true);
      } else if (Type tp = types_.typeParam(a.text)) {
        if (standIns_.contains(tp) || valueStandIns_.contains(tp)) {
          if (checking_)
            opaqueStandIn_ = true;
          return std::nullopt;
        }
        auto single = mlir::dyn_cast<IntType>(tp);
        piece = (single && single.getLo() == single.getHi())
                    ? llvm::toString(single.getLo(), 10, true)
                    : sema::typeName(tp);
      } else if (Type bt = types_.builtin(a.text)) {
        piece = sema::typeName(bt);
      } else if (Type nt = types_.named(a.text)) {
        piece = sema::typeName(nt);
      } else {
        piece = a.text;
      }
    } else {
      Type rt = types_.resolve(a);
      if (!rt)
        return std::nullopt;
      if (standIns_.contains(rt) || valueStandIns_.contains(rt)) {
        if (checking_)
          opaqueStandIn_ = true;
        return std::nullopt;
      }
      auto single = mlir::dyn_cast<IntType>(rt);
      piece = (single && single.getLo() == single.getHi())
                  ? llvm::toString(single.getLo(), 10, true)
                  : sema::typeName(rt);
    }
    args += (i > 1 ? ", " : "") + piece;
  }
  std::string suffix = cat("<", args, ">.", field.text);
  std::string direct = gen + suffix;
  if (sigs_.count(direct) || overloads_.count(direct))
    return direct;
  if (gen.find('.') == std::string::npos && !moduleName_.empty()) {
    std::string qualified = cat(moduleName_, ".", direct);
    if (sigs_.count(qualified) || overloads_.count(qualified))
      return qualified;
  }
  return std::nullopt;
}

// Decides which type-level metaprograms terminate (ADR 0035, "Constraints
// are total"): each one on its own, then through what it calls. One that
// does not is only an error where a type or a constraint uses it.
void Gen::checkTotality() {
  auto isMeta = [this](const std::string &n) {
    return typeFns_.count(n) || typePredicates_.count(n);
  };
  std::map<std::string, std::set<std::string>> callees;
  for (auto *table : {&typeFns_, &typePredicates_})
    for (auto &[name, item] : *table) {
      // A name a type-level metaprogram cannot call is caught when it
      // runs; only the metaprograms it can call matter here.
      if (std::optional<std::string> why =
              meta::checkOwnTotality(*item, isMeta, callees[name]))
        notTotal_[name] = *why;
    }
  // Through its callees: a cycle between metaprograms would need one
  // measure that all of them decrease, which is not supported yet.
  std::map<std::string, int> state; // 1 visiting, 2 done
  std::function<void(const std::string &, std::vector<std::string> &)> visit =
      [&](const std::string &name, std::vector<std::string> &path) {
        state[name] = 1;
        path.push_back(name);
        for (const std::string &c : callees[name]) {
          if (state[c] == 1) {
            std::string cycle;
            auto from = std::find(path.begin(), path.end(), c);
            for (auto it = from; it != path.end(); ++it)
              cycle += cat("'", *it, "' calls ");
            cycle += cat("'", c, "'");
            for (auto it = from; it != path.end(); ++it)
              if (!notTotal_.count(*it))
                notTotal_[*it] = cat("it is mutually recursive (", cycle,
                                     "), which is not supported yet");
            continue;
          }
          if (state[c] == 0)
            visit(c, path);
          if (notTotal_.count(c) && !notTotal_.count(name))
            notTotal_[name] = cat("it calls '", c,
                                  "', which may not "
                                  "terminate: ",
                                  notTotal_.at(c));
        }
        path.pop_back();
        state[name] = 2;
      };
  for (auto &[name, cs] : callees) {
    std::vector<std::string> path;
    if (state[name] == 0)
      visit(name, path);
  }
}

// The error for a use of a metaprogram that may not terminate, or
// nothing. `use` says where it is used: "a type" or "a constraint".
bool Gen::reportNotTotal(const std::string &name, syntax::SourceLoc at,
                         const char *use) {
  auto it = notTotal_.find(name);
  if (it == notTotal_.end())
    return false;
  std::string key = cat(name, "@", at.line, ":", at.column);
  if (!reportedNotTotal_.insert(key).second)
    return true;
  diags_.error(at, cat("'", name, "' is used in ", use,
                       ", so it must terminate, but ", it->second));
  return true;
}

// The type-level metaprograms that `n` names.
void Gen::metaNamesIn(const Node &root, std::vector<const Node *> &out) const {
  syntax::preorder(root, [&](const Node &n) {
    if (n.kind == NodeKind::Name &&
        (typeFns_.count(n.text) || typePredicates_.count(n.text)))
      out.push_back(&n);
    return true;
  });
}

std::string Gen::metaFailure(const meta::MetaError &e) {
  if (isInternal(e))
    return cat("internal compiler error: a metaprogram that terminates ran "
               "out of steps (",
               e.message, ")");
  return e.message;
}

// What a type is made of, for `type_kind`, `element`, `field_types`,
// `type_args` and `size_of`.
meta::TypeInfo Gen::typeInfo(Type t) {
  meta::TypeInfo info;
  info.size = byteSize(t);
  if (mlir::isa<IntType>(t)) {
    info.kind = "int";
  } else if (mlir::isa<mlir::FloatType>(t)) {
    info.kind = "float";
  } else if (t == types_.boolType()) {
    info.kind = "bool";
  } else if (types_.isUnit(t)) {
    info.kind = "unit";
  } else if (auto a = mlir::dyn_cast<ArrayType>(t)) {
    info.kind = "array";
    info.element = typeValue(a.getElementType())->s;
    info.length = static_cast<int64_t>(a.getLength());
  } else if (auto sl = mlir::dyn_cast<SliceType>(t)) {
    info.kind = "slice";
    info.element = typeValue(sl.getElementType())->s;
  } else if (types_.isVariant(t)) {
    info.kind = "variant";
    for (const sema::Ctor *c : types_.ctorsOf(t))
      if (c->payload)
        info.fields.push_back(typeValue(c->payload)->s);
  } else if (auto r = mlir::dyn_cast<RecordType>(t)) {
    info.kind = standIns_.contains(t) ? "unknown" : "record";
    for (Type f : r.getFieldTypes())
      info.fields.push_back(typeValue(f)->s);
  } else {
    info.kind = "unknown";
  }
  if (const sema::Instance *inst = types_.instanceOf(t)) {
    info.generic = inst->generic;
    for (Type a : inst->args)
      info.args.push_back(typeValue(a)->s);
  }
  return info;
}

// A type as a metaprogram's value.
meta::ValuePtr Gen::typeValue(Type t) {
  std::string spelling = sema::typeName(t);
  typeValues_[spelling] = t;
  return meta::Interpreter::typeValue(std::move(spelling));
}

// `size_of t`: the bytes a value takes. An integer takes the smallest of
// 1, 2, 4 or 8 bytes that holds its range, a bool 1, an array its
// elements', and a record the sum of its fields' (before layout packs
// them, ADR 0030). A slice and a stand-in have no fixed size.
std::optional<int64_t> Gen::byteSize(Type t) {
  if (standIns_.contains(t))
    return std::nullopt;
  if (auto i = mlir::dyn_cast<IntType>(t)) {
    const llvm::APInt &lo = i.getLo(), &hi = i.getHi();
    unsigned bits = lo.isNegative() ? std::max(lo.getSignificantBits(),
                                               hi.getSignificantBits())
                                    : hi.getActiveBits();
    for (unsigned w : {8u, 16u, 32u, 64u})
      if (bits <= w)
        return w / 8;
    return std::nullopt;
  }
  if (t == types_.boolType())
    return 1;
  if (types_.isUnit(t))
    return 0;
  if (auto f = mlir::dyn_cast<mlir::FloatType>(t))
    return f.getWidth() / 8;
  if (auto a = mlir::dyn_cast<ArrayType>(t)) {
    std::optional<int64_t> e = byteSize(a.getElementType());
    if (!e)
      return std::nullopt;
    return *e * static_cast<int64_t>(a.getLength());
  }
  if (auto r = mlir::dyn_cast<RecordType>(t)) {
    int64_t total = 0;
    for (Type f : r.getFieldTypes()) {
      std::optional<int64_t> n = byteSize(f);
      if (!n)
        return std::nullopt;
      total += *n;
    }
    return total;
  }
  return std::nullopt;
}

// `widen u8` in a type: runs the metaprogram `widen` on u8. Its failure
// is an error at the type for now; ADR 0035 step 3 makes it remove an
// overload candidate instead.
Type Gen::callTypeFunction(const std::string &name, llvm::ArrayRef<Type> args,
                           syntax::SourceLoc at) {
  std::string spelled = name;
  for (Type a : args) {
    std::string t = sema::typeName(a);
    spelled +=
        t.find(' ') == std::string::npos ? cat(" ", t) : cat(" (", t, ")");
  }
  if (reportNotTotal(name, at, "a type"))
    return {};
  size_t arity = interp_.arity(name);
  if (args.size() != arity) {
    diags_.error(at, cat("'", name, "' takes ", arity, " type argument",
                         (arity == 1 ? "" : "s"), ", found ", args.size()));
    return {};
  }
  // A stand-in stands for every type, and so does what a metaprogram
  // makes of it: `widen t` is known only for each instance.
  for (Type a : args)
    if (standIns_.contains(a)) {
      Type r = RecordType::get(&ctx_, spelled, {}, {});
      standIns_.insert(r);
      if (checking_)
        opaqueStandIn_ = true;
      return r;
    }
  // A `usize` parameter takes a value argument, int{4..4}, as the
  // integer 4 (ADR 0087).
  const Node *item =
      typeFns_.count(name) ? typeFns_.at(name) : typePredicates_.at(name);
  std::vector<meta::ValuePtr> values;
  for (size_t i = 0; i < args.size(); ++i) {
    const Node &pt = *item->kids[0]->kids[i]->kids[0]->kids[1];
    if (pt.kind == NodeKind::TypeKind) {
      values.push_back(typeValue(args[i]));
      continue;
    }
    auto single = mlir::dyn_cast<IntType>(args[i]);
    if (!single || single.getLo() != single.getHi()) {
      diags_.error(at, cat("'", name, "' takes a value for '",
                           item->kids[0]->kids[i]->text, "', not ",
                           sema::typeName(args[i])));
      return {};
    }
    meta::Value n;
    n.kind = meta::Value::Kind::Int;
    n.i = single.getLo().getSExtValue();
    values.push_back(std::make_shared<const meta::Value>(std::move(n)));
  }
  interp_.setSite(at);
  try {
    meta::ValuePtr v = interp_.call(name, std::move(values));
    const Node &ret = *item->kids[1]->kids[0]->kids[1];
    // A value argument comes back as the type int{v..v}, which is how
    // a type's value arguments are spelled.
    if (ret.kind == NodeKind::TypeName && ret.text == "usize") {
      if (v->kind != meta::Value::Kind::Int || v->i < 0) {
        diags_.error(at, cat("'", name,
                             "' must return a usize, but "
                             "returned ",
                             (v->kind == meta::Value::Kind::Int
                                  ? std::string("a negative integer")
                                  : meta::Interpreter::kindName(v->kind))));
        return {};
      }
      llvm::APInt n(kWidth, static_cast<uint64_t>(v->i));
      return IntType::get(&ctx_, n, n);
    }
    if (v->kind != meta::Value::Kind::Type) {
      diags_.error(at, cat("'", name, "' must return a type, but returned ",
                           meta::Interpreter::kindName(v->kind)));
      return {};
    }
    return typeValues_.at(v->s);
  } catch (const meta::MetaError &e) {
    std::string why =
        cat("the type '", spelled, "' cannot be formed: ", metaFailure(e));
    // A failure removes the candidate being substituted; running out of
    // steps never does.
    if (softFailure_ && !isInternal(e)) {
      if (!*softFailure_)
        *softFailure_ = why;
    } else {
      diags_.error(at, why);
    }
  } catch (const meta::Deferred &d) {
    diags_.error(at, cat("the type '", spelled,
                         "' cannot be formed: it "
                         "needs the type '",
                         d.type, "'"));
  }
  return {};
}

} // namespace pia::irgen
