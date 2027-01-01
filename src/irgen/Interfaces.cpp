// Gen's methods for interfaces, and what a definition promises.
#include "irgen/Gen.h"
#include "irgen/Suspends.h"

namespace pia::irgen {

// Checks that the operating system can start `main` (#547): it takes
// nothing, or the command line and perhaps the environment, gives an exit
// status, and asks nothing of a caller, since no Pia code calls it to prove a
// `requires` (#1691).
void Gen::checkMain(const sema::FuncSig &sig) {
  if (!sig.item)
    return;
  if (sig.isGeneric() || sig.isHigherOrder()) {
    diags_.error(sig.item->loc,
                 "'main' is what the operating system starts, so it cannot "
                 "be generic or take a function");
    return;
  }
  for (const syntax::NodePtr &c : sig.item->kids[2]->kids)
    if (c->kind == NodeKind::Requires)
      diags_.error(c->loc,
                   "'main' cannot have a 'requires': the operating system "
                   "starts it, and nothing proves the condition there; "
                   "test it in the body");
  for (auto [i, p] : llvm::enumerate(sig.params))
    if (i >= 2 || !isStrings(p)) {
      diags_.error(p.loc, "'main' takes nothing, or the command line and "
                          "then the environment as read-only parameters, "
                          "'main (args : [[u8]]) (env : [[u8]])'");
      break;
    }
  checkExitStatus(sig);
}

// Checks the result type of `main`, or nothing while it is still to be
// inferred from the body.
void Gen::checkExitStatus(const sema::FuncSig &sig) {
  // reportMain puts a program's `main` that returns a result behind one that
  // gives the exit status. A session's is a function like any other.
  if (sig.result && isResultType(sig.result) &&
      isExitStatus(types_.instanceOf(sig.result)->args[0]))
    return;
  if (sig.result && !isExitStatus(sig.result))
    diags_.error(sig.item->loc,
                 "'main' gives the program's exit status, so its result is "
                 "'unit' or an integer that fits in 'i32', such as 'u8'");
}

// Whether a parameter of `main` can hold the command line or the
// environment: a slice of byte slices that the function only reads for
// the length of the call.
bool Gen::isStrings(const sema::Param &p) {
  auto args = mlir::dyn_cast_or_null<SliceType>(p.type);
  auto arg =
      args ? mlir::dyn_cast<SliceType>(args.getElementType()) : SliceType();
  auto byte = arg ? mlir::dyn_cast<IntType>(arg.getElementType()) : IntType();
  bool readOnly = p.modifiers.empty() || p.modifiers == "in" ||
                  p.modifiers == "borrowed" || p.modifiers == "borrowed in";
  return byte && byte.getLo() == 0 && byte.getHi() == 255 && readOnly &&
         !p.spec && p.lender.empty() && p.regions.empty();
}

// Whether C's `int` holds every value of `main`'s result type. A `bool`
// is 0 or 1, as in C.
bool Gen::isExitStatus(Type t) {
  if (isUnit(t) || t.isInteger(1))
    return true;
  auto i = mlir::dyn_cast<IntType>(t);
  return i && i.getLo().sge(std::numeric_limits<int32_t>::min()) &&
         i.getHi().sle(std::numeric_limits<int32_t>::max());
}

// `#status e`, the body of the `main` that reportMain made: the exit status
// for `e`, what the program's own `main` returned. An `Err` is named on
// standard error, `pia: main failed: NoSpace`, and gives 1.
R Gen::genMainStatus(const Node &n) {
  if (diags_.hasErrors()) // its code may have no type to tell
    return std::nullopt;
  R r = genExpr(*n.kids[1], Type());
  if (!r)
    return r;
  const std::string whole = "__pia_main_result";
  auto status = [&](Type t, const std::string &name) -> std::string {
    if (isUnit(t))
      return "0";
    return t.isInteger(1) ? cat("if ", name, " then 1 else 0") : name;
  };
  std::string text;
  if (isExitStatus(r->type)) {
    text = status(r->type, whole);
  } else {
    const sema::Instance *inst =
        isResultType(r->type) ? types_.instanceOf(r->type) : nullptr;
    if (!inst || !isExitStatus(inst->args[0]))
      return fail(n, "'main' gives the program's exit status, so its result "
                     "is 'unit' or an integer that fits in 'i32', such as "
                     "'u8', or a 'result' of one of those");
    // The lines are one constant, so choosing one makes one slice, and one
    // goal, however many errors there are.
    std::string lines = "pia: main failed\\n", from = "0", to = "17";
    if (types_.isVariant(inst->args[1])) {
      lines.clear();
      from = to = "match __pia_main_error with";
      size_t at = 0;
      for (const sema::Ctor *c : types_.ctorsOf(inst->args[1])) {
        std::string line =
            cat("pia: main failed: ", c->name.substr(c->name.rfind('.') + 1));
        std::string arm = cat(" | ", c->name, c->payload ? " _" : "", " -> ");
        from += cat(arm, at);
        at += line.size() + 1;
        to += cat(arm, at);
        lines += cat(line, "\\n");
      }
    }
    bool unit = isUnit(inst->args[0]);
    text =
        cat("match ", whole, " with | Ok", unit ? "" : " __pia_main_ok", " -> ",
            status(inst->args[0], "__pia_main_ok"),
            " | Err __pia_main_error -> (let __pia_main_from : usize = (", from,
            ") in let __pia_main_to : usize = (", to,
            ") in let __pia_main_lines : [u8] = \"", lines, "\" in (", kMainSay,
            " 2 __pia_main_lines.[__pia_main_from .. __pia_main_to] "
            "(__pia_main_to - __pia_main_from); 1))");
  }
  syntax::Diagnostics none;
  syntax::NodePtr made =
      syntax::parseProgram(cat("let f () : i32 = ", text), none);
  if (none.hasErrors())
    return fail(n, cat("piac made a 'main' it cannot parse: '", text, "'"));
  syntax::preorder(*made, [&](Node &k) {
    k.loc = n.loc;
    return true;
  });
  const Node &body = *keep(std::move(made->kids[0]->kids[3]));
  pushScope();
  {
    BindingPtr b = bind(whole, r->value, r->type, false);
    b->lenders = lendersOf(*n.kids[1]);
    nameArrays(b, *n.kids[1]);
  }
  R out = genExpr(body, types_.builtin("i32"));
  if (out)
    out = coerce(*out, types_.builtin("i32"), body);
  popScope();
  return out;
}

// Checks the file's module header against the interfaces it claims, and
// records what the module exports: the functions those interfaces list.
// Everything else is private. A file with no header exports nothing but
// its `main`.
void Gen::checkModule(const Node &program) {
  const Node *header = nullptr;
  std::map<std::string, const Node *> interfaces;
  for (const syntax::NodePtr &item : program.kids) {
    if (item->kind == NodeKind::ModuleHeader)
      header = item.get();
    if (item->kind != NodeKind::Interface)
      continue;
    if (!interfaces.emplace(item->text, item.get()).second)
      diags_.error(item->loc,
                   cat("the interface '", item->text, "' is already defined"));
    checkInterfaceAttrs(*item);
  }
  // `main` is the program's entry point, and is never in an interface.
  for (const std::string &symbol : overloads_["main"])
    if (!sigs_.at(symbol).overloaded) {
      if (options_.exportMain) {
        exports_[symbol] = header ? header->text : "";
        abiC_.insert(symbol);
      }
      checkMain(sigs_.at(symbol));
    }
  for (const std::string &name : options_.entryPoints)
    for (const std::string &symbol : overloads_[name])
      if (!sigs_.at(symbol).overloaded) {
        exports_[symbol] = "";
        abiC_.insert(symbol);
      }
  if (!header)
    return;
  // The function that runs the module's init (ADR 0033), which the
  // launch of each program that imports the module calls, and its drop
  // at exit. No interface lists them: every module with an init exports
  // them.
  for (const char *name : {syntax::kModuleInitName, syntax::kModuleDropName})
    for (const std::string &symbol : overloads_[name])
      if (sigs_.at(symbol).item && llvm::StringRef(sigs_.at(symbol).item->flags)
                                       .starts_with("module_init"))
        exports_[symbol] = header->text;
  for (const syntax::NodePtr &a : header->kids[0]->kids)
    if (a->text != "trusted" || !a->kids.empty())
      diags_.error(a->loc, cat("unknown module attribute '@", a->text,
                               "'; a module header takes only @trusted"));
  // The types the module's interfaces list, abstract or not. An exported
  // signature may name only these, so importers can always form it.
  std::set<std::string> shown;
  for (const syntax::NodePtr &path : header->kids[1]->kids)
    if (auto it = interfaces.find(path->text); it != interfaces.end())
      for (const syntax::NodePtr &item : it->second->kids) {
        const Node &r = *item;
        if (r.kind == NodeKind::SigType ||
            (r.kind == NodeKind::SigVal &&
             r.kids[0]->kids[1]->kind == NodeKind::TypeKind))
          shown.insert(r.text);
      }
  std::set<std::string> claimed;
  for (const syntax::NodePtr &path : header->kids[1]->kids) {
    if (!claimed.insert(path->text).second) {
      diags_.error(path->loc,
                   cat("the module '", header->text, "' claims the interface '",
                       path->text, "' twice"));
      continue;
    }
    auto it = interfaces.find(path->text);
    if (it == interfaces.end()) {
      diags_.error(path->loc,
                   path->text.find('.') != std::string::npos
                       ? cat("the interface '", path->text,
                             "' is in another module; a module can claim "
                             "only interfaces declared in its own file "
                             "for now")
                       : cat("no interface '", path->text, "' in this file"));
      continue;
    }
    checkInterface(*header, *it->second, shown);
  }
  std::vector<std::string> concepts;
  for (const syntax::NodePtr &path : header->kids[1]->kids)
    if (auto it = interfaces.find(path->text); it != interfaces.end())
      for (const syntax::NodePtr &r : it->second->kids)
        if (r->kind == NodeKind::SigVal && r->flags == "meta")
          concepts.push_back(r->text);
  proveExportedConcepts(concepts);
  // An exported function's symbols come from what the interfaces list,
  // never from private overloads (#204): a name exported once is linked
  // and entered by that name, and only a name exported with several
  // overloads carries the parameter types, as `f(u8)`. An interface
  // that lists a generic overload beside it lists the name more than
  // once, and importers see them all, so each listing counts.
  std::map<std::string, unsigned> listed, inInterfaces;
  for (const auto &[symbol, path] : exports_)
    ++listed[sigs_.at(symbol).source()];
  for (const std::string &path : claimed)
    if (auto it = interfaces.find(path); it != interfaces.end())
      for (const syntax::NodePtr &r : it->second->kids)
        if (r->kind == NodeKind::SigVal && r->flags != "meta")
          ++inInterfaces[r->text];
  for (auto &[name, n] : listed)
    n = std::max(n, inInterfaces[name]);
  for (const auto &[symbol, path] : exports_) {
    const std::string &name = sigs_.at(symbol).source();
    linkNames_[symbol] = listed[name] == 1 ? name : symbol;
  }
}

// `@abi(c)` and `@within(Prefix)` are an interface's attributes.
void Gen::checkInterfaceAttrs(const Node &iface) {
  for (const syntax::NodePtr &a : attrsOf(iface).kids) {
    if (a->text == "abi" && a->kids.size() == 1 &&
        a->kids[0]->kind == NodeKind::Name && a->kids[0]->text == "c")
      continue;
    if (a->text == "within" && a->kids.size() == 1)
      continue;
    diags_.error(a->loc, a->text == "abi"
                             ? "@abi takes one argument, c"
                             : cat("unknown interface attribute '@", a->text,
                                   "'; an interface takes @abi(c) and "
                                   "@within(...)"));
  }
}

// An interface's attributes, which comments do not displace.
const Node &Gen::attrsOf(const Node &iface) {
  for (const syntax::NodePtr &k : iface.kids)
    if (k->kind == NodeKind::Attrs)
      return *k;
  return *iface.kids[0];
}

bool Gen::hasAbiC(const Node &iface) {
  for (const syntax::NodePtr &a : attrsOf(iface).kids)
    if (a->text == "abi")
      return true;
  return false;
}

// The module meets each item its interface lists: a function or value
// of exactly that type, with a contract at least as strong (proved, as a
// concept's requirement is), a type for `let t : type`, and the same
// definition for `let t = type ...`.
void Gen::checkInterface(const Node &header, const Node &iface,
                         const std::set<std::string> &shown) {
  const std::string key = cat(header.text, ".", iface.text);
  std::string outer =
      std::exchange(requirer_, cat("the interface '", iface.text, "'"));
  struct Restore {
    std::string &to, from;
    ~Restore() { to = std::move(from); }
  } restore{requirer_, std::move(outer)};
  std::string unmet =
      cat("the module '", header.text, "' does not meet '", iface.text, "': ");
  for (const syntax::NodePtr &item : iface.kids) {
    const Node &r = *item;
    if (r.kind == NodeKind::Hole) {
      diags_.error(
          r.loc, cat("the interface '", iface.text, "' is unfinished ('...')"));
      continue;
    }
    // `let theory T` (ADR 0088): the module declares T, whose members
    // are its items `T.x` once flattened.
    if (r.kind == NodeKind::SigTheory) {
      std::string prefix = cat(r.text, ".");
      auto member = sigs_.lower_bound(prefix);
      if ((member == sigs_.end() ||
           !llvm::StringRef(member->first).starts_with(prefix)) &&
          !typeItemWithPrefix(prefix))
        diags_.error(r.loc, cat(unmet, "no theory '", r.text, "'"));
      continue;
    }
    if (r.kind == NodeKind::SigType) {
      if (std::optional<std::string> name = privateType(*r.kids[0], shown))
        diags_.error(r.loc, cat("the type '", r.text,
                                "' is shown, but its "
                                "definition names '",
                                *name,
                                "', which "
                                "no interface of '",
                                header.text, "' lists"));
      const Node *own = typeItem(r.text);
      bool ownRec = own && own->flags.find("rec") != std::string::npos;
      if (!own)
        diags_.error(r.loc, cat(unmet, "no type '", r.text, "'"));
      else if (ownRec != (r.flags == "rec"))
        diags_.error(r.loc, cat(unmet, "the type '", r.text, "' is ",
                                (ownRec ? "" : "not "),
                                "recursive, so the interface must show it "
                                "with ",
                                (ownRec ? "'let rec'" : "'let'")));
      else if (!sameDefinition(*own, *r.kids[0]))
        diags_.error(r.loc, cat(unmet, "the type '", r.text,
                                "' is defined differently; an interface "
                                "that shows a type with '=' must show its "
                                "definition exactly"));
      continue;
    }
    if (r.kind != NodeKind::SigVal)
      continue;
    // `let meta C : concept`: the concept, exported with its definition.
    // `let meta m : item` (any other result): a metaprogram, which
    // expansion has run and removed; the expander checks it is defined.
    if (r.flags == "meta") {
      const Node &t = *r.kids[0]->kids[1];
      // Only a concept is checked here; `: type` lists a type-level
      // metaprogram, which the expander checks like any other.
      if (t.kind != NodeKind::TypeName || t.text != "concept")
        continue;
      if (!concepts_.count(r.text))
        diags_.error(r.loc, cat(unmet, "no concept '", r.text, "'"));
      continue;
    }
    const Node &type = *r.kids[0]->kids[1];
    // `let spec f : ...`: a spec function, exported with its definition
    // so importers reason with its body; codegen erases it, so it has
    // no link symbol.
    if (r.flags == "spec") {
      if (std::optional<std::string> name = privateType(type, shown))
        diags_.error(r.loc, cat("'", r.text,
                                "' is exported, but its type "
                                "names '",
                                *name,
                                "', which no "
                                "interface of '",
                                header.text, "' lists"));
      const sema::FuncSig *own = nullptr;
      for (const std::string &symbol : overloads_[r.text])
        if (!own && sigs_.at(symbol).item &&
            hasFlag(*sigs_.at(symbol).item, "spec") &&
            sameSignature(r, *sigs_.at(symbol).item))
          own = &sigs_.at(symbol);
      bool found = own != nullptr;
      // A spec function over function values, such as a law (ADR 0044).
      if (auto h = hofs_.find(r.text); h != hofs_.end())
        for (const sema::FuncSig &f : h->second)
          found =
              found || (hasFlag(*f.item, "spec") && sameSignature(r, *f.item));
      if (!found)
        diags_.error(r.loc, cat(unmet, "no spec function '", r.text,
                                "' with exactly this signature; a spec "
                                "function is exported with its definition, "
                                "so its interface entry repeats its "
                                "parameters and result"));
      // Importers reason with the definition, but the interface's
      // contract is a claim too, so it must follow from the definition's
      // (#591): by the lemma an ordinary function's is proved by. One
      // the definition took from the interface, or states exactly, has
      // nothing to prove.
      if (own && !r.kids[2]->kids.empty() &&
          own->item->kids[2]->flags != "inherited" &&
          !sameContract(*own->item->kids[2], *r.kids[2])) {
        std::vector<std::string> names;
        for (const Node *a = r.kids[0]->kids[1].get();
             a->kind == NodeKind::ArrowType; a = a->kids[1].get())
          names.push_back(a->kids[0]->text);
        if (names.size() == own->params.size())
          queueContractLemma(r, key, names, *own, {}, nullptr);
      }
      continue;
    }
    // A monomorphic higher-order function has no code of its own, only
    // its callers' specialisations (ADR 0044), so it is exported with
    // its definition too, and proved once in its module (#1411).
    bool takesFunction = false;
    for (const Node *a = &type; a->kind == NodeKind::ArrowType;
         a = a->kids[1].get()) {
      const Node &d = *a->kids[0];
      takesFunction =
          takesFunction ||
          (d.kids.size() > 1 && d.kids[1]->kind == NodeKind::ArrowType &&
           !sema::hasModifier(d.kids[0]->text, "borrowed"));
    }
    if (takesFunction && !isGenericSig(type))
      if (auto h = hofs_.find(r.text); h != hofs_.end()) {
        bool found = false;
        for (const sema::FuncSig &f : h->second)
          if (!found && !f.isGeneric() && sameSignature(r, *f.item)) {
            found = true;
            exportedGenerics_.insert(cat(f.name, "#proof"));
          }
        if (!found)
          diags_.error(r.loc, cat(unmet, "no function '", r.text,
                                  "' with exactly this signature; a "
                                  "function that takes a function is "
                                  "exported with its definition, so its "
                                  "interface entry repeats its parameters "
                                  "and result"));
        if (std::optional<std::string> name = privateType(type, shown))
          diags_.error(r.loc, cat("'", r.text,
                                  "' is exported, but its type "
                                  "names '",
                                  *name,
                                  "', which no "
                                  "interface of '",
                                  header.text, "' lists"));
        continue;
      }
    // A generic function is exported with its definition, which
    // importers instantiate, so the interface repeats its signature and
    // contract exactly.
    if (isGenericSig(type)) {
      if (std::optional<std::string> name = privateType(type, shown))
        diags_.error(r.loc, cat("'", r.text,
                                "' is exported, but its type "
                                "names '",
                                *name,
                                "', which no "
                                "interface of '",
                                header.text, "' lists"));
      bool found = false;
      for (const std::string &symbol : overloads_[r.text])
        if (!found && sigs_.at(symbol).isGeneric() &&
            sameSignature(r, *sigs_.at(symbol).item)) {
          found = true;
          listsWait(r, *sigs_.at(symbol).item);
          exportedGenerics_.insert(symbol);
          if (!r.kids[2]->kids.empty())
            genericInterfaceChecks_.emplace_back(&r, key, symbol);
        }
      if (auto h = hofs_.find(r.text); h != hofs_.end())
        for (const sema::FuncSig &f : h->second)
          if (f.isGeneric() && sameSignature(r, *f.item)) {
            found = true;
            exportedGenerics_.insert(cat(f.name, "#proof"));
          }
      if (!found)
        diags_.error(r.loc, cat(unmet, "no generic function '", r.text,
                                "' with exactly this signature; a generic "
                                "function is exported with its definition, "
                                "so its interface entry repeats its "
                                "parameters and result"));
      continue;
    }
    if (type.kind == NodeKind::TypeKind) {
      if (!types_.named(r.text) && !typeItem(r.text))
        diags_.error(r.loc, cat(unmet, "no type '", r.text, "'"));
      continue;
    }
    if (auto c = consts_.find(r.text); c != consts_.end()) {
      if (types_.resolve(type) != Type(c->second.type))
        diags_.error(r.loc, cat(unmet, "'", r.text, "' has type ",
                                typeName(c->second.type)));
      if (!sigs_.count(r.text) || types_.resolve(type) != Type(c->second.type))
        continue;
    }
    if (syntax::listsState(r)) {
      checkListedState(r, unmet);
      continue;
    }
    if (r.kids[1]->kind == NodeKind::Attrs)
      for (const NodePtr &a : r.kids[1]->kids)
        if (a->kind == NodeKind::Attribute && a->text == "changes")
          checkChanges(*a, /*entry=*/true);
    if (auto e = embeds_.find(r.text); e != embeds_.end()) {
      if (!syntax::findSigEmbedAttr(r)) {
        diags_.error(r.loc,
                     cat(unmet, "'", r.text,
                         "' is an @embed binding; mark it '@embed' in the "
                         "interface as 'let ",
                         r.text, " : [u8] @embed'"));
        continue;
      }
      if (types_.resolve(type) != Type(e->second.type))
        diags_.error(r.loc, cat(unmet, "'", r.text, "' has type ",
                                typeName(e->second.type)));
      const std::string &mods = r.kids[0]->kids[0]->text;
      if (sema::hasModifier(mods, "mutable"))
        diags_.error(r.loc,
                     cat(unmet, "an @embed binding is always 'fixed'; remove "
                                "'mutable'"));
      if (!r.kids[2]->kids.empty())
        diags_.error(r.loc,
                     cat(unmet, "an @embed binding cannot have contracts"));
      continue;
    }
    if (syntax::findSigEmbedAttr(r)) {
      diags_.error(r.loc,
                   cat(unmet, "'", r.text, "' is not an @embed binding"));
      continue;
    }
    // `: borrowed(m) view` is the type the body builds, which an
    // importer, seeing no body, cannot form (ADR 0105, section 5),
    // unless the entry is `@inline`, which exports the body too.
    if (!syntax::sigInline(r) &&
        llvm::any_of(overloads_[r.text], [&](const std::string &s) {
          auto f = sigs_.find(s);
          return f != sigs_.end() && f->second.viewResult;
        })) {
      diags_.error(r.loc, viewResultUnseen(r.text));
      continue;
    }
    // `@inline`: the definition is exported with the interface, and an
    // importer expands the view it returns from it, so there is no type
    // to meet and no link symbol (ADR 0105, views as boxes).
    if (syntax::sigInline(r)) {
      bool views = llvm::any_of(overloads_[r.text], [&](const std::string &s) {
        auto f = sigs_.find(s);
        return f != sigs_.end() && f->second.viewResult;
      });
      if (!views)
        diags_.error(r.loc, cat(unmet, "'", r.text,
                                "' is @inline, which exports a function "
                                "returning a view with its definition; "
                                "its result is not written "
                                "': borrowed(m) view'"));
      else if (!r.kids[2]->kids.empty())
        diags_.error(r.loc, cat(unmet, "'", r.text,
                                "' is @inline, so its importers see its "
                                "definition's contract; write none here"));
      continue;
    }
    if (std::optional<std::string> name = privateType(type, shown))
      diags_.error(r.loc, cat("'", r.text,
                              "' is exported, but its type "
                              "names '",
                              *name,
                              "', which no interface "
                              "of '",
                              header.text, "' lists"));
    std::string symbol;
    if (std::optional<std::string> why =
            sigValUnmet(r, key, {}, nullptr, &symbol, /*strict=*/true)) {
      diags_.error(r.loc, unmet + *why);
      continue;
    }
    // `let lemma f : ...`: proved here, and a fact to importers, who call
    // it as one: its precondition a goal, its postcondition assumed. It
    // has no code, so no link symbol (#305).
    if (r.flags == "lemma" || hasFlag(*sigs_.at(symbol).item, "lemma")) {
      if (r.flags != "lemma" || !hasFlag(*sigs_.at(symbol).item, "lemma"))
        diags_.error(
            r.loc,
            cat(unmet, "'", r.text, "' is ",
                (r.flags == "lemma"
                     ? "listed as a lemma but defined as a function"
                     : "a lemma, so the interface lists it as 'let lemma'")));
      continue;
    }
    // `let n : u32 = 4096`: importers get the value from the interface,
    // so it must be the definition's.
    if (r.kids.size() > 3) {
      const Node &own = *sigs_.at(symbol).item;
      if (!own.kids[0]->kids.empty() || own.kids.size() < 4 ||
          !sameTree(*own.kids[3], *r.kids[3]))
        diags_.error(r.loc, cat(unmet, "'", r.text,
                                "' is defined "
                                "differently; an interface that shows a "
                                "value with '=' must show its definition "
                                "exactly"));
    }
    if (sigs_.at(symbol).isGeneric() || !sigs_.at(symbol).typeArgs.empty())
      continue;
    // A generator is exported with its definition: an importer lays out
    // the frame itself, so there is no link symbol.
    if (generatorOf(*sigs_.at(symbol).item)) {
      if (hasAbiC(iface))
        diags_.error(r.loc, cat("'", r.text,
                                "' is a generator, whose frame C has no type "
                                "for; export a function that walks it"));
      continue;
    }
    // `@frame(n)` in the entry is what importers prove with, so the
    // definition promises as much, which the object check holds it to.
    if (std::optional<uint64_t> said = entryFrame(r)) {
      std::optional<uint64_t> own = framePromise(sigs_.at(symbol));
      if (!own || *own > *said) {
        diags_.error(r.loc,
                     cat(unmet, "the entry of '", r.text, "' promises '@frame(",
                         std::to_string(*said), ")', and its definition ",
                         own ? cat("only '@frame(", std::to_string(*own), ")'")
                             : std::string("promises nothing"),
                         "; write '@frame(", std::to_string(*said),
                         ")' after the definition's result type"));
        continue;
      }
    }
    if (!listsWait(r, *sigs_.at(symbol).item))
      continue;
    // A function in a C interface keeps its C name.
    exports_.emplace(symbol, header.text);
    entries_.emplace(symbol, &r);
    if (hasAbiC(iface))
      abiC_.insert(symbol);
  }
}

// An interface entry `let s : fixed t` lists a state of the module (ADR 0144,
// section 2).
void Gen::checkListedState(const Node &entry, const std::string &unmet) {
  const sema::ModuleState *ms = options_.moduleState;
  auto found = ms ? ms->states.find(entry.text) : decltype(ms->states.end())();
  if (!ms || found == ms->states.end() || found->second->foreign) {
    diags_.error(entry.loc, cat(unmet, "no state '", entry.text,
                                "'; the module defines one as 'let ",
                                entry.text, " : mutable t = e'"));
    return;
  }
  const sema::StateDecl &d = *found->second;
  if (d.locked || d.perThread) {
    diags_.error(entry.loc,
                 cat("'", entry.text, "' is ",
                     (d.locked ? "@locked, so another thread may change it "
                                 "between any two calls"
                               : "@per_thread, so it is not one state"),
                     ", and an interface cannot list it"));
    return;
  }
  Type own = stateType(d);
  Type said = types_.resolve(*entry.kids[0]->kids[1]);
  if (own && said && mlir::cast<ArrayType>(own).getElementType() != said)
    diags_.error(entry.loc,
                 cat(unmet, "'", entry.text, "' has type ",
                     typeName(mlir::cast<ArrayType>(own).getElementType())));
}

// Whether what `@changes(...)` names are states: of this module or of one it
// imports, and in an interface's `entry` those that an interface lists.
bool Gen::checkChanges(const Node &mark, bool entry) {
  const sema::ModuleState *ms = options_.moduleState;
  for (const syntax::NodePtr &a : mark.kids) {
    if (a->kind == NodeKind::StringLit)
      continue;
    const sema::StateDecl *d = nullptr;
    if (ms && a->kind == NodeKind::Name)
      if (auto s = ms->states.find(a->text); s != ms->states.end())
        d = s->second;
    if (d && (!entry || d->listed || d->foreign))
      continue;
    // What another module's entry says of a third one's, which this program
    // may not import.
    if (!d && a->kind == NodeKind::Name && a->text.contains('.'))
      continue;
    std::string name = a->kind == NodeKind::Name ? a->text : "this";
    diags_.error(a->loc,
                 d ? cat("'", name,
                         "' is a state that no interface lists, so importers "
                         "do not know it: add 'let ",
                         name, " : fixed ...', or leave it out of '@changes'")
                   : cat("'@changes' names states, and parts of 'inout' "
                         "parameters as 'd.depth', and ",
                         (name == "this" ? name : cat("'", name, "'")),
                         " is not one"));
    return false;
  }
  return true;
}

// A generic is exported with its definition, and importers instantiate
// the definition with its own contract, but the interface's contract
// must still follow from it: otherwise the interface promises what the
// module never proved (#725). The check is a generic of its own, with
// the definition's parameters, proved once over its type parameters as
// any generic is: a lemma whose precondition is the interface's, which
// asserts the definition's preconditions and ensures the interface's
// postconditions of a call; or, when the interface bounds a cost or the
// function writes a parameter, a function with the interface's contract
// whose body is the call (as queueContractCall makes for a monomorphic
// function). A check that cannot be proved over its type parameters is
// an error, since nothing would prove it at all.
// Whether a definition's contract `def` is the interface's `req`
// exactly. A definition's `with` reveals are how it is proved, not part
// of its contract, and an interface cannot state them; nor can it state
// where a generator's new frame is, which piac says of each.
bool Gen::sameContract(const Node &def, const Node &req) {
  auto clauses = [](const Node &cs) {
    std::vector<const Node *> out;
    for (const syntax::NodePtr &c : cs.kids)
      if (c->kind != NodeKind::Reveal && c->kind != NodeKind::Comment &&
          c->flags != irgen::kFrameFunction)
        out.push_back(c.get());
    return out;
  };
  std::vector<const Node *> mine = clauses(def), theirs = clauses(req);
  return mine.size() == theirs.size() &&
         llvm::all_of(llvm::seq<size_t>(0, mine.size()),
                      [&](size_t i) { return sameTree(*mine[i], *theirs[i]); });
}

void Gen::checkGenericInterface(const Node &req, const std::string &key,
                                const sema::FuncSig &generic) {
  const Node &def = *generic.item;
  syntax::SourceLoc at = req.loc;
  // The states that the entry names. The definition, a wrapper that binds the
  // states it uses, names each as the value in its buffer.
  std::set<std::string> states;
  auto entry = syntax::clone(*req.kids[2]);
  if (const sema::ModuleState *ms = options_.moduleState) {
    syntax::preorder(*entry, [&](const Node &n) {
      if (n.kind == NodeKind::Name && ms->states.contains(n.text))
        states.insert(n.text);
      return true;
    });
    for (const std::string &s : states)
      sema::stateToValue(entry, s);
  }
  // The definition's own contract is what importers get with its body,
  // so an interface that states it exactly has nothing to prove; nor
  // has one whose contract the definition took (ADR 0077, #1197).
  if (def.kids[2]->flags == "inherited" || sameContract(*def.kids[2], *entry))
    return;
  auto unproved = [&](const std::string &why) {
    diags_.error(at, cat("the interface's contract of '", req.text,
                         "' is not its definition's, and cannot be proved "
                         "from it over its type parameters, since ",
                         why,
                         "; state the definition's contract in the "
                         "interface exactly"));
  };
  if (!generic.valueParams.empty()) {
    unproved("it has a value parameter");
    return;
  }
  std::string what = overloadSet(req.text).size() > 1 ? generic.name : req.text;
  std::string symbol = cat(key, ".", what, ".contract");
  if (sigs_.count(symbol))
    return;
  auto call = syntax::makeNode(NodeKind::Apply, at);
  call->add(syntax::makeNode(NodeKind::Name, at, req.text));
  for (const syntax::NodePtr &p : def.kids[0]->kids)
    if (p->kind == NodeKind::Param && !sema::isTypeParam(*p))
      call->add(syntax::makeNode(NodeKind::Name, at, p->text));
  bool costs = llvm::any_of(req.kids[2]->kids,
                            [](const NodePtr &c) {
                              return c->kind == NodeKind::Costs ||
                                     c->kind == NodeKind::Tells;
                            }) ||
               !lentClauses(&req).empty() || shownByCall(def);
  // Only the function's own call changes a state between the entry's
  // preconditions and its postconditions, so the check is the wrapper with the
  // entry's contract.
  const std::string enters = "state_entry:";
  const bool wraps = def.flags.find(enters) != std::string::npos;
  costs = costs || wraps || !states.empty();
  bool lemma =
      !costs && !writesParam(*req.kids[0]->kids[1]) && !generatorOf(def);
  auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
  if (lemma)
    item->flags = "lemma";
  item->add(syntax::clone(*def.kids[0]));
  if (lemma) {
    Node *ret = item->add(syntax::makeNode(NodeKind::RetAnnot, at));
    Node *annot = ret->add(syntax::makeNode(NodeKind::Annot, at));
    annot->add(syntax::makeNode(NodeKind::Modifiers, at));
    annot->add(syntax::makeNode(NodeKind::TypeName, at, "unit"));
    annot->add(syntax::makeNode(NodeKind::None, at));
    ret->add(syntax::makeNode(NodeKind::Attrs, at));
  } else {
    item->add(syntax::clone(*def.kids[1]));
  }
  if (wraps || !states.empty()) {
    size_t flag = def.flags.find(enters);
    std::string bound =
        wraps ? def.flags.substr(flag, def.flags.find(' ', flag) - flag)
              : enters;
    llvm::SmallVector<llvm::StringRef> have;
    llvm::StringRef(bound).substr(enters.size()).split(have, ',', -1, false);
    std::string more;
    for (const std::string &s : states)
      if (!llvm::is_contained(have, s))
        more += cat(have.empty() && more.empty() ? "" : ",", s);
    item->flags = bound + more;
  }
  auto contracts = syntax::makeNode(NodeKind::Contracts, at);
  for (const syntax::NodePtr &c : entry->kids) {
    NodePtr copy = syntax::clone(*c);
    renameNames(*copy, {},
                lemma && c->kind == NodeKind::Ensures ? call.get() : nullptr);
    contracts->add(std::move(copy));
  }
  item->add(std::move(contracts));
  // A call proves the definition's preconditions where it is made; the
  // lemma, which has none, asserts them instead.
  NodePtr body = lemma   ? syntax::makeNode(NodeKind::Unit, at)
                 : wraps ? syntax::clone(*def.kids[3])
                         : syntax::clone(*call);
  if (lemma)
    for (size_t i = def.kids[2]->kids.size(); i-- > 0;) {
      const Node &c = *def.kids[2]->kids[i];
      if (c.kind != NodeKind::Requires)
        continue;
      auto seq = syntax::makeNode(NodeKind::Sequence, at);
      Node *a = seq->add(syntax::makeNode(NodeKind::Assert, c.loc));
      a->add(syntax::clone(*c.kids[0]));
      seq->add(std::move(body));
      body = std::move(seq);
    }
  item->add(std::move(body));
  // Its proof over sorts is `definition of <symbol>`, and says the same.
  std::string claim =
      cat("the interface '", llvm::StringRef(key).rsplit('.').second.str(),
          "' gives the precondition of '", req.text, "'");
  assertClaims_.emplace(symbol, claim);
  assertClaims_.emplace(cat("definition of ", symbol), claim);
  sema::FuncSig sig;
  sig.name = symbol;
  sig.item = item.get();
  for (const NodePtr &q : item->kids[0]->kids)
    if (sema::isTypeParam(*q))
      sig.typeParams.push_back(q->text);
  synthesized_.push_back(std::move(item));
  sigs_.emplace(symbol, std::move(sig));
  size_t errors = diags_.count(), notes = notParametric_.size();
  checkDefinition(symbol);
  if (diags_.count() > errors) {
    std::string why = diags_.errors()[errors].message;
    diags_.truncate(errors);
    notParametric_.resize(notes);
    unproved(cat("the check cannot be made: ", why));
    return;
  }
  if (notParametric_.size() > notes ||
      !module_.lookupSymbol<mlir::func::FuncOp>(
          cat("definition of ", symbol))) {
    std::string why = notParametric_.size() > notes ? notParametric_[notes].why
                                                    : "it is not parametric";
    notParametric_.resize(notes);
    unproved(why);
  }
}

// Whether a signature's type takes a type parameter, `(t : type) -> ...`, a
// value parameter, `(v : row n) -> ...`, or a literal, which its function is
// made for as a generic is for a type.
bool Gen::isGenericSig(const Node &type) {
  for (const Node *cur = &type; cur->kind == NodeKind::ArrowType;
       cur = cur->kids[1].get())
    if (cur->kids[0]->kids.size() > 1 &&
        (cur->kids[0]->kids[1]->kind == NodeKind::TypeKind ||
         sema::isLiteral(*cur->kids[0]->kids[1], types_)))
      return true;
  return sema::takesValueParams(type, types_);
}

// An importer reads only the interface, so its entry says who suspends. What
// the names alone decide, expandWaits has checked.
bool Gen::listsWait(const Node &r, const Node &def) {
  const bool says = listsSuspends(r), does = hasFlag(def, kSuspends);
  if (llvm::none_of(overloads_[r.text], [&](const std::string &s) {
        return hasFlag(*sigs_.at(s).item, kSuspends) != does;
      }))
    return true;
  if (says && !does)
    diags_.error(r.loc, cat("'", r.text,
                            "' is listed '@suspends', and its definition "
                            "never waits"));
  if (!says && does)
    diags_.error(r.loc, cat("'", r.text,
                            "' may suspend, which each caller must know; say "
                            "'@suspends' after its type"));
  return says == does;
}

// Whether `let f : (a : t) -> r` in a sig has exactly the parameters
// and result of the definition `let f (a : t) : r = ...`.
bool Gen::sameSignature(const Node &sigVal, const Node &def) {
  const Node *cur = sigVal.kids[0]->kids[1].get();
  const Node &params = *def.kids[0];
  auto none = [](const Node *n) { return !n || n->kind == NodeKind::None; };
  for (const syntax::NodePtr &p : params.kids) {
    if (p->kind != NodeKind::Param || cur->kind != NodeKind::ArrowType ||
        p->kids.empty())
      return false;
    const Node &dom = *cur->kids[0];
    const Node &annot = *p->kids[0];
    // A spec parameter is erased at the call, so both must agree on it
    // (ADR 0058).
    if ((dom.flags == "spec") != (p->flags == "spec"))
      return false;
    // So must they on `@keeps`, which callers rely on (ADR 0103).
    if (llvm::StringRef(dom.flags).starts_with("keeps") !=
        llvm::StringRef(p->flags).starts_with("keeps"))
      return false;
    if (dom.text != p->text || dom.kids.size() < 2 || annot.kids.size() < 2 ||
        !sameTree(*dom.kids[0], *annot.kids[0]) ||
        !sameTree(*dom.kids[1], *annot.kids[1]))
      return false;
    const Node *w1 = dom.kids.size() > 2 ? dom.kids[2].get() : nullptr;
    const Node *w2 = annot.kids.size() > 2 ? annot.kids[2].get() : nullptr;
    if (none(w1) != none(w2) || (!none(w1) && !sameTree(*w1, *w2)))
      return false;
    cur = cur->kids[1].get();
  }
  if (cur->kind == NodeKind::ArrowType)
    return false;
  const Node &ret = *def.kids[1];
  if (ret.kind != NodeKind::RetAnnot || ret.kids.empty() ||
      ret.kids[0]->kids.size() < 2)
    return false;
  // `-> borrowed(m) t`: a lent result keeps its modifiers, which say
  // what callers' loans come from (ADR 0103).
  if (cur->kind == NodeKind::Annot && cur->kids.size() >= 2)
    return sameTree(*cur->kids[0], *ret.kids[0]->kids[0]) &&
           sameTree(*cur->kids[1], *ret.kids[0]->kids[1]);
  if (!sameTree(*ret.kids[0]->kids[1], *cur))
    return false;
  // Importers get the definition's contract with its body, so the
  // interface's copy is documentation; the artifact holds the real one.
  return true;
}

bool Gen::hasEnsures(const Node &sigVal) {
  for (const syntax::NodePtr &c : sigVal.kids[2]->kids)
    if (c->kind == NodeKind::Ensures)
      return true;
  return false;
}

// Whether a function type has an `out`, `inout` or `mutable` parameter.
bool Gen::writesParam(const Node &type) {
  for (const Node *cur = &type; cur->kind == NodeKind::ArrowType;
       cur = cur->kids[1].get()) {
    const std::string &mods = cur->kids[0]->kids[0]->text;
    if (sema::hasModifier(mods, "out") || sema::hasModifier(mods, "inout") ||
        sema::hasModifier(mods, "mutable"))
      return true;
  }
  return false;
}

} // namespace pia::irgen
