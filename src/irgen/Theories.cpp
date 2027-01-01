#include "irgen/Theories.h"

#include <functional>
#include <map>
#include <set>
#include <string>
#include <vector>

#include "sema/Sema.h"
#include "support/Cat.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringRef.h"

namespace pia::irgen {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

namespace {

struct Theory {
  std::string name;
  std::set<std::string> members;
  const char *kind = "theory";  // or "model", for messages
  std::set<std::string> sorts, abstracts;  // a theory's
  std::set<std::string> constants; // the abstracts that take no parameters
  std::set<std::string> guarded;   // the abstracts with a `requires`
  std::vector<NodePtr> axioms;  // qualified copies, for the model check
  // A theory over types (#1404): its parameters, `(k : type) (v : type)`,
  // which every member takes first, and their names.
  NodePtr typeParams;
  std::vector<std::string> paramNames;
};

std::string shadowMessage(const std::string &name, const std::string &what) {
  return cat("'", name, "' shadows ", what,
             "; Pia does not allow shadowing (ADR 0022), so rename it to ",
             name, "'");
}

// `let spec f : (a : t) -> (b : u) -> r` as `let spec f (a : t) (b : u) : r`.
bool unfoldArrow(Node &item, syntax::Diagnostics &diags) {
  Node &ret = *item.kids[1];
  if (ret.kind != NodeKind::RetAnnot || ret.kids.empty() ||
      ret.kids[0]->kind != NodeKind::Annot) {
    diags.error(item.loc, cat("the abstract spec function '", item.text,
                              "' needs a type, as in 'let spec ", item.text,
                              " : (x : t) -> r'"));
    return false;
  }
  Node &annot = *ret.kids[0];
  NodePtr type = std::move(annot.kids[1]);
  Node &params = *item.kids[0];
  while (type->kind == NodeKind::ArrowType) {
    Node &dom = *type->kids[0];
    if (dom.text.empty()) {
      diags.error(dom.loc, "an abstract spec function names its parameters, "
                           "as in '(x : t) -> r'");
      return false;
    }
    auto param = syntax::makeNode(NodeKind::Param, dom.loc, dom.text);
    auto pa = syntax::makeNode(NodeKind::Annot, dom.loc);
    for (NodePtr &k : dom.kids) pa->add(std::move(k));
    param->add(std::move(pa));
    params.add(std::move(param));
    NodePtr rest = std::move(type->kids[1]);
    type = std::move(rest);
  }
  annot.kids[1] = std::move(type);
  return true;
}

// The clauses an abstract function may have. Its `requires` is the guard of
// a step (ADR 0144, section 1): a goal wherever the step is taken. It has no
// body to prove any other clause of, so one would say something that piac
// never checks (#2205). An axiom says it, and the model proves the axiom.
// Returns whether it has a guard.
bool checkClauses(const Node &item, syntax::Diagnostics &diags) {
  const std::string start =
      cat("the abstract spec function '", item.text, "' cannot take ");
  bool guarded = false;
  for (const NodePtr &c : item.kids[2]->kids) {
    if (c->kind == NodeKind::Requires)
      guarded = true;
    else if (c->kind == NodeKind::Ensures)
      diags.error(c->loc, cat(start, "'ensures', which nothing would check: "
                                     "state it as an axiom, 'let axiom name "
                                     "params ensures ...', which the model "
                                     "proves"));
    else
      diags.error(c->loc,
                  cat(start, "a contract clause but 'requires', since it has "
                             "no body"));
  }
  return guarded;
}

// Whether `n` applies one of `fns`.
bool names(const Node &n, const std::set<std::string> &fns) {
  if (n.kind == NodeKind::Name && fns.contains(n.text))
    return true;
  return llvm::any_of(n.kids, [&](const NodePtr &k) { return names(*k, fns); });
}

// Names the theory's members by their qualified names inside its items,
// and reports a parameter or binder that would shadow one.
void qualify(Node &n, const Theory &t, syntax::Diagnostics &diags) {
  bool binds = n.kind == NodeKind::Param || n.kind == NodeKind::Binder ||
               n.kind == NodeKind::RangeBinder || n.kind == NodeKind::LetIn;
  if (binds && t.members.count(n.text))
    diags.error(n.loc,
                shadowMessage(n.text, cat("'", t.name, ".", n.text, "' in the ",
                                          t.kind, " '", t.name, "'")));
  // A name a quote left free is marked `toplevel`; inside a theory a
  // generator built, it still means the theory's member (ADR 0036).
  if ((n.kind == NodeKind::Name &&
       (n.flags.empty() || n.flags == "toplevel")) ||
      n.kind == NodeKind::TypeName)
    if (t.members.count(n.text)) {
      n.text = cat(t.name, ".", n.text);
      n.flags.clear();
    }
  for (NodePtr &k : n.kids) qualify(*k, t, diags);
}

// `T.x` outside or inside a theory: a Field of the theory's name, or a
// concrete generated instance `M.gen<args>.x` (ADR 0088, section 3).
void resolveQualified(Node &n, const std::map<std::string, Theory> &theories,
                      const std::string &moduleName,
                      syntax::Diagnostics &diags) {
  auto lookupInstance = [&](const std::string &gen,
                            const std::string &args) -> const Theory * {
    std::string direct = cat(gen, "<", args, ">");
    if (auto it = theories.find(direct); it != theories.end())
      return &it->second;
    if (gen.find('.') == std::string::npos && !moduleName.empty()) {
      auto it = theories.find(cat(moduleName, ".", direct));
      if (it != theories.end())
        return &it->second;
    }
    return nullptr;
  };
  auto simpleArgs = [](const Node &parent, size_t start,
                       std::string &out) -> bool {
    out.clear();
    for (size_t i = start; i < parent.kids.size(); ++i) {
      const Node &a = *parent.kids[i];
      if (a.kind != NodeKind::Name && a.kind != NodeKind::TypeName &&
          a.kind != NodeKind::IntLit && a.kind != NodeKind::FloatLit &&
          a.kind != NodeKind::BoolLit && a.kind != NodeKind::StringLit)
        return false;
      out += (i > start ? ", " : "") + a.text;
    }
    return parent.kids.size() > start;
  };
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
  if (n.kind == NodeKind::Field && n.kids.size() == 1 &&
      n.kids[0]->kind == NodeKind::TypeInst) {
    std::string args;
    if (simpleArgs(*n.kids[0], 0, args))
      if (const Theory *t = lookupInstance(n.kids[0]->text, args)) {
        if (!t->members.count(n.text))
          diags.error(n.loc,
                      cat("the theory '", t->name, "' has no '", n.text, "'"));
        n.kind = NodeKind::TypeName;
        n.text = cat(t->name, ".", n.text);
        n.kids.clear();
        return;
      }
  }
  if (n.kind == NodeKind::Field && n.kids.size() == 1 &&
      n.kids[0]->kind == NodeKind::Instantiate && !n.kids[0]->kids.empty()) {
    std::string gen = dotted(*n.kids[0]->kids[0]);
    std::string args;
    if (!gen.empty() && simpleArgs(*n.kids[0], 1, args))
      if (const Theory *t = lookupInstance(gen, args)) {
        if (!t->members.count(n.text))
          diags.error(n.loc,
                      cat("the theory '", t->name, "' has no '", n.text, "'"));
        n.kind = NodeKind::Name;
        n.text = cat(t->name, ".", n.text);
        n.kids.clear();
        return;
      }
  }
  if (n.kind == NodeKind::Field && n.kids.size() == 1 &&
      n.kids[0]->kind == NodeKind::Name && n.kids[0]->flags.empty()) {
    auto it = theories.find(n.kids[0]->text);
    if (it != theories.end()) {
      if (!it->second.members.count(n.text))
        diags.error(n.loc,
                    cat("the theory '", it->first, "' has no '", n.text, "'"));
      n.kind = NodeKind::Name;
      n.text = cat(it->second.name, ".", n.text); // an alias's target
      n.kids.clear();
      return;
    }
  }
  if (n.kind == NodeKind::TypeName) {
    size_t dot = n.text.find('.');
    if (dot != std::string::npos) {
      auto it = theories.find(n.text.substr(0, dot));
      std::string member = n.text.substr(dot + 1);
      if (it != theories.end() && !it->second.members.count(member))
        diags.error(n.loc,
                    cat("the theory '", it->first, "' has no '", member, "'"));
      else if (it != theories.end())
        n.text = cat(it->second.name, ".", member); // an alias's target
    }
  }
  for (NodePtr &k : n.kids)
    resolveQualified(*k, theories, moduleName, diags);
}

bool hasFlag(const Node &item, const std::string &flag) {
  size_t pos = 0;
  const std::string &f = item.flags;
  while (pos <= f.size()) {
    size_t end = f.find(' ', pos);
    if (end == std::string::npos) end = f.size();
    if (f.compare(pos, end - pos, flag) == 0) return true;
    pos = end + 1;
  }
  return false;
}

}  // namespace

bool hasTheories(const Node &program) {
  for (const NodePtr &item : program.kids)
    if (item->kind == NodeKind::Theory || item->kind == NodeKind::FileAttr ||
        item->kind == NodeKind::Model)
      return true;
  return false;
}

bool hasReferenceModel(const Node &program) {
  return llvm::any_of(program.kids, [](const NodePtr &item) {
    return item->kind == NodeKind::Model && hasFlag(*item, "reference");
  });
}

bool isTrustedFile(const Node &program) {
  for (const NodePtr &item : program.kids) {
    if (item->kind == NodeKind::ModuleHeader && !item->kids.empty())
      for (const NodePtr &a : item->kids[0]->kids)
        if (a->text == "trusted") return true;
    if (item->kind == NodeKind::FileAttr && item->text == "trusted")
      return true;
  }
  return false;
}

namespace {

// `let s = type <t>`, the type item a sort becomes; `#sort` for a new
// uninterpreted one.
NodePtr sortItem(Node &sort, const std::string &name, bool abstract) {
  auto ti = syntax::makeNode(NodeKind::LetItem, sort.loc, name);
  ti->flags = abstract ? "sort" : "";
  ti->add(syntax::makeNode(NodeKind::Params, sort.loc));
  ti->add(syntax::makeNode(NodeKind::None, sort.loc));
  ti->add(syntax::makeNode(NodeKind::Contracts, sort.loc));
  auto tv = syntax::makeNode(NodeKind::TypeValue, sort.loc);
  if (!sort.kids.empty())
    tv->add(std::move(sort.kids[0]));
  else
    tv->add(syntax::makeNode(NodeKind::TypeName, sort.loc, "#sort"));
  tv->add(syntax::makeNode(NodeKind::Attrs, sort.loc));
  ti->add(std::move(tv));
  return ti;
}

// Whether a model is foreign: a spec function of it is `extern "symbol"`,
// written in another language (ADR 0093, section 2; ADR 0102, section 6).
bool isForeignModel(const Node &model) {
  for (size_t i = 1; i < model.kids.size(); ++i) {
    const Node &m = *model.kids[i];
    if (m.kind != NodeKind::LetItem || m.kids.size() < 4)
      continue;
    const Node &body = *m.kids[3];
    if (body.kind == NodeKind::Apply && !body.kids.empty() &&
        body.kids[0]->kind == NodeKind::Name && body.kids[0]->text == "extern")
      return true;
  }
  return false;
}

// `: unit` with no attributes, the result of a lemma piac writes.
NodePtr unitResult(syntax::SourceLoc at) {
  auto ret = syntax::makeNode(NodeKind::RetAnnot, at);
  auto annot = syntax::makeNode(NodeKind::Annot, at);
  annot->add(syntax::makeNode(NodeKind::Modifiers, at));
  annot->add(syntax::makeNode(NodeKind::TypeName, at, "unit"));
  annot->add(syntax::makeNode(NodeKind::None, at));
  ret->add(std::move(annot));
  ret->add(syntax::makeNode(NodeKind::Attrs, at));
  return ret;
}

// `x : t` as an annotation with no modifiers.
NodePtr typeAnnot(syntax::SourceLoc at, const std::string &type) {
  auto annot = syntax::makeNode(NodeKind::Annot, at);
  annot->add(syntax::makeNode(NodeKind::Modifiers, at));
  annot->add(syntax::makeNode(NodeKind::TypeName, at, type));
  annot->add(syntax::makeNode(NodeKind::None, at));
  return annot;
}

// Whether a sort's type has a value whatever else the program says, so
// the model check asks nothing of it (ADR 0102, section 1): a builtin
// scalar, a range with literal bounds (piac rejects an empty one), or a
// buffer, which may be empty. A named type, a record or a variant may
// carry a refinement or an invariant that no value meets, so it is asked.
bool inhabitedByConstruction(const Node &type) {
  switch (type.kind) {
  case NodeKind::TypeName:
    return sema::isBuiltinTypeName(type.text);
  case NodeKind::RangeType:
    return type.kids.size() == 2 && type.kids[0]->kind == NodeKind::IntLit &&
           type.kids[1]->kind == NodeKind::IntLit;
  case NodeKind::SliceType:
    return true;
  default:
    return false;
  }
}

// What an axiom requires, as Pia writes it, or "" when it requires nothing
// or only denies: `requires p ensures false` says that p never holds, so a
// model that meets it has no values where it applies.
std::string requirementOf(const Node &axiom) {
  std::string out;
  bool denies = false;
  for (const NodePtr &c : axiom.kids[2]->kids) {
    const Node &p = *c->kids[0];
    if (c->kind == NodeKind::Requires)
      out += cat(out.empty() ? "" : " && ", syntax::show(p));
    else if (c->kind == NodeKind::Ensures)
      denies |= p.kind == NodeKind::BoolLit && p.text == "false";
  }
  return denies ? "" : out;
}

// An axiom, or its lemma in a model, as the lemma that it can apply (ADR
// 0102, section 2): its parameters and `requires`, and `ensures true`. The
// verifier shows the hypotheses satisfiable rather than the goal.
NodePtr appliesLemma(const Node &axiom, std::string name) {
  NodePtr lemma = syntax::clone(axiom);
  lemma->text = std::move(name);
  lemma->kids[1] = unitResult(axiom.loc);
  auto contracts = syntax::makeNode(NodeKind::Contracts, axiom.loc);
  for (NodePtr &c : lemma->kids[2]->kids)
    if (c->kind == NodeKind::Requires)
      contracts->add(std::move(c));
  auto ensures = syntax::makeNode(NodeKind::Ensures, axiom.loc);
  ensures->add(syntax::makeNode(NodeKind::BoolLit, axiom.loc, "true"));
  contracts->add(std::move(ensures));
  lemma->kids[2] = std::move(contracts);
  lemma->kids[3] = syntax::makeNode(NodeKind::Unit, axiom.loc);
  return lemma;
}

// In an axiom of T, each sort and abstract function of T as the model's.
void substitute(Node &n, const Theory &t, const std::string &model) {
  if ((n.kind == NodeKind::TypeName && t.sorts.count(n.text)) ||
      (n.kind == NodeKind::Name && n.flags.empty() && t.abstracts.count(n.text)))
    n.text = model + n.text.substr(t.name.size());
  for (NodePtr &k : n.kids) substitute(*k, t, model);
}

// Makes the whole program use the model in place of the theory, for a module
// that is run (TheoryInfo::runsModels). An axiom's call is one of the lemma
// that the model meets it. The theory's own lemmas and spec functions with a
// body stay, over the model.
void runModel(syntax::Node &program, const Theory &t,
              const std::string &model) {
  std::set<std::string> axioms;
  for (const NodePtr &a : t.axioms)
    axioms.insert(a->text);
  auto &items = program.kids;
  items.erase(std::remove_if(items.begin(), items.end(),
                             [&](const NodePtr &item) {
                               return item->kind == NodeKind::LetItem &&
                                      (t.sorts.count(item->text) ||
                                       t.abstracts.count(item->text) ||
                                       axioms.count(item->text));
                             }),
              items.end());
  std::function<void(Node &)> lemmas = [&](Node &n) {
    if (n.kind == NodeKind::Name && n.flags.empty() && axioms.count(n.text))
      n.text = model + n.text.substr(t.name.size());
    for (NodePtr &k : n.kids)
      lemmas(*k);
  };
  for (NodePtr &item : items) {
    substitute(*item, t, model);
    lemmas(*item);
  }
}

// `(k : type)` as the parameter of a generic type item, `let s = let (k :
// type) => type ...`.
NodePtr lambdaParam(const Node &param) {
  auto lp = syntax::makeNode(NodeKind::LParam, param.loc);
  lp->add(syntax::makeNode(NodeKind::PVar, param.loc, param.text));
  lp->add(syntax::clone(*param.kids[0]));
  return lp;
}

// A member of a theory over types (#1404) as generic in the theory's
// parameters: a sort becomes a generic type, `let T.s = let (k : type) =>
// type #sort`, and a function takes the parameters first.
void makeGeneric(Node &m, const Theory &t) {
  if (m.kind != NodeKind::LetItem || m.kids.size() < 4)
    return;
  if (m.kids[3]->kind == NodeKind::TypeValue) {
    auto lambda = syntax::makeNode(NodeKind::Lambda, m.loc);
    for (const NodePtr &p : t.typeParams->kids)
      lambda->add(lambdaParam(*p));
    lambda->add(std::move(m.kids[3]));
    m.kids[3] = std::move(lambda);
    return;
  }
  // A generic function names its result, so an axiom or lemma says
  // `: unit`.
  if (hasFlag(m, "axiom") || hasFlag(m, "lemma")) {
    Node &ret = *m.kids[1];
    if (ret.kind == NodeKind::None) {
      m.kids[1] = unitResult(m.loc);
    } else if (ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
               ret.kids[0]->kind == NodeKind::None) {
      // `@trigger(...)` with no type: the attributes stay.
      NodePtr unit = unitResult(m.loc);
      ret.kids[0] = std::move(unit->kids[0]);
    }
  }
  Node &params = *m.kids[0];
  std::vector<NodePtr> kids;
  for (const NodePtr &p : t.typeParams->kids)
    kids.push_back(syntax::clone(*p));
  for (NodePtr &p : params.kids)
    kids.push_back(std::move(p));
  params.kids = std::move(kids);
}

// Inside a theory over types, each of its sorts and functions applied to
// the theory's parameters: `T.s` as `T.s k`, and `T.f` as `T.f<k>`, which
// names the instance even where no argument says what k is, as for a
// constant such as `empty`.
void applyParams(NodePtr &n, const std::set<std::string> &types,
                 const std::set<std::string> &fns,
                 const std::vector<std::string> &params, bool applied = false) {
  bool head = n->kind == NodeKind::TypeApp || n->kind == NodeKind::Instantiate;
  for (size_t i = 0; i < n->kids.size(); ++i)
    applyParams(n->kids[i], types, fns, params, head && i == 0);
  if (applied)
    return;
  bool type = n->kind == NodeKind::TypeName && types.count(n->text);
  bool fn = n->kind == NodeKind::Name && n->flags.empty() && fns.count(n->text);
  if (!type && !fn)
    return;
  syntax::SourceLoc at = n->loc;
  auto app =
      syntax::makeNode(type ? NodeKind::TypeApp : NodeKind::Instantiate, at);
  app->add(std::move(n));
  for (const std::string &p : params)
    app->add(syntax::makeNode(NodeKind::TypeName, at, p));
  n = std::move(app);
}

}  // namespace

void flattenTheories(Node &program, syntax::Diagnostics &diags,
                     TheoryInfo *info) {
  bool trusted = isTrustedFile(program);
  std::set<std::string> topLevel;
  std::map<std::string, Theory> theories;
  for (const NodePtr &item : program.kids) {
    if (item->kind == NodeKind::FileAttr) {
      if (item->text != "trusted")
        diags.error(item->loc, cat("only '@trusted' can mark a whole file; "
                                   "@",
                                   item->text, " is not a file attribute"));
      continue;
    }
    if (item->kind == NodeKind::Theory && item->flags == "alias") continue;
    if (item->kind == NodeKind::Theory) {
      if (theories.count(item->text) || topLevel.count(item->text))
        diags.error(item->loc, cat("'", item->text, "' is already defined"));
      Theory t;
      t.name = item->text;
      for (const NodePtr &m : item->kids) {
        if (m->kind == NodeKind::Params)
          continue;
        if (!t.members.insert(m->text).second)
          diags.error(m->loc, cat("'", m->text,
                                  "' is already declared in the "
                                  "theory '",
                                  t.name, "'"));
      }
      theories[t.name] = std::move(t);
      continue;
    }
    if (!item->text.empty() && item->kind != NodeKind::Import)
      topLevel.insert(item->text);
  }
  // `let theory U = gen args` with the arguments of an earlier `let theory
  // T`: U is another name for T (ADR 0036, one theory per argument tuple).
  for (const NodePtr &item : program.kids)
    if (item->kind == NodeKind::Theory && item->flags == "alias") {
      auto target = theories.find(item->kids[0]->text);
      if (target == theories.end()) continue;
      if (theories.count(item->text) || topLevel.count(item->text)) {
        diags.error(item->loc, cat("'", item->text, "' is already defined"));
        continue;
      }
      Theory alias;
      alias.name = target->second.name;
      alias.members = target->second.members;
      theories[item->text] = std::move(alias);
    }
  // A theory with a model in this program is proved consistent by it, so
  // its axioms are not trusted (ADR 0036, "Modelled").
  std::set<std::string> modelled;
  // The model that says what a theory means, `@reference` (ADR 0102,
  // section 4): at most one for each theory.
  std::map<std::string, std::string> references;
  for (const NodePtr &item : program.kids) {
    if (item->kind != NodeKind::Model) continue;
    if (hasFlag(*item, "reference")) {
      auto [first, fresh] = references.emplace(item->kids[0]->text, item->text);
      if (!fresh)
        diags.error(item->loc,
                    cat("the theory '", item->kids[0]->text,
                        "' already has a reference model, '", first->second,
                        "', and a theory means one thing"));
      else if (info)
        info->references.push_back(
            {item->kids[0]->text, item->text, item->loc});
    }
    const std::string &theory = item->kids[0]->text;
    if (!theories.count(theory)) {
      diags.error(item->kids[0]->loc, cat("'", theory,
                                          "' is not a theory in "
                                          "this program"));
      continue;
    }
    modelled.insert(theory);
  }

  // A member's name is visible inside its theory, so it may not shadow a
  // name visible there: another item, a builtin or a builtin type.
  for (const NodePtr &item : program.kids) {
    if (item->kind != NodeKind::Theory || item->flags == "alias") continue;
    const Theory &t = theories.at(item->text);
    // The built-in `Target` (ADR 0049) is the compiler's, and a program
    // only ever names its members qualified, so a program's own
    // `page_size` does not clash with it.
    bool builtin = hasFlag(*item, "builtin");
    // An imported theory (ADR 0088) is named only qualified, as `M.T.x`,
    // and its exporter proved its model or trusted it.
    bool imported = hasFlag(*item, "imported");
    if (imported && info && hasFlag(*item, "proved"))
      info->importModelled.insert(t.name);
    if (imported && info && hasFlag(*item, "trusting"))
      info->trusting.emplace_back(t.name, item->loc);
    // A theory built by a metaprogram (ADR 0088) is named qualified, as
    // `T.x` or `M.gen<args>.x`, so its members do not clash with top-level
    // items such as `Pia.Simd`'s runtime functions of the same names.
    bool generated = hasFlag(*item, "generated");
    for (const NodePtr &m : item->kids) {
      if (builtin || imported || generated)
        break;
      std::string what;
      if (topLevel.count(m->text) || theories.count(m->text))
        what = cat("the item '", m->text, "'");
      else if (sema::isCoreBuiltin(m->text))
        what = "a core builtin";
      else if (sema::isBuiltinTypeName(m->text))
        what = cat("the type '", m->text, "'");
      if (!what.empty()) diags.error(m->loc, shadowMessage(m->text, what));
    }
    bool axioms = false;
    for (const NodePtr &m : item->kids)
      if (m->kind == NodeKind::LetItem && hasFlag(*m, "axiom")) axioms = true;
    // A box's theory (ADR 0046) is justified by the use check at `widen`.
    bool box = hasFlag(*item, "box");
    if (box && hasFlag(*item, "modelled") && info)
      info->boxModelled.insert(t.name);
    if (axioms && !trusted && !modelled.count(t.name) && !box && !imported)
      diags.error(item->loc,
                  cat("the theory '", t.name,
                      "' has axioms and no model, so its "
                      "axioms are trusted: give it a model, 'let model m : ",
                      t.name,
                      " = struct ... end', or mark the file '@trusted' "
                      "on a line of its own"));
  }
  if (diags.hasErrors()) return;

  std::vector<NodePtr> out;
  std::vector<NodePtr> models;
  std::vector<std::string> unmodelled; // declared here; those with a model go
  for (NodePtr &item : program.kids) {
    if (item->kind == NodeKind::FileAttr) continue;
    if (item->kind == NodeKind::Theory && item->flags == "alias") continue;
    // `import T` of a theory in this program needs nothing: there are no
    // modules yet, so its names are already here.
    if (item->kind == NodeKind::Import && theories.count(item->text)) {
      // `import T trusting` grants trust in T's axioms (ADR 0036). In the
      // module that declares T it changes nothing, since T is trusted
      // there already; the grant is recorded for --trust-report.
      if (info && item->flags == "trusting")
        info->trusting.emplace_back(item->text, item->loc);
      continue;
    }
    if (item->kind != NodeKind::Theory && item->kind != NodeKind::Model) {
      out.push_back(std::move(item));
      continue;
    }
    if (item->kind == NodeKind::Model) {
      models.push_back(std::move(item));
      continue;
    }
    Theory &t = theories.at(item->text);
    // An imported theory, a box's and the compiler's own were checked where
    // they are proved.
    if (!hasFlag(*item, "imported") && !hasFlag(*item, "box") &&
        !hasFlag(*item, "builtin")) {
      unmodelled.push_back(t.name);
      // A theory with sorts and axioms is searched for a one-point model.
      if (info)
        info->declared[t.name] = {item->loc,
                                  hasFlag(*item, "allow_trivial_model")};
    }
    // A theory over types (#1404): every member takes its parameters, and
    // names the others applied to them.
    std::set<std::string> genericTypes, genericFns;
    if (hasFlag(*item, "generic") && !item->kids.empty() &&
        item->kids[0]->kind == NodeKind::Params) {
      t.typeParams = std::move(item->kids[0]);
      item->kids.erase(item->kids.begin());
      for (const NodePtr &p : t.typeParams->kids)
        t.paramNames.push_back(p->text);
      for (const NodePtr &m : item->kids)
        (m->kind == NodeKind::SortItem ? genericTypes : genericFns)
            .insert(cat(t.name, ".", m->text));
    }
    bool generic = !t.paramNames.empty();
    // The axioms of a theory over types are made where something uses them
    // at types. So that a theory nothing here uses is still searched for a
    // one-point model, its first axiom is stated once more as a lemma,
    // whose generic proof makes them at the stand-ins; it is no goal.
    if (generic && info && info->declared.count(t.name))
      for (const NodePtr &m : item->kids)
        if (m->kind == NodeKind::LetItem && hasFlag(*m, "axiom")) {
          NodePtr use = syntax::clone(*m);
          use->text = kSearched;
          use->flags = "lemma";
          use->kids[3] = syntax::makeNode(NodeKind::Unit, m->loc);
          genericFns.insert(cat(t.name, ".", kSearched));
          item->add(std::move(use));
          break;
        }
    for (NodePtr &m : item->kids) {
      if (m->kind == NodeKind::SortItem) {
        // Only a new sort is the model's to choose; an abbreviation is
        // already a type.
        if (m->kids.empty())
          t.sorts.insert(cat(t.name, ".", m->text));
        m = sortItem(*m, m->text, m->kids.empty());
      } else if (hasFlag(*m, "abstract")) {
        t.abstracts.insert(cat(t.name, ".", m->text));
        if (!unfoldArrow(*m, diags)) continue;
        if (checkClauses(*m, diags))
          t.guarded.insert(cat(t.name, ".", m->text));
        if (m->kids[0]->kids.empty())
          t.constants.insert(cat(t.name, ".", m->text));
      } else if (hasFlag(*m, "axiom") && hasFlag(*m, "rec")) {
        diags.error(m->loc, "an axiom is not recursive");
      } else if (!hasFlag(*m, "spec") && !hasFlag(*m, "lemma") &&
                 !hasFlag(*m, "axiom")) {
        diags.error(m->loc, cat("a theory holds sorts, spec functions, axioms "
                                "and lemmas; '",
                                m->text, "' is none of these"));
      }
      qualify(*m, t, diags);
      m->text = cat(t.name, ".", m->text);
      m->flags += m->flags.empty() ? "theory" : " theory";
      if (generic) {
        makeGeneric(*m, t);
        applyParams(m, genericTypes, genericFns, t.paramNames);
        if (info && genericFns.count(m->text)) {
          info->genericMemberOf[m->text] = t.name;
          if (hasFlag(*m, "axiom"))
            info->genericAxioms[t.name].push_back(m->text);
        }
      }
      if (hasFlag(*m, "axiom")) t.axioms.push_back(syntax::clone(*m));
      out.push_back(std::move(m));
    }
    // An axiom may apply a guarded step only where the guard holds, shown
    // from the axioms before it, so that none shows its own (ADR 0144,
    // section 1). A step's guard may name one declared after the axiom, so
    // this waits for the whole theory.
    if (info && !t.guarded.empty() && !hasFlag(*item, "imported") &&
        !hasFlag(*item, "box"))
      for (size_t i = 0; i < t.axioms.size(); ++i) {
        const Node &axiom = *t.axioms[i];
        if (!names(axiom, t.guarded))
          continue;
        NodePtr lemma = syntax::clone(axiom);
        lemma->text = cat(t.name, ".guards", axiom.text.substr(t.name.size()));
        lemma->flags = "lemma theory";
        lemma->kids[1] = unitResult(axiom.loc);
        lemma->kids[3] = syntax::makeNode(NodeKind::Unit, axiom.loc);
        TheoryInfo::Guards &g = info->guards[lemma->text];
        g.axiom = axiom.text;
        for (size_t k = i; k < t.axioms.size(); ++k)
          g.later.push_back(t.axioms[k]->text);
        out.push_back(std::move(lemma));
      }
  }
  // Once every theory is known: each model's sorts and functions become
  // `m.x`, and each axiom of its theory, with them in place of the
  // theory's, becomes a lemma the model must prove (ADR 0036).
  for (NodePtr &model : models) {
    Theory &t = theories.at(model->kids[0]->text);
    // `let model m : T = by lean N` (ADR 0061, section 2): Lean gives the
    // sorts and functions and proves every axiom of them, so the model is
    // one fact, that T's structure in Lean has a value, which the lemma
    // `m` stands for: its receipt is checked like any Lean lemma's, and
    // piac --emit=lean writes its statement. Nothing of the model is in
    // Pia, so a failed goal has no model to find a counterexample in.
    bool generic = !t.paramNames.empty();
    if (hasFlag(*model, "lean")) {
      syntax::SourceLoc at = model->loc;
      // Without a pinned term the proof may give any value at all, so it
      // shows that the axioms can be met, not what they are about (ADR
      // 0102, section 4).
      if (model->kids[1]->kids.empty() &&
          !hasFlag(*model, "allow_unpinned_model"))
        diags.error(
            at, cat("the Lean model '", model->text, "' of '", t.name,
                    "' names no Lean term, so it proves only that the axioms "
                    "can be met, not what they are about; pin what the "
                    "theory's functions are, 'by lean ",
                    model->kids[1]->text,
                    " with f = \"Real.sin\"', or accept it with 'let model ",
                    model->text, " : ", t.name,
                    " @allow(unpinned_model)' [unpinned_model]"));
      auto lemma = syntax::makeNode(NodeKind::LetItem, at, model->text);
      lemma->flags = "lemma";
      lemma->add(syntax::makeNode(NodeKind::Params, at));
      lemma->add(unitResult(at));
      auto contracts = syntax::makeNode(NodeKind::Contracts, at);
      auto ensures = syntax::makeNode(NodeKind::Ensures, at);
      ensures->add(syntax::makeNode(NodeKind::BoolLit, at, "true"));
      contracts->add(std::move(ensures));
      lemma->add(std::move(contracts));
      lemma->add(std::move(model->kids[1]));
      out.push_back(std::move(lemma));
      if (info)
        info->leanModelled[t.name] = model->text;
      continue;
    }
    // A foreign model's functions are C, which piac cannot prove meets the
    // axioms: they stay trusted, and `G.laws` tests them by running the C
    // (ADR 0102, section 6). Its extern needs no contract of its own, since
    // the axioms are its contract, and nothing but a test calls it.
    bool foreign = isForeignModel(*model);
    Theory scope;
    scope.name = model->text;
    scope.kind = "model";
    for (size_t i = 1; i < model->kids.size(); ++i)
      scope.members.insert(model->kids[i]->text);
    // A model of a theory over types is generic in the same parameters.
    std::set<std::string> modelTypes, modelFns;
    if (generic)
      for (size_t i = 1; i < model->kids.size(); ++i)
        (model->kids[i]->kind == NodeKind::SortItem ? modelTypes : modelFns)
            .insert(cat(model->text, ".", model->kids[i]->text));
    std::set<std::string> defined;
    // The model's sorts, each with its `@witness(e)` if it names one, for
    // the obligation that its type has a value (ADR 0102, section 1).
    struct Carrier {
      std::string sort; // `T.s`
      std::string item; // `m.s`
      syntax::SourceLoc loc;
      bool byConstruction;
      NodePtr witness;
    };
    std::vector<Carrier> carriers;
    for (size_t i = 1; i < model->kids.size(); ++i) {
      NodePtr &m = model->kids[i];
      std::string qualified = cat(t.name, ".", m->text);
      if (!defined.insert(qualified).second)
        diags.error(m->loc, cat("'", m->text,
                                "' is already defined in the "
                                "model '",
                                model->text, "'"));
      if (m->kind == NodeKind::SortItem) {
        if (!t.sorts.count(qualified))
          diags.error(m->loc, cat("the theory '", t.name, "' has no sort '",
                                  m->text, "' for the model to define"));
        Carrier c{qualified, cat(model->text, ".", m->text), m->loc,
                  !m->kids.empty() && inhabitedByConstruction(*m->kids[0]),
                  nullptr};
        if (m->kids.size() > 1)
          for (NodePtr &a : m->kids[1]->kids) {
            if (a->text != "witness" || a->kids.size() != 1 ||
                a->kids[0]->kind == NodeKind::NamedArg) {
              diags.error(a->loc, "a model's sort takes one attribute, "
                                  "'@witness(e)', a value of its type");
              continue;
            }
            if (c.witness)
              diags.error(a->loc, cat("the sort '", m->text,
                                      "' already names a witness"));
            c.witness = std::move(a->kids[0]);
            qualify(*c.witness, scope, diags);
          }
        carriers.push_back(std::move(c));
        m = sortItem(*m, m->text, false);
      } else if (!t.abstracts.count(qualified)) {
        diags.error(m->loc, cat("the theory '", t.name,
                                "' has no abstract "
                                "function '",
                                m->text,
                                "' for the model to "
                                "define"));
      } else if (!hasFlag(*m, "spec") || hasFlag(*m, "abstract") ||
                 m->kids[3]->kind == NodeKind::None) {
        diags.error(m->loc, cat("a model defines '", m->text,
                                "' as a spec "
                                "function with a body, 'let spec ",
                                m->text, " ... = ...'"));
      }
      qualify(*m, scope, diags);
      m->text = cat(model->text, ".", m->text);
      m->flags += m->flags.empty() ? "model" : " model";
      if (generic) {
        makeGeneric(*m, t);
        applyParams(m, modelTypes, modelFns, t.paramNames);
      }
      if (info) info->modelOf[m->text] = model->text;
      out.push_back(std::move(m));
    }
    for (const std::string &need : t.sorts)
      if (!defined.count(need))
        diags.error(model->loc, cat("the model '", model->text,
                                    "' does not "
                                    "define the sort '",
                                    need, "'"));
    for (const std::string &need : t.abstracts)
      if (!defined.count(need))
        diags.error(model->loc, cat("the model '", model->text,
                                    "' does not "
                                    "define '",
                                    need, "'"));
    // A built-in model is proved to meet the axioms once, when the
    // compiler is tested (tests/verify/target_theory.pia), not again in
    // every program that uses it.
    bool builtin = hasFlag(*model, "builtin");
    for (const NodePtr &axiom : t.axioms) {
      if (builtin || foreign)
        break;
      NodePtr lemma = syntax::clone(*axiom);
      substitute(*lemma, t, model->text);
      std::string name = model->text + axiom->text.substr(t.name.size());
      lemma->text = name;
      lemma->flags = "lemma model";
      // `: unit`, with no @trigger: a lemma, proved over the model.
      lemma->kids[1] = unitResult(axiom->loc);
      lemma->kids[3] = syntax::makeNode(NodeKind::Unit, axiom->loc);
      if (info) {
        info->obligations[name] = {model->text, axiom->text};
        info->modelOf[name] = model->text;
      }
      // The axiom can apply (ADR 0102, section 2): every model meets one
      // whose `requires` never holds, so it would say nothing (#751).
      if (std::string requirement = requirementOf(*axiom);
          !requirement.empty()) {
        std::string applies =
            cat(model->text, ".applies", axiom->text.substr(t.name.size()));
        if (info) {
          info->applies[applies] = {model->text, axiom->text, requirement};
          info->modelOf[applies] = model->text;
        }
        out.push_back(appliesLemma(*lemma, applies));
      }
      out.push_back(std::move(lemma));
    }
    // Each carrier has a value (ADR 0102, section 1). SMT sorts are never
    // empty, so a model whose sort is a type with no values would meet
    // every axiom, contradictory ones included, and prove anything (#741).
    for (Carrier &c : carriers) {
      if (builtin || (c.byConstruction && !c.witness))
        continue;
      std::string name =
          cat(model->text, ".carrier", c.sort.substr(t.name.size()));
      auto item = syntax::makeNode(NodeKind::LetItem, c.loc, name);
      auto params = syntax::makeNode(NodeKind::Params, c.loc);
      auto contracts = syntax::makeNode(NodeKind::Contracts, c.loc);
      if (c.witness) {
        // `let spec m.carrier.s : m.s = e`: its invariant and refinements
        // are its postcondition, so e is shown to be a value of the type.
        item->flags = "spec model";
        auto ret = syntax::makeNode(NodeKind::RetAnnot, c.loc);
        ret->add(typeAnnot(c.loc, c.item));
        ret->add(syntax::makeNode(NodeKind::Attrs, c.loc));
        item->add(std::move(params));
        item->add(std::move(ret));
        item->add(std::move(contracts));
        item->add(std::move(c.witness));
        if (info)
          info->named.insert(name);
      } else {
        // `let lemma m.carrier.s (carrier' : m.s) : unit ensures true`:
        // the verifier shows its hypotheses, the type's refinements and
        // invariant at the parameter, satisfiable rather than the goal.
        item->flags = "lemma model";
        auto p = syntax::makeNode(NodeKind::Param, c.loc, "carrier'");
        p->add(typeAnnot(c.loc, c.item));
        params->add(std::move(p));
        auto ensures = syntax::makeNode(NodeKind::Ensures, c.loc);
        ensures->add(syntax::makeNode(NodeKind::BoolLit, c.loc, "true"));
        contracts->add(std::move(ensures));
        item->add(std::move(params));
        item->add(unitResult(c.loc));
        item->add(std::move(contracts));
        item->add(syntax::makeNode(NodeKind::Unit, c.loc));
      }
      if (generic) {
        makeGeneric(*item, t);
        applyParams(item, modelTypes, modelFns, t.paramNames);
      }
      if (info) {
        info->carriers[name] = {model->text, c.sort};
        info->modelOf[name] = model->text;
      }
      out.push_back(std::move(item));
    }
    if (info) {
      if (foreign)
        info->foreignModelled[t.name] = model->text;
      else
        info->modelled[t.name] = model->text;
    }
  }
  // A theory with no model in Pia, whose axioms are trusted, proved in Lean
  // or met by foreign code, has each axiom checked against its others
  // (ADR 0102, section 2).
  if (info)
    for (const std::string &name : unmodelled) {
      const Theory &t = theories.at(name);
      if (info->modelled.count(name))
        continue;
      for (const NodePtr &axiom : t.axioms) {
        std::string requirement = requirementOf(*axiom);
        if (requirement.empty())
          continue;
        std::string applies =
            cat(name, ".applies", axiom->text.substr(name.size()));
        NodePtr lemma = appliesLemma(*axiom, applies);
        lemma->flags = "lemma model";
        info->applies[applies] = {"", axiom->text, requirement};
        out.push_back(std::move(lemma));
      }
    }
  std::string moduleName;
  for (const NodePtr &item : out)
    if (item->kind == NodeKind::ModuleHeader)
      moduleName = item->text;
  program.kids = std::move(out);
  for (NodePtr &item : program.kids)
    resolveQualified(*item, theories, moduleName, diags);
  if (diags.hasErrors() || !info) return;
  if (info->runsModels) {
    for (const auto &[theory, model] : references)
      runModel(program, theories.at(theory), model);
    return;
  }

  // Witnesses: each lemma and spec function outside a theory that uses a
  // modelled theory, copied with the model's sorts and functions in place
  // of the theory's. A goal that fails over the axioms is tried there,
  // where everything is concrete: a counterexample in the model is one to
  // the axioms too, since the model meets them (ADR 0036). Copies of items
  // that use other copies call those, so an item that uses the theory only
  // through another gets one too (#2046); an item that uses a theory member
  // a model does not define, such as a theory lemma, gets no copy.
  for (const auto &[theoryName, modelName] : info->modelled) {
    const Theory &t = theories.at(theoryName);
    // A theory over types gets no copies yet (#1404): its clients are
    // generic, and a copy would be a second generic proof to report.
    if (!t.paramNames.empty())
      continue;
    std::string prefix = cat(t.name, ".");
    std::map<std::string, Node *> users;
    std::function<bool(const Node &)> mentions = [&](const Node &n) {
      if ((n.kind == NodeKind::Name || n.kind == NodeKind::TypeName) &&
          llvm::StringRef(n.text).starts_with(prefix))
        return true;
      for (const NodePtr &k : n.kids)
        if (mentions(*k)) return true;
      return false;
    };
    // Types that hold this theory's sorts, such as a record with a
    // spec-only field (ADR 0041). Their users get a copy only when the
    // record does, and it does where the program implements the theory
    // (ADR 0102, section 5): a wrong implementation is a false goal over
    // such a record, which the axioms alone do not refute (#1732).
    std::set<std::string> holders;
    // A value of one may be written without the type's name (#1807), by a
    // literal with the record's fields or by a variant's constructor.
    std::map<std::string, std::string> fieldsOf; // each literal's type
    std::map<std::string, std::string> ctorOf;   // each constructor's type
    auto fieldNames = [](const Node &n, NodeKind kind) {
      std::set<std::string> names;
      for (const NodePtr &f : n.kids)
        if (f->kind == kind)
          names.insert(f->text);
      return llvm::join(names, " ");
    };
    std::function<bool(const Node &)> holds = [&](const Node &n) {
      if (n.kind == NodeKind::TypeName && holders.count(n.text)) return true;
      for (const NodePtr &k : n.kids)
        if (holds(*k)) return true;
      return false;
    };
    for (bool changed = true; changed;) {
      changed = false;
      for (NodePtr &item : program.kids)
        if (item->kind == NodeKind::LetItem && !item->text.empty() &&
            item->kids.size() > 3 &&
            item->kids[3]->kind == NodeKind::TypeValue &&
            !holders.count(item->text) &&
            (mentions(*item->kids[3]) || holds(*item->kids[3]))) {
          holders.insert(item->text);
          syntax::preorder(*item->kids[3], [&](const Node &n) {
            if (n.kind == NodeKind::RecordType)
              fieldsOf[fieldNames(n, NodeKind::FieldDecl)] = item->text;
            if (n.kind == NodeKind::Ctor)
              ctorOf[n.text] = item->text;
            return true;
          });
          changed = true;
        }
    }
    // What says anything of the theory, itself or through what it names. A
    // copy may call one of these only by its own copy: the original's
    // contract and definition are over the theory's functions, which mean
    // nothing in the model, so a counterexample there would be none (#2046).
    // The theory's constants are the exception: an ordinary function's
    // contract gives them the model's values (#974).
    std::set<std::string> reaching;
    std::function<bool(const Node &, bool)> reaches = [&](const Node &n,
                                                          bool constants) {
      if (n.kind == NodeKind::Name && n.flags.empty() &&
          reaching.contains(n.text))
        return true;
      if ((n.kind == NodeKind::Name || n.kind == NodeKind::TypeName) &&
          llvm::StringRef(n.text).starts_with(prefix) &&
          (constants || !t.constants.contains(n.text)))
        return true;
      return llvm::any_of(
          n.kids, [&](const NodePtr &k) { return reaches(*k, constants); });
    };
    for (bool changed = true; changed;) {
      changed = false;
      for (const NodePtr &item : program.kids) {
        if (item->kind != NodeKind::LetItem || item->text.empty() ||
            item->kids.size() <= 3 || hasFlag(*item, "theory") ||
            hasFlag(*item, "model") ||
            item->kids[3]->kind == NodeKind::TypeValue ||
            reaching.contains(item->text))
          continue;
        const bool ordinary =
            !hasFlag(*item, "lemma") && !hasFlag(*item, "spec");
        if (reaches(*item, /*constants=*/!ordinary) || holds(*item)) {
          reaching.insert(item->text);
          changed = true;
        }
      }
    }
    const bool implemented =
        std::any_of(info->implementing.begin(), info->implementing.end(),
                    [&](const auto &f) { return f.second == t.name; });
    std::set<std::string> okTypes;
    if (implemented)
      for (NodePtr &item : program.kids)
        if (holders.count(item->text) && !item->kids[3]->kids.empty() &&
            item->kids[3]->kids[0]->kind == NodeKind::RecordType)
          okTypes.insert(item->text);
    // Code that uses the theory: copied when it implements it, or when
    // such a function calls it.
    std::map<std::string, Node *> code;
    if (implemented) {
      std::map<std::string, Node *> functions;
      for (NodePtr &item : program.kids)
        if (item->kind == NodeKind::LetItem && !item->text.empty() &&
            item->flags.empty() && item->kids.size() > 3 &&
            item->kids[3]->kind != NodeKind::TypeValue &&
            item->kids[3]->kind != NodeKind::None &&
            // A generic one's copy would have no instance.
            std::none_of(item->kids[0]->kids.begin(), item->kids[0]->kids.end(),
                         [](const NodePtr &p) {
                           return p->kind == NodeKind::Param &&
                                  sema::isTypeParam(*p);
                         }) &&
            (mentions(*item) || reaching.contains(item->text)))
          functions[item->text] = item.get();
      std::function<void(const std::string &)> reach =
          [&](const std::string &name) {
            auto f = functions.find(name);
            if (f == functions.end() || !code.emplace(*f).second)
              return;
            syntax::preorder(*f->second, [&](Node &n) {
              if (n.kind == NodeKind::Name && n.flags.empty())
                reach(n.text);
              return true;
            });
          };
      for (const auto &[name, theory] : info->implementing)
        if (theory == t.name)
          reach(name);
      // What is not reached stands in `users`, so that nothing copied
      // calls it, and is dropped below.
      for (const auto &[name, node] : functions)
        users[name] = node;
    }
    for (NodePtr &item : program.kids) {
      if (item->kind != NodeKind::LetItem || item->text.empty() ||
          // The theory proves its own lemmas for every model; what must
          // not follow from it is false in one, so this one is tried.
          (hasFlag(*item, "theory") && !hasFlag(*item, "refutable")) ||
          hasFlag(*item, "model") || item->kids[3]->kind == NodeKind::None ||
          (!hasFlag(*item, "lemma") && !hasFlag(*item, "spec")))
        continue;
      if (!info->copies && !hasFlag(*item, "refutable"))
        continue;
      if (mentions(*item) || reaching.contains(item->text))
        users[item->text] = item.get();
    }
    // Drop users of what no witness can stand for, to a fixed point.
    std::function<bool(const Node &, const std::set<std::string> &)> usable =
        [&](const Node &n, const std::set<std::string> &ok) {
          if (n.kind == NodeKind::Name && n.flags.empty() &&
              llvm::StringRef(n.text).starts_with(prefix) &&
              !t.abstracts.count(n.text))
            return false;
          // Another theory's member may take or return this theory's
          // sorts, which the witness replaces: no copy for its users.
          if (n.kind == NodeKind::Name || n.kind == NodeKind::TypeName) {
            auto other = llvm::StringRef(n.text).split('.').first.str();
            if (other != t.name && theories.count(other)) return false;
          }
          if (n.kind == NodeKind::TypeName &&
              llvm::StringRef(n.text).starts_with(prefix) &&
              !t.sorts.count(n.text))
            return false;
          if (n.kind == NodeKind::TypeName && holders.count(n.text) &&
              !okTypes.count(n.text))
            return false;
          if (n.kind == NodeKind::RecordLit)
            if (auto of = fieldsOf.find(fieldNames(n, NodeKind::FieldInit));
                of != fieldsOf.end() && !okTypes.count(of->second))
              return false;
          if (n.kind == NodeKind::Name)
            if (auto of = ctorOf.find(n.text);
                of != ctorOf.end() && !okTypes.count(of->second))
              return false;
          // a top-level function: fine unless it is a user of the theory
          // with no witness
          if (n.kind == NodeKind::Name && n.flags.empty() &&
              topLevel.contains(n.text) && !ok.contains(n.text) &&
              (users.contains(n.text) || reaching.contains(n.text)))
            return false;
          for (const NodePtr &k : n.kids)
            if (!usable(*k, ok)) return false;
          return true;
        };
    std::set<std::string> ok;
    for (const auto &[name, node] : users)
      if (code.count(name) || hasFlag(*node, "lemma") || hasFlag(*node, "spec"))
        ok.insert(name);
    for (bool changed = true; changed;) {
      changed = false;
      for (NodePtr &item : program.kids)
        if (okTypes.count(item->text) && !usable(*item->kids[3], ok)) {
          okTypes.erase(item->text);
          changed = true;
        }
      for (auto it = ok.begin(); it != ok.end();) {
        if (!usable(*users.at(*it), ok)) {
          it = ok.erase(it);
          changed = true;
        } else {
          ++it;
        }
      }
    }
    std::string wprefix = cat(modelName, ".witness.");
    std::function<void(Node &)> rename = [&](Node &n) {
      if ((n.kind == NodeKind::Name && n.flags.empty() && ok.count(n.text)) ||
          (n.kind == NodeKind::TypeName && okTypes.count(n.text)))
        n.text = wprefix + n.text;
      for (NodePtr &k : n.kids)
        rename(*k);
    };
    std::vector<NodePtr> types;
    for (const NodePtr &item : program.kids)
      if (okTypes.count(item->text)) {
        NodePtr copy = syntax::clone(*item);
        substitute(*copy, t, modelName);
        rename(*copy);
        copy->text = wprefix + item->text;
        types.push_back(std::move(copy));
      }
    for (NodePtr &type : types)
      program.kids.push_back(std::move(type));
    for (const std::string &name : ok) {
      NodePtr copy = syntax::clone(*users.at(name));
      substitute(*copy, t, modelName);
      rename(*copy);
      copy->text = wprefix + name;
      info->witnesses[copy->text] = name;
      info->modelOf[copy->text] = modelName;
      program.kids.push_back(std::move(copy));
    }
  }
}

}  // namespace pia::irgen
