#include "meta/Reflect.h"

#include "support/Cat.h"
#include <functional>
#include <set>
#include <unordered_map>

namespace pia::meta {

using syntax::clone;
using syntax::makeNode;
using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;
using K = Value::Kind;

namespace {

ValuePtr strValue(std::string s) {
  Value v;
  v.kind = K::Str;
  v.s = std::move(s);
  return std::make_shared<const Value>(std::move(v));
}

ValuePtr listValue(std::vector<ValuePtr> xs) {
  Value v;
  v.kind = K::List;
  v.list = std::move(xs);
  return std::make_shared<const Value>(std::move(v));
}

ValuePtr syntaxOf(const Node &n) { return Interpreter::syntaxValue(clone(n)); }

bool hasWord(const std::string &flags, const std::string &word) {
  size_t at = 0;
  while ((at = flags.find(word, at)) != std::string::npos) {
    bool start = at == 0 || flags[at - 1] == ' ';
    size_t end = at + word.size();
    if (start && (end == flags.size() || flags[end] == ' '))
      return true;
    at = end;
  }
  return false;
}

// What one call sees: its arguments, the listing, and where to report.
struct Call {
  const std::string &name;
  const std::vector<ValuePtr> &args;
  const std::vector<const Node *> &listing;
  syntax::SourceLoc site;

  [[noreturn]] void fail(const std::string &why) const {
    throw MetaError{site, cat("'", name, "' ", why)};
  }

  const Node &needSyntax(const ValuePtr &v) const {
    if (v->kind != K::Syntax || !v->syntax)
      fail(std::string("needs syntax, found ") +
           Interpreter::kindName(v->kind));
    return *v->syntax;
  }

  // The concept item named `want`, a metaprogram whose result is a
  // signature (ADR 0034).
  const Node *conceptNamed(const std::string &want) const {
    for (const Node *item : listing)
      if (syntax::isConceptItem(*item) && item->text == want)
        return item;
    return nullptr;
  }

  // The theory or concept an argument stands for. A concept's name, as an
  // argument, is the metaprogram itself, a closure that carries its name.
  const Node &needTheoryOrConcept(const ValuePtr &v) const {
    if (v->kind == K::Closure || v->kind == K::Str) {
      const std::string &n = v->kind == K::Str ? v->s : v->name;
      for (const Node *item : listing)
        if (item->kind == NodeKind::Theory && item->text == n)
          return *item;
      if (const Node *c = conceptNamed(n))
        return *c;
      fail(cat("needs a theory or a concept, and '", n, "' is neither"));
    }
    const Node &n = needSyntax(v);
    // `let theory T = gen args` names the instance the generator built.
    if (n.kind == NodeKind::Theory && n.flags == "alias" && !n.kids.empty())
      for (const Node *item : listing)
        if (item->kind == NodeKind::Theory && item->text == n.kids[0]->text)
          return *item;
    if (n.kind == NodeKind::Theory || syntax::isConceptItem(n))
      return n;
    fail(cat("needs a theory or a concept, found ",
             std::string(syntax::nodeKindName(n.kind))));
  }

  const Node &needTheory(const ValuePtr &v) const {
    const Node &n = needTheoryOrConcept(v);
    if (n.kind != NodeKind::Theory)
      fail(cat("needs a theory, and '", n.text, "' is a concept"));
    return n;
  }
};

// A concept's members, with the members of the concepts it includes in
// their place, each once.
void conceptMembers(const Call &c, const Node &item,
                    std::set<std::string> &seen, std::vector<ValuePtr> &out) {
  if (!seen.insert(item.text).second || item.kids.size() < 4 ||
      item.kids[3]->kind != NodeKind::Sig)
    return;
  for (const NodePtr &m : item.kids[3]->kids) {
    if (m->kind != NodeKind::SigInclude) {
      out.push_back(syntaxOf(*m));
      continue;
    }
    if (const Node *inner = c.conceptNamed(m->text))
      conceptMembers(c, *inner, seen, out);
  }
}

ValuePtr members(const Call &c) {
  const Node &t = c.needTheoryOrConcept(c.args[0]);
  std::vector<ValuePtr> out;
  if (t.kind == NodeKind::Theory) {
    for (const NodePtr &m : t.kids)
      if (m->kind == NodeKind::SortItem || m->kind == NodeKind::LetItem)
        out.push_back(syntaxOf(*m));
    return listValue(std::move(out));
  }
  std::set<std::string> seen;
  conceptMembers(c, t, seen, out);
  return listValue(std::move(out));
}

ValuePtr memberKind(const Call &c) {
  const Node &m = c.needSyntax(c.args[0]);
  switch (m.kind) {
  case NodeKind::SortItem:
  case NodeKind::SigType:
    return strValue("sort");
  case NodeKind::SigVal:
    return strValue("spec");
  case NodeKind::SigLemma:
    return strValue("law");
  case NodeKind::LetItem:
    // Most specific first: an abstract spec's flags are `spec abstract`.
    for (const char *k : {"axiom", "lemma", "spec"})
      if (hasWord(m.flags, k))
        return strValue(k);
    break;
  default:
    break;
  }
  c.fail(cat("needs a member of a theory or a concept, found ",
             std::string(syntax::nodeKindName(m.kind)),
             (m.text.empty() ? "" : cat(" '", m.text, "'"))));
}

// The type an annotation gives, or nothing.
const Node *annotType(const Node *annot) {
  if (!annot || annot->kind != NodeKind::Annot || annot->kids.size() < 2)
    return nullptr;
  return annot->kids[1].get();
}

// `[[types]; result]` for an arrow type: each domain's type, through the
// curried arrows, and the innermost result.
ValuePtr arrowSignature(const Node &arrow) {
  std::vector<ValuePtr> params;
  const Node *at = &arrow;
  while (at->kind == NodeKind::ArrowType && at->kids.size() >= 2) {
    const Node &dom = *at->kids[0];
    const Node &type = dom.kind == NodeKind::Domain && dom.kids.size() >= 2
                           ? *dom.kids[1]
                           : dom;
    params.push_back(syntaxOf(type));
    at = at->kids[1].get();
  }
  return listValue({listValue(std::move(params)), syntaxOf(*at)});
}

ValuePtr signature(const Call &c) {
  const Node &s = c.needSyntax(c.args[0]);
  if (s.kind == NodeKind::ArrowType)
    return arrowSignature(s);
  // A concept's requirement: `let same : (a : t) -> (b : t) -> bool`.
  if (s.kind == NodeKind::SigVal && !s.kids.empty())
    if (const Node *t = annotType(s.kids[0].get()))
      return t->kind == NodeKind::ArrowType
                 ? arrowSignature(*t)
                 : listValue({listValue({}), syntaxOf(*t)});
  bool hasParams =
      (s.kind == NodeKind::LetItem || s.kind == NodeKind::SigLemma) &&
      !s.kids.empty() && s.kids[0]->kind == NodeKind::Params;
  if (!hasParams)
    c.fail(
        cat("needs a spec function, an axiom, a law or an arrow type, found ",
            std::string(syntax::nodeKindName(s.kind))));
  // An abstract spec, `let spec value : (r : reading) -> u8`, has no
  // parameters of its own: its type is the arrow its annotation gives.
  const Node *ret = s.kind == NodeKind::LetItem && s.kids.size() > 1 &&
                            s.kids[1]->kind == NodeKind::RetAnnot &&
                            !s.kids[1]->kids.empty()
                        ? annotType(s.kids[1]->kids[0].get())
                        : nullptr;
  if (s.kids[0]->kids.empty() && ret && ret->kind == NodeKind::ArrowType)
    return arrowSignature(*ret);
  std::vector<ValuePtr> params;
  for (const NodePtr &p : s.kids[0]->kids) {
    if (p->kind != NodeKind::Param)
      continue;
    const Node *t = annotType(p->kids.empty() ? nullptr : p->kids[0].get());
    if (!t)
      c.fail(cat("needs typed parameters, and '", p->text, "' has no type"));
    params.push_back(syntaxOf(*t));
  }
  // An axiom, a lemma or a law is a proposition: its result is `unit`, as
  // a lemma's is written.
  NodePtr result =
      ret ? clone(*ret) : makeNode(NodeKind::TypeName, s.loc, "unit");
  return listValue({listValue(std::move(params)),
                    Interpreter::syntaxValue(std::move(result))});
}

// Whether a model's spec functions are written in another language: a
// body that is `extern "symbol"`.
bool isForeign(const Node &model) {
  for (const NodePtr &m : model.kids) {
    if (m->kind != NodeKind::LetItem || m->kids.size() < 4)
      continue;
    const Node &body = *m->kids[3];
    if (body.kind == NodeKind::Apply && !body.kids.empty() &&
        body.kids[0]->kind == NodeKind::Name && body.kids[0]->text == "extern")
      return true;
  }
  return false;
}

// Whether a model of `theory` names it: as written, or by the last part of
// an imported theory's qualified name.
bool names(const Node &model, const std::string &theory) {
  if (model.kids.empty() || model.kids[0]->kind != NodeKind::TypeName)
    return false;
  const std::string &n = model.kids[0]->text;
  return n == theory ||
         (theory.size() > n.size() + 1 &&
          theory.compare(theory.size() - n.size(), n.size(), n) == 0 &&
          theory[theory.size() - n.size() - 1] == '.');
}

// `[model; [[sort; carrier]; ...]; status; reference]` for each model of a
// theory in scope, the last whether it is marked `@reference`. Its status
// is `proved` when piac proves the model meets the axioms (in Pia or by
// Lean, in a `@trusted` file too, which proves its models as any other
// does), and `foreign` when its spec functions are
// `extern`, so a run tests them (ADR 0102, section 6). An imported
// theory's model is sealed (ADR 0036), so it is one entry with no name and
// no carriers, and the status its interface records; a theory with no
// model at all is trusted.
ValuePtr models(const Call &c) {
  const Node &t = c.needTheory(c.args[0]);
  auto entry = [](std::string name, std::vector<ValuePtr> carriers,
                  std::string status, bool reference = false) {
    return listValue({strValue(std::move(name)), listValue(std::move(carriers)),
                      strValue(std::move(status)),
                      Interpreter::boolValue(reference)});
  };
  std::vector<ValuePtr> out;
  for (const Node *item : c.listing) {
    if (item->kind != NodeKind::Model || !names(*item, t.text))
      continue;
    std::vector<ValuePtr> carriers;
    for (const NodePtr &m : item->kids)
      if (m->kind == NodeKind::SortItem && !m->kids.empty())
        carriers.push_back(
            listValue({strValue(m->text), syntaxOf(*m->kids[0])}));
    std::string status = isForeign(*item) ? "foreign" : "proved";
    out.push_back(entry(item->text, std::move(carriers), std::move(status),
                        hasWord(item->flags, "reference")));
  }
  if (!out.empty())
    return listValue(std::move(out));
  if (hasWord(t.flags, "imported"))
    out.push_back(
        entry("", {}, hasWord(t.flags, "trusted") ? "trusted" : "proved"));
  else
    out.push_back(entry("", {}, "trusted"));
  return listValue(std::move(out));
}

using Handler = ValuePtr (*)(const Call &);

const std::unordered_map<std::string, Handler> &handlers() {
  static const std::unordered_map<std::string, Handler> table = {
      {"members", members},
      {"member_kind", memberKind},
      {"signature", signature},
      {"models", models},
  };
  return table;
}

} // namespace

bool isReflectBuiltin(const std::string &name) {
  return handlers().count(name) != 0;
}

ValuePtr reflect(const std::string &name, const std::vector<ValuePtr> &args,
                 const std::vector<const Node *> &listing,
                 syntax::SourceLoc site) {
  return handlers().at(name)(Call{name, args, listing, site});
}

std::optional<std::string> nodeName(const Node &n) {
  switch (n.kind) {
  case NodeKind::LetItem:
  case NodeKind::Name:
  case NodeKind::TypeName:
  case NodeKind::Theory:
  case NodeKind::Model:
  case NodeKind::SortItem:
  case NodeKind::Param:
  case NodeKind::SigVal:
  case NodeKind::SigType:
  case NodeKind::SigLemma:
  case NodeKind::SigTheory:
  case NodeKind::FieldDecl:
  case NodeKind::Ctor:
  case NodeKind::PVar:
    return n.text;
  case NodeKind::Domain:
    // `(a : t) -> r` names its domain; `t -> r` does not.
    if (!n.text.empty())
      return n.text;
    return std::nullopt;
  default:
    return std::nullopt;
  }
}

} // namespace pia::meta
