#include "syntax/Interfaces.h"
#include "support/Cat.h"
#include "syntax/Compilation.h"
#include "syntax/Init.h"
#include "syntax/Stores.h"

#include "syntax/Tolerance.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <fstream>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <utility>

#include "syntax/Lexer.h"
#include "syntax/NamedStates.h"
#include "syntax/Parser.h"
#include "syntax/Print.h"
#include "syntax/Sides.h"

namespace pia::syntax {

namespace {

using K = TokenKind;
using N = NodeKind;

// The canonical text of the interface whose `interface` token is
// `tokens[first]`: its tokens up to its `end`, with a space where the
// source had any whitespace or comment between two tokens, each item of
// the signature on its own line, and `end` on a line of its own.
std::string
canonical(const std::vector<Token> &tokens, size_t first,
          const std::map<uint32_t, std::string> &replacements = {}) {
  std::string out;
  int depth = 0;
  const Token *prev = nullptr;
  for (size_t i = first; i < tokens.size() && tokens[i].kind != K::Eof; ++i) {
    const Token &t = tokens[i];
    if (t.kind == K::Sep) continue;
    bool closes = t.kind == K::End && depth == 1;
    if (prev) {
      if (closes)
        out += "\n";
      // A `let` that starts an item, not a generic type's `let (t : type)`,
      // or the `@refutable` before one.
      else if (depth == 1 &&
               ((t.kind == K::Let &&
                 !(i + 1 < tokens.size() && tokens[i + 1].kind == K::LParen)) ||
                (t.kind == K::Attr && t.text == "@refutable")))
        out += "\n  ";
      // `reads` is a keyword only first on its line (ADR 0060).
      else if (t.kind == K::Reads)
        out += "\n    ";
      else if (prev->loc.offset + prev->text.size() != t.loc.offset)
        out += " ";
    }
    auto rep = replacements.find(t.loc.offset);
    out += rep != replacements.end() ? rep->second : t.text;
    prev = &t;
    if (t.kind == K::Sig || t.kind == K::Struct) ++depth;
    if (t.kind == K::End && --depth == 0) break;
  }
  return cat(out, "\n");
}

void relocate(Node &root, SourceLoc at) {
  preorder(root, [&](Node &n) {
    n.loc = at;
    return true;
  });
}

// `a.b.c` as written: a Field chain on a Name.
std::optional<std::string> dotted(const Node &n) {
  if (n.kind == N::Name && n.flags.empty()) return n.text;
  if (n.kind != N::Field || n.kids.size() != 1) return std::nullopt;
  auto head = dotted(*n.kids[0]);
  if (!head) return std::nullopt;
  return cat(*head, ".", n.text);
}

struct Imported {
  std::set<std::string> modules;   // `Image.Png`
  std::set<std::string> items;     // `Image.Png.decode`
  std::set<std::string> types;     // `Image.Png.pixel`
  std::set<std::string> ctors;     // `Image.Png.Truncated`
  std::set<std::string> theories;  // `Pia.Theory.Assoc.Assoc`
  std::map<std::string, std::string> aliases;      // `Png` -> `Image.Png`
  std::map<std::string, std::string> unqualified;  // `decode` -> `Image.Png.decode`
};

// `Png.decode` as `Image.Png.decode`, under `import Image.Png.Codec as Png`.
std::string unalias(const std::string &d, const Imported &imp) {
  for (const auto &[alias, module] : imp.aliases)
    if (d.size() > alias.size() && d.compare(0, alias.size(), alias) == 0 &&
        d[alias.size()] == '.')
      return module + d.substr(alias.size());
  return d;
}

// The names a program binds anywhere: its items, parameters and pattern
// variables, which an unqualified import must not shadow (ADR 0022).
void bindersIn(const Node &root, std::set<std::string> &out) {
  preorder(root, [&](const Node &n) {
    if (n.kind == N::Param || n.kind == N::PVar || n.kind == N::LetItem)
      out.insert(n.text);
    return true;
  });
}

void collectCtors(const Node &root, const std::string &module,
                  std::set<std::string> &out) {
  preorder(root, [&](const Node &n) {
    if (n.kind == N::Ctor)
      out.insert(cat(module, ".", n.text));
    return true;
  });
}

// Whether the child `i` of `n` is the word of a form that `unsafe` marks,
// `unsafe view x n`, and not a name in scope. A type may have the word as
// its name, as Pia.Coro's `lent` does.
bool unsafeWord(const Node &n, size_t i) {
  static const std::set<std::string_view> words = {"lent", "loan", "pointer",
                                                   "view"};
  if (i != 1 || n.kind != N::Apply || n.kids[0]->kind != N::Name ||
      n.kids[0]->text != "unsafe")
    return false;
  const Node &word = *n.kids[1];
  return (word.kind == N::Name || word.kind == N::Field) &&
         words.contains(word.text);
}

// `M.f` in the program becomes the Name `M.f` of the imported item.
// In an imported definition, such as a generic function's body or a
// concept's signature, `M.f` naming an item of another imported module,
// such as the concept `Pia.Core.Order.Eq` that a generic of
// Pia.Core.Algo.Search is constrained by, or a constructor of another
// module's type. Nothing else is renamed: the
// importer's own unqualified names must not capture the definition's.
void resolveDotted(Node &root, const Imported &imp) {
  preorder(root, [&](Node &n) {
    // The interface qualifies the word where the file imports a type of
    // that name.
    if (n.kids.size() > 1 && n.kids[1]->kind == N::Field && unsafeWord(n, 1))
      if (auto d = dotted(*n.kids[1]);
          d && imp.types.contains(unalias(*d, imp))) {
        n.kids[1]->kind = N::Name;
        n.kids[1]->kids.clear();
      }
    if (n.kind == N::Field)
      if (auto d = dotted(n)) {
        std::string name = unalias(*d, imp);
        if (imp.items.count(name)) {
          n.kind = N::Name;
          n.text = name;
          n.kids.clear();
          return false;
        }
        // `M.C` is the constructor `C`, as in the program's own items: a
        // contract copied from Pia.Text.Json.Lex names
        // Pia.Text.Json.Spec.End.
        if (imp.ctors.count(name)) {
          n.kind = N::Name;
          n.text = name.substr(name.rfind('.') + 1);
          n.kids.clear();
          return false;
        }
      }
    return true;
  });
}

void rewrite(Node &root, const Imported &imp, Diagnostics &diags) {
  std::set<const Node *> words;
  preorder(root, [&](Node &n) {
    if (words.contains(&n))
      return false;
    if (n.kids.size() > 1 && n.kids[1]->kind == N::Name && unsafeWord(n, 1))
      if (auto u = imp.unqualified.find(n.kids[1]->text);
          u != imp.unqualified.end() && imp.types.contains(u->second))
        words.insert(n.kids[1].get());
    if (n.kind == N::TypeName || n.kind == N::TypeInst ||
        n.kind == N::SigInclude) {
      n.text = unalias(n.text, imp);
      if (auto u = imp.unqualified.find(n.text); u != imp.unqualified.end())
        n.text = u->second;
    }
    if (n.kind == N::Name && n.flags.empty())
      if (auto u = imp.unqualified.find(n.text); u != imp.unqualified.end()) {
        n.text = u->second;
        return false;
      }
    if (n.kind == N::Field) {
      if (auto d = dotted(n)) {
        *d = unalias(*d, imp);
        // A type, as the operand of `size_of (M.t a)`, names it too.
        // So does a theory, as the operand of `@refines(M.T, view)`.
        if (imp.items.count(*d) || imp.types.count(*d) ||
            imp.theories.count(*d)) {
          n.kind = N::Name;
          n.text = *d;
          n.kids.clear();
          return false;
        }
        // `M.C` is the constructor `C`, which is also in scope as `C`.
        if (imp.ctors.count(*d)) {
          n.kind = N::Name;
          n.text = d->substr(d->rfind('.') + 1);
          n.kids.clear();
          return false;
        }
        size_t dot = d->rfind('.');
        std::string mod = d->substr(0, dot);
        if (imp.modules.count(mod)) {
          diags.error(n.loc,
                      cat("the module '", mod, "' has no '", d->substr(dot + 1),
                          "' in the interfaces this file imports"));
          return false;
        }
      }
    }
    return true;
  });
}

bool hasWord(const std::string &flags, const std::string &word);

// The names the pattern `p` binds. In a pattern that quotes code, `$x`
// binds `x`.
void patternNames(const Node &p, std::vector<std::string> &out) {
  preorder(p, [&](const Node &n) {
    if (!n.text.empty() && n.text[0] == '$')
      out.push_back(n.text.substr(1));
    else if (n.kind == N::PVar || n.kind == N::PAs ||
             (n.kind == N::PField &&
              (n.kids.empty() || n.kids[0]->kind == N::None)))
      out.push_back(n.text);
    return true;
  });
}

// The names `n` binds around its child `i`, beyond those bound around `n`.
std::vector<std::string> boundAround(const Node &n, size_t i) {
  std::vector<std::string> out;
  auto params = [&](const Node &ps) {
    for (const NodePtr &p : ps.kids)
      if (p->kind == N::Param)
        out.push_back(p->text);
  };
  // `(x : t) -> ...`: each parameter an arrow type names.
  auto domains = [&](const Node &type) {
    for (const Node *t = &type; t->kind == N::ArrowType; t = t->kids[1].get())
      if (!t->kids[0]->text.empty())
        out.push_back(t->kids[0]->text);
  };
  switch (n.kind) {
  case N::LetItem:
  case N::SigLemma:
    if (!n.kids.empty())
      params(*n.kids[0]);
    break;
  case N::LetIn: {
    // The value sees the name only if it is a function or recursive.
    bool body = i + 1 == n.kids.size();
    bool sees = !n.kids[0]->kids.empty() || hasWord(n.flags, "rec");
    if (!body)
      params(*n.kids[0]);
    if (body || sees)
      out.push_back(n.text);
    break;
  }
  case N::Lambda:
    for (const NodePtr &k : n.kids) {
      if (k->kind == N::LParam)
        patternNames(*k->kids[0], out);
      if (k->kind == N::Captures)
        for (const NodePtr &c : k->kids)
          out.push_back(c->text);
    }
    break;
  case N::Arm:
    patternNames(*n.kids[0], out);
    break;
  case N::For:
  case N::Spread:
    if (i > 1)
      patternNames(*n.kids[0], out);
    break;
  case N::ArrayFor:
    if (i == 0)
      out.push_back(n.text);
    break;
  case N::Quantifier:
    for (size_t b = 0; b < i; ++b)
      out.push_back(n.kids[b]->text);
    break;
  case N::RefinementType:
    if (i == 1)
      out.push_back(n.text);
    break;
  case N::ArrowType:
    if (i > 0)
      domains(n);
    break;
  case N::SigVal:
    if (i > 0 && n.kids[0]->kids.size() > 1)
      domains(*n.kids[0]->kids[1]);
    break;
  default:
    break;
  }
  return out;
}

// Whether the child `i` of `n` is a word an attribute takes, such as `wrap`
// in `@overflow(wrap)` or `spec` in `@case(spec, f, 3)`, not a name in
// scope.
bool attributeWord(const Node &n, size_t i) {
  static const std::set<std::string> words = {"allow",  "derive", "fp",
                                              "harden", "json",   "place",
                                              "solver", "target", "overflow"};
  return n.kind == N::Attribute && n.kids[i]->kind == N::Name &&
         (words.count(n.text) || (n.text == "case" && i == 0));
}

// Names of the interface's own items, inside its contracts, are its
// module's: `f` is `M.f`, unless a parameter of the item has that name.
// The same for the types it shows, in types and contracts, except a
// generic type's own parameters. A name bound around a use, as a lambda's
// parameter is around its body, is not the module's either (#1757). What a
// metaprogram binds is not in scope in the code it quotes, only in the
// quote's splices.
void qualify(Node &root, const std::string &module,
             const std::set<std::string> &members,
             const std::set<std::string> &rootParams,
             const std::set<std::string> &rootTypeParams = {},
             const std::set<std::string> &theories = {}) {
  // Its own stack (#642). Each entry carries the names bound around it;
  // `scopes` keeps the sets a theory or model adds alive.
  // Within a quote, `metaParams` and `metaTypes` are those of the
  // metaprogram around it.
  struct Item {
    Node *node;
    const std::set<std::string> *params, *typeParams;
    const std::set<std::string> *metaParams = nullptr, *metaTypes = nullptr;
  };
  std::deque<std::set<std::string>> scopes;
  static const std::set<std::string> none;
  std::vector<Item> todo{{&root, &rootParams, &rootTypeParams}};
  while (!todo.empty()) {
    Item it = todo.back();
    todo.pop_back();
    Node &n = *it.node;
    const std::set<std::string> *params = it.params;
    const std::set<std::string> *typeParams = it.typeParams;
    const std::set<std::string> *metaParams = it.metaParams;
    const std::set<std::string> *metaTypes = it.metaTypes;
    if (n.kind == N::Quote && !metaParams) {
      metaParams = std::exchange(params, &none);
      metaTypes = std::exchange(typeParams, &none);
    } else if (n.kind == N::Splice && metaParams) {
      params = std::exchange(metaParams, nullptr);
      typeParams = std::exchange(metaTypes, nullptr);
    }
    // Inside a quoted `let theory` or `let model` in an exported
    // metaprogram, the theory's/model's own members stay unqualified (ADR
    // 0088, section 3).
    if (n.kind == N::Theory || n.kind == N::Model) {
      std::set<std::string> innerParams = *params;
      std::set<std::string> innerTypes = *typeParams;
      if (!n.text.empty()) {
        innerParams.insert(n.text);
        innerTypes.insert(n.text);
      }
      size_t start = n.kind == N::Model ? 1 : 0;
      for (size_t i = start; i < n.kids.size(); ++i) {
        if (!n.kids[i]->text.empty()) {
          innerParams.insert(n.kids[i]->text);
          innerTypes.insert(n.kids[i]->text);
        }
      }
      if (n.kind == N::Model && !n.kids.empty() && !n.kids[0]->text.empty()) {
        innerParams.insert(n.kids[0]->text);
        innerTypes.insert(n.kids[0]->text);
      }
      params = &scopes.emplace_back(std::move(innerParams));
      typeParams = &scopes.emplace_back(std::move(innerTypes));
    } else if (n.kind == N::Sig) {
      // A concept's contracts name its own requirements, not the module's
      // items of the same name: `valid m` in Map's `insert` is Map's
      // `valid`, which each instance meets, not Pia.Mem.Map.valid.
      std::set<std::string> inner = *params;
      for (const NodePtr &k : n.kids)
        if (k->kind == N::SigVal)
          inner.insert(k->text);
      params = &scopes.emplace_back(std::move(inner));
    } else {
      if (n.kind == N::Name && n.flags.empty() && members.count(n.text) &&
          !params->count(n.text))
        n.text = cat(module, ".", n.text);
      // An exported theory's function in an inlined body, `T.g x`, is the
      // module's, `M.T.g`, as it is in contracts (#964).
      // The parser reads `T.g` as a field of the name `T`.
      if (n.kind == N::Name && n.flags.empty() && theories.count(n.text) &&
          !params->count(n.text))
        n.text = cat(module, ".", n.text);
      // An exported theory's sort, `T.s`, is the module's too, as
      // `M.T.s` (ADR 0088), as its functions are in contracts.
      std::string head = n.text.substr(0, n.text.find('.'));
      if ((n.kind == N::TypeName || n.kind == N::TypeInst ||
           n.kind == N::SigInclude) &&
          (members.count(head) || theories.count(head)) &&
          !typeParams->count(head))
        n.text = cat(module, ".", n.text);
    }
    for (size_t i = n.kids.size(); i-- > 0;) {
      if (attributeWord(n, i) || unsafeWord(n, i))
        continue;
      // Only a name that would be qualified needs a scope of its own.
      const std::set<std::string> *inner = params, *innerTypes = typeParams;
      for (const std::string &b : boundAround(n, i)) {
        if (!members.count(b) && !theories.count(b))
          continue;
        if (!inner->count(b)) {
          std::set<std::string> with = *inner;
          with.insert(b);
          inner = &scopes.emplace_back(std::move(with));
        }
        if (!innerTypes->count(b)) {
          std::set<std::string> with = *innerTypes;
          with.insert(b);
          innerTypes = &scopes.emplace_back(std::move(with));
        }
      }
      todo.push_back(
          {n.kids[i].get(), inner, innerTypes, metaParams, metaTypes});
    }
  }
}

// `let t = type ...` or `let t = let (a : type) => type ...` as the type
// item `M.t`, whose constructors keep their names: they are reachable
// unqualified, and a clash with another constructor is an error, as for
// any two constructors (ADR 0039).
NodePtr importedType(const Node &shown, const std::string &module,
                     const std::set<std::string> &members, SourceLoc at) {
  auto item = makeNode(N::LetItem, at, cat(module, ".", shown.text));
  item->flags = shown.flags;  // `rec` (ADR 0047)
  item->add(makeNode(N::Params, at));
  item->add(makeNode(N::None, at));
  item->add(makeNode(N::Contracts, at));
  NodePtr value = clone(*shown.kids[0]);
  std::set<std::string> typeParams;
  if (value->kind == N::Lambda)
    for (const NodePtr &p : value->kids)
      if (p->kind == N::LParam && !p->kids.empty() &&
          p->kids[0]->kind == N::PVar)
        typeParams.insert(p->kids[0]->text);
  // Type and value parameters of a generic type appear as `Name` inside
  // `where` and `with` clauses (ADR 0087, ADR 0088), so keep them local.
  qualify(*value, module, members, typeParams, typeParams);
  item->add(std::move(value));
  relocate(*item, at);
  return item;
}

// `let f : (a : t) -> (b : u) -> r requires ... ensures ...` as the
// bodyless item `let M.f (a : t) (b : u) : r requires ... ensures ...`.
NodePtr importedFunction(const Node &val, const std::string &module,
                         const std::set<std::string> &members, SourceLoc at,
                         const std::string &where, Diagnostics &diags) {
  if (const Node *embedAttr = findSigEmbedAttr(val)) {
    if (!val.flags.empty() || !val.kids[2]->kids.empty() ||
        val.kids.size() > 3) {
      diags.error(at, cat("'", val.text, "' in ", where,
                          " has an invalid @embed interface entry"));
      return nullptr;
    }
    if (!parseInterfaceEmbedAttr(*embedAttr, diags))
      return nullptr;
    auto item = makeNode(N::LetItem, at, cat(module, ".", val.text));
    item->flags = cat("import from:", module);
    item->add(makeNode(N::Params, at));
    Node *ret = item->add(makeNode(N::RetAnnot, at));
    ret->add(clone(*val.kids[0]));
    Node *attrs = ret->add(makeNode(N::Attrs, at));
    attrs->add(clone(*embedAttr));
    item->add(makeNode(N::Contracts, at));
    item->add(makeNode(N::None, at));
    relocate(*item, at);
    return item;
  }
  auto item = makeNode(N::LetItem, at, cat(module, ".", val.text));
  item->flags = cat("import from:", module);
  // A lemma stays one: a call to it is a fact, proved in its module (#305).
  if (val.flags == "lemma")
    item->flags = cat("lemma ", item->flags);
  Node *params = item->add(makeNode(N::Params, at));
  const Node *type = val.kids[0]->kids[1].get();
  std::set<std::string> names;
  for (; type->kind == N::ArrowType; type = type->kids[1].get()) {
    const Node &dom = *type->kids[0];
    // `() -> t` takes nothing, as the module's `let f () : t` does
    // (#1109): its importers call it `f ()`.
    if (dom.text.empty() && params->kids.empty() && dom.kids.size() > 1 &&
        dom.kids[1]->kind == N::UnitType && dom.kids[0]->text.empty() &&
        type->kids[1]->kind != N::ArrowType) {
      params->add(makeNode(N::ParamUnit, at));
      continue;
    }
    if (dom.text.empty()) {
      diags.error(at, cat("'", val.text, "' in ", where,
                          " has an unnamed parameter; an interface names "
                          "its parameters, as in '(x : t) -> r'"));
      return nullptr;
    }
    names.insert(dom.text);
    Node *p = params->add(makeNode(N::Param, at, dom.text));
    p->flags = dom.flags; // `spec` (ADR 0058)
    Node *annot = p->add(makeNode(N::Annot, at));
    for (const NodePtr &k : dom.kids) annot->add(clone(*k));
    while (annot->kids.size() < 3) annot->add(makeNode(N::None, at));
  }
  // A value, `let n : u32`, is a function of no parameters to its
  // importers. A state, `let count : fixed u32`, is one to them too, which
  // has no bytes there: it says what the module's holds (ADR 0144, section
  // 2).
  if (listsState(val)) {
    item->flags = cat("import from:", module, " ", kForeignState);
    Node *ret = item->add(makeNode(N::RetAnnot, at));
    Node *annot = ret->add(makeNode(N::Annot, at));
    annot->add(makeNode(N::Modifiers, at, "mutable"));
    annot->add(clone(*type));
    annot->add(makeNode(N::None, at));
    ret->add(makeNode(N::Attrs, at));
    qualify(*ret, module, members, names);
    NodePtr invariant = clone(*val.kids[2]);
    qualify(*invariant, module, members, names);
    item->add(std::move(invariant));
    item->add(makeNode(N::Unit, at));
    relocate(*item, at);
    return item;
  }
  if (params->kids.empty() && !val.kids[0]->kids[0]->text.empty()) {
    diags.error(at, cat("'", val.text, "' in ", where, " is '",
                        val.kids[0]->kids[0]->text,
                        "'; an interface lists a module state as 'fixed'"));
    return nullptr;
  }
  Node *ret = item->add(makeNode(N::RetAnnot, at));
  Node *annot = ret->add(makeNode(N::Annot, at));
  annot->add(makeNode(N::Modifiers, at));
  annot->add(clone(*type));
  annot->add(makeNode(N::None, at));
  // `@collective(xs)` comes with the entry: an importer's calls gather
  // their arguments and run it once for the spread (ADR 0086). So do
  // `@reenters` and `@frame(n)`, which an importer's proofs read.
  Node *attrs = ret->add(makeNode(N::Attrs, at));
  if (val.kids.size() > 1 && val.kids[1]->kind == N::Attrs)
    for (const NodePtr &a : val.kids[1]->kids) {
      // `@changes(...)`: a caller's copies of those statics are stale after
      // the call (#1840).
      if (a->kind == N::Attribute &&
          (a->text == "collective" || a->text == "changes" ||
           a->text == "reads" || a->text == "reenters" ||
           a->text == "spreads" || a->text == "frame" ||
           a->text == "acquires" || a->text == "stores" ||
           a->text == "derived"))
        attrs->add(clone(*a));
      // `@trusted`: its module's proof of its contract may rest on a
      // trusted item, so callers' facts from it are trusted (ADR 0098).
      else if (a->kind == N::Attribute && a->text == "trusted")
        item->flags += " trusted";
      // `@one_task`: it may call a foreign function that is not known to be
      // safe to call from several tasks (docs/concurrency.md, section 3).
      else if (a->kind == N::Attribute && a->text == "one_task")
        item->flags += " one_task";
      // `@impure`: it may call a foreign function, whose answer may change
      // from call to call (ADR 0069).
      else if (a->kind == N::Attribute && a->text == "impure")
        item->flags += " impure";
      // `@blocking`: it may keep its thread waiting.
      else if (a->kind == N::Attribute && a->text == "blocking")
        item->flags += " blocking";
    }
  qualify(*params, module, members, names);
  qualify(*ret, module, members, names);
  NodePtr contracts = clone(*val.kids[2]);
  qualify(*contracts, module, members, names);
  item->add(std::move(contracts));
  // A shown value, `let n : u32 = 4096`, comes with its definition, which
  // importers' proofs and code use; there is nothing to link.
  if (params->kids.empty() && val.kids.size() > 3) {
    item->flags = cat("from:", module);
    NodePtr value = clone(*val.kids[3]);
    qualify(*value, module, members, names);
    item->add(std::move(value));
  } else {
    item->add(makeNode(N::Unit, at));
  }
  relocate(*item, at);
  return item;
}

// A node's kinds and texts, as a key: two signatures with the same shape
// have the same type.
std::string shape(const Node &root) {
  // Its own stack (#642); a null entry closes the node opened before it.
  std::string s;
  std::vector<const Node *> todo{&root};
  while (!todo.empty()) {
    const Node *n = todo.back();
    todo.pop_back();
    if (!n) {
      s += ")";
      if (todo.size() > 0)
        s += ",";
      continue;
    }
    s += cat(static_cast<int>(n->kind), ":", n->text, "(");
    todo.push_back(nullptr);
    for (auto k = n->kids.rbegin(); k != n->kids.rend(); ++k)
      todo.push_back(k->get());
  }
  return s;
}

std::optional<std::string> readFile(const std::string &path) {
  std::ifstream in(path, std::ios::binary);
  if (!in) return std::nullopt;
  std::stringstream buf;
  buf << in.rdbuf();
  return buf.str();
}

// Whether a sig entry's type takes a type parameter, `(t : type) -> ...`.
bool genericSig(const Node &val) {
  for (const Node *cur = val.kids[0]->kids[1].get(); cur->kind == N::ArrowType;
       cur = cur->kids[1].get())
    if (cur->kids[0]->kids.size() > 1 &&
        cur->kids[0]->kids[1]->kind == N::TypeKind)
      return true;
  return false;
}

// Whether `t` is the type `literal`, of text known while compiling (ADR
// 0145). A function that takes one is made for each, as a generic is for
// each type, so importers need its definition; and one that returns one is
// worked out where it is called.
bool literalType(const Node &t) {
  return t.kind == N::TypeName && t.text == "literal";
}

// Whether a sig entry takes or returns a literal, where `iface` lists no
// type of the module's own by that name.
bool literalSig(const Node &val, const Node &iface) {
  if (val.kids.empty() || val.kids[0]->kids.size() < 2)
    return false;
  for (const NodePtr &k : iface.kids)
    if (k->kind == N::SigType && k->text == "literal")
      return false;
  const Node *cur = val.kids[0]->kids[1].get();
  for (; cur->kind == N::ArrowType; cur = cur->kids[1].get())
    if (cur->kids[0]->kids.size() > 1 && literalType(*cur->kids[0]->kids[1]))
      return true;
  return literalType(*cur);
}

// Whether an item does, as literalSig.
bool literalItem(const Node &item) {
  if (item.kind != N::LetItem || item.kids.size() < 2)
    return false;
  auto typed = [](const Node &n) {
    return !n.kids.empty() && n.kids[0]->kids.size() > 1 &&
           literalType(*n.kids[0]->kids[1]);
  };
  for (const NodePtr &p : item.kids[0]->kids)
    if (p->kind == N::Param && typed(*p))
      return true;
  return item.kids[1]->kind == N::RetAnnot && typed(*item.kids[1]);
}

// Whether an item is a generic function, `let f (t : type) ...`.
bool genericItem(const Node &item) {
  if (item.kind != N::LetItem || item.kids.empty()) return false;
  for (const NodePtr &p : item.kids[0]->kids)
    if (p->kind == N::Param && !p->kids.empty() &&
        p->kids[0]->kids.size() > 1 && p->kids[0]->kids[1]->kind == N::TypeKind)
      return true;
  return false;
}

// Whether a model proves its theory's axioms: one whose spec functions are
// `extern` is foreign, and leaves them trusted (ADR 0102, section 6).
bool proves(const Node &model) {
  for (size_t i = 1; i < model.kids.size(); ++i) {
    const Node &m = *model.kids[i];
    if (m.kind != N::LetItem || m.kids.size() < 4)
      continue;
    const Node &body = *m.kids[3];
    if (body.kind == N::Apply && !body.kids.empty() &&
        body.kids[0]->kind == N::Name && body.kids[0]->text == "extern")
      return false;
  }
  return true;
}

bool hasWord(const std::string &flags, const std::string &word) {
  std::istringstream in(flags);
  std::string w;
  while (in >> w)
    if (w == word) return true;
  return false;
}

// Whether an item is a spec function, `let spec f ...`.
bool specItem(const Node &item) {
  return item.kind == N::LetItem && hasWord(item.flags, "spec");
}

// Whether a sig entry takes a function by value, `(p : u8 -> bool)`: a
// higher-order function, which has no code of its own, only the
// specialisations its callers make (ADR 0044), so importers need its
// definition (#1411). One taken `borrowed` is a reference, with one
// instance for every argument (ADR 0071).
bool hofSig(const Node &val) {
  if (val.kids.empty() || val.kids[0]->kids.size() < 2)
    return false;
  for (const Node *cur = val.kids[0]->kids[1].get(); cur->kind == N::ArrowType;
       cur = cur->kids[1].get()) {
    const Node &d = *cur->kids[0];
    if (d.kids.size() > 1 && d.kids[1]->kind == N::ArrowType &&
        !hasWord(d.kids[0]->text, "borrowed"))
      return true;
  }
  return false;
}

// Whether a type is `gen t`, a generator's result.
bool genType(const Node &t) {
  return t.kind == N::TypeApp && t.kids.size() == 2 &&
         t.kids[0]->kind == N::TypeName && t.kids[0]->text == "gen";
}

// Whether a sig entry is a generator, `(n : u32) -> gen u32` (#77). Its
// frame's size is known only from its body, so importers need the body.
bool generatorSig(const Node &val) {
  if (val.kids.empty() || val.kids[0]->kids.size() < 2)
    return false;
  const Node *cur = val.kids[0].get();
  while (cur->kids.size() > 1 && cur->kids[1]->kind == N::ArrowType)
    cur = cur->kids[1].get();
  const Node *last = cur->kids[1].get();
  if (last->kind == N::Annot && last->kids.size() > 1)
    last = last->kids[1].get();
  return genType(*last);
}

// Whether a sig entry has the attribute `@mark`.
bool sigSays(const Node &val, std::string_view mark) {
  if (val.kind != N::SigVal || val.kids.size() < 2 ||
      val.kids[1]->kind != N::Attrs)
    return false;
  for (const NodePtr &a : val.kids[1]->kids)
    if (a->kind == N::Attribute && a->text == mark)
      return true;
  return false;
}

// Whether a sig entry is a function that may suspend, marked `@suspends`
// (#77). A caller that waits on it keeps its locals in the caller's own
// frame, so importers need its body, as they do a generator's.
bool suspendsSig(const Node &val) { return sigSays(val, "suspends"); }

// A `spread` that this machine's threads run.
bool spreadsHere(const Node &n) {
  return n.kind == N::Spread &&
         std::none_of(n.kids[2]->kids.begin(), n.kids[2]->kids.end(),
                      [](const NodePtr &a) { return a->text == "place"; });
}

} // namespace

bool isReenters(const Node &n) {
  return n.kind == N::Attribute &&
         (n.text == "reenters" || n.text == "suspends");
}

void Suspending::add(const Node &iface) {
  for (const NodePtr &k : iface.kids) {
    if (k->kind != N::SigVal)
      continue;
    if (!sigSays(*k, mark_)) {
      plain_.insert(k->text);
      continue;
    }
    std::string types;
    for (const Node *a = k->kids[0]->kids[1].get(); a->kind == N::ArrowType;
         a = a->kids[1].get())
      if (a->kids[0]->kids.size() > 1)
        types += shape(*a->kids[0]->kids[1]);
    entries_[k->text].insert(std::move(types));
  }
}

bool Suspending::has(const Node &def) const {
  auto it = entries_.find(def.text);
  if (def.kind != N::LetItem || it == entries_.end())
    return false;
  if (all(def.text))
    return true;
  std::string types;
  for (const NodePtr &p : def.kids[0]->kids)
    if (p->kind == N::Param && !p->kids.empty() && p->kids[0]->kids.size() > 1)
      types += shape(*p->kids[0]->kids[1]);
  return it->second.contains(types);
}

namespace {

// Whether a sig entry is exported with its definition: a concept, a spec
// function, a generic or higher-order function (ADR 0039), a generator, one
// that may suspend, one of literals (ADR 0145), or one marked `@inline`.
bool inlinedSig(const Node &k, const Node &iface) {
  return k.kind == N::SigVal &&
         (k.flags == "meta" || k.flags == "spec" || genericSig(k) ||
          hofSig(k) || generatorSig(k) || suspendsSig(k) ||
          sigSays(k, "generic") || sigInline(k) || literalSig(k, iface));
}

// A metaprogram, concepts included, is exported with its definition,
// which importers run (ADR 0039): its expansion is their code.
bool metaprogramItem(const Node &item) {
  return item.kind == N::LetItem && hasWord(item.flags, "meta");
}

// The type a `drop` is for: `box` in `drop (t : type) (b : moved mutable box
// t)`. Its arguments say nothing of where the drop runs. Null if its last
// parameter has none.
const Node *droppedType(const Node &drop) {
  if (drop.kids.empty() || drop.kids[0]->kids.empty())
    return nullptr;
  const Node &param = *drop.kids[0]->kids.back();
  if (param.kids.empty() || param.kids[0]->kids.size() < 2)
    return nullptr;
  const Node *type = param.kids[0]->kids[1].get();
  while (type->kind == N::TypeApp && !type->kids.empty())
    type = type->kids[0].get();
  return type;
}

// Whether an item is an ordinary function, which a metaprogram may call
// at compile time (ADR 0097): a `let` with parameters that is not a
// metaprogram, spec function or lemma.
bool ordinaryFunction(const Node &item) {
  return item.kind == N::LetItem && !hasWord(item.flags, "meta") &&
         !hasWord(item.flags, "spec") && !hasWord(item.flags, "lemma") &&
         !hasWord(item.flags, "axiom") && !item.kids.empty() &&
         item.kids[0]->kind == N::Params && !item.kids[0]->kids.empty();
}

// The names a metaprogram's own code uses, outside its quotes but inside
// their splices: what it may call at compile time. A name inside a quote
// is the code it writes, which the importer resolves as before.
void callNames(const Node &n, std::set<std::string> &out, bool quoted) {
  // A concept's signature is code written too, not run.
  if (n.kind == N::Quote || n.kind == N::Sig)
    quoted = true;
  else if (n.kind == N::Splice)
    quoted = false;
  else if (!quoted && n.kind == N::Name && n.flags.empty())
    out.insert(n.text);
  for (const NodePtr &k : n.kids)
    if (k)
      callNames(*k, out, quoted);
}

// Names a metaprogram's call of a carried function through its module,
// `M.f`, outside quotes only, so the code its quotes write is unchanged. A
// name bound around the call is not the function (#1757).
void qualifyCalls(Node &n, const std::string &module,
                  const std::set<std::string> &names,
                  const std::set<std::string> &params, bool quoted) {
  // A concept's signature is code written too, not run.
  if (n.kind == N::Quote || n.kind == N::Sig)
    quoted = true;
  else if (n.kind == N::Splice)
    quoted = false;
  else if (!quoted && n.kind == N::Name && n.flags.empty() &&
           names.count(n.text) && !params.count(n.text))
    n.text = cat(module, ".", n.text);
  for (size_t i = 0; i < n.kids.size(); ++i) {
    std::set<std::string> inner;
    if (!quoted)
      for (const std::string &b : boundAround(n, i))
        if (names.count(b) && !params.count(b))
          inner.insert(b);
    if (!inner.empty())
      inner.insert(params.begin(), params.end());
    qualifyCalls(*n.kids[i], module, names, inner.empty() ? params : inner,
                 quoted);
  }
}

// Whether an item is a static, `let node.count : mutable u32 = 0` or a
// generic type's `let box.cache (t : type) : mutable ... = ...` (ADR 0120,
// section 2): a dotted name whose result is `mutable`, or atomic cells.
bool staticItem(const Node &item) {
  if (item.text.find('.') != std::string::npos && cellsItem(item))
    return true;
  return item.text.find('.') != std::string::npos && item.kids.size() >= 4 &&
         item.kids[1]->kind == N::RetAnnot && !item.kids[1]->kids.empty() &&
         item.kids[1]->kids[0]->kind == N::Annot &&
         !item.kids[1]->kids[0]->kids.empty() &&
         item.kids[1]->kids[0]->kids[0]->text.find("mutable") !=
             std::string::npos;
}

// A function whose result is a view, `: borrowed(m) view`, is exported
// with its definition when its interface entry says `@inline`, so
// importers expand the view it returns (ADR 0105, views as boxes).
bool viewResultItem(const Node &item) {
  if (item.kind != N::LetItem || item.kids.size() < 2 ||
      item.kids[1]->kind != N::RetAnnot || item.kids[1]->kids.empty())
    return false;
  bool found = false;
  preorder(*item.kids[1]->kids[0], [&](const Node &n) {
    if (n.kind == N::TypeName && n.text == "view" && n.kids.empty())
      found = true;
    return !found;
  });
  return found;
}

// Whether an item takes a function by value, as hofSig.
bool hofItem(const Node &item) {
  if (item.kind != N::LetItem || item.kids.empty())
    return false;
  for (const NodePtr &p : item.kids[0]->kids)
    if (p->kind == N::Param && !p->kids.empty() &&
        p->kids[0]->kind == N::Annot && p->kids[0]->kids.size() > 1 &&
        p->kids[0]->kids[1]->kind == N::ArrowType &&
        !hasWord(p->kids[0]->kids[0]->text, "borrowed"))
      return true;
  return false;
}

// Whether an item is a generator, as generatorSig.
bool generatorItem(const Node &item) {
  return item.kind == N::LetItem && item.kids.size() > 3 &&
         item.kids[1]->kind == N::RetAnnot && !item.kids[1]->kids.empty() &&
         item.kids[1]->kids[0]->kind == N::Annot &&
         item.kids[1]->kids[0]->kids.size() > 1 &&
         genType(*item.kids[1]->kids[0]->kids[1]);
}

bool inlinedItem(const Node &item) {
  return generatorItem(item) || genericItem(item) || metaprogramItem(item) ||
         specItem(item) || viewResultItem(item) || hofItem(item) ||
         literalItem(item);
}

// Whether a foreign declaration says calls of it may overlap.
bool declared(const Node &item, const char *mark) {
  if (item.kids.size() < 2 || item.kids[1]->kids.size() < 2)
    return false;
  for (const NodePtr &a : item.kids[1]->kids[1]->kids)
    if (a->kind == N::Attribute && a->text == mark)
      return true;
  return false;
}

// `wait e`, so the definition around it suspends.
bool waits(const Node &n) {
  return n.kind == N::Apply && n.kids.size() == 2 &&
         n.kids[0]->kind == N::Name && n.kids[0]->text == "wait";
}

// Module state (ADR 0120), `let s : mutable t = e`, or a static of a generic
// type, `let box.cache (t : type) : mutable T = e`.
bool stateItem(const Node &item) {
  if (metaprogramItem(item) || item.kids.size() < 4 ||
      item.kids[1]->kind != N::RetAnnot || item.kids[1]->kids.empty() ||
      item.kids[1]->kids[0]->kind != N::Annot ||
      item.kids[1]->kids[0]->kids[0]->text != "mutable")
    return false;
  return std::all_of(item.kids[0]->kids.begin(), item.kids[0]->kids.end(),
                     [](const NodePtr &p) {
                       return p->kind == N::Param && !p->kids.empty() &&
                              p->kids[0]->kids.size() > 1 &&
                              p->kids[0]->kids[1]->kind == N::TypeKind;
                     });
}

// The type that an alias's value applies, `cell` in `let ids = cell u64`.
std::optional<std::string> appliedType(const Node &value) {
  const Node *n = &value;
  while ((n->kind == N::Apply || n->kind == N::TypeApp) && !n->kids.empty())
    n = n->kids[0].get();
  if (n->kind == N::TypeName)
    return n->text;
  return dotted(*n);
}

// Whether an item is a state that every task shares.
bool sharedStateItem(const Node &item) {
  // A state that each thread has its own of, or that one uses at a time, is no
  // reason for a function to be one task's (ADR 0132, sections 7 and 9).
  if (item.kids.size() > 1 && item.kids[1]->kind == N::RetAnnot &&
      item.kids[1]->kids.size() > 1)
    for (const NodePtr &a : item.kids[1]->kids[1]->kids)
      if (a->kind == N::Attribute &&
          (a->text == "per_thread" || a->text == "locked"))
        return false;
  return stateItem(item);
}

// Whether `item` is a state whose theory in `program` has sides: tasks share
// it, and each takes only the steps of a side that it holds (ADR 0144).
bool sidedState(const Node &item, const Node &program) {
  if (!stateItem(item) || item.kids[1]->kind != N::RetAnnot)
    return false;
  const Node *t = item.kids[1]->kids[0]->kids[1].get();
  if (t->kind == N::TypeName && t->text == kNamesType)
    t = t->kids[0].get();
  size_t dot = t->text.rfind('.');
  return t->kind == N::TypeName && dot != std::string::npos &&
         std::any_of(program.kids.begin(), program.kids.end(),
                     [&](const NodePtr &k) {
                       return k->kind == N::Theory &&
                              k->text == t->text.substr(0, dot) &&
                              std::any_of(k->kids.begin(), k->kids.end(),
                                          [](const NodePtr &m) {
                                            return m->kind == N::SideItem;
                                          });
                     });
}

// Whether `n` may give another value each time it runs with the same
// operands, though it names no foreign function and no state: an atomic
// operation, which another task may come before, memory at an address, `unsafe
// view`, and what a GPU answers.
bool variesHere(const Node &n) {
  if (n.kind == N::Name)
    return n.text == "fence" || n.text == "unsafe" ||
           (n.text.starts_with("atomic_") && isCoreBuiltin(n.text));
  return n.kind == N::Attribute && n.text == "place";
}

// The prefix of the function that an operator calls on a type which defines
// it, as `=` calls `eq_<type>` (ADR 0064); null for any other operator.
const std::map<std::string, const char *> kTypeOperators = {
    {"=", "eq"},  {"<>", "eq"}, {"<", "lt"},  {"<=", "le"},
    {">", "gt"},  {">=", "ge"}, {"+", "add"}, {"-", "sub"},
    {"*", "mul"}, {"/", "div"}, {"%", "rem"}};
const char *typeOperator(const std::string &op) {
  auto it = kTypeOperators.find(op);
  return it == kTypeOperators.end() ? nullptr : it->second;
}

// Whether `item` is what the operator `op` calls on its first parameter's
// type: `eq_t (x : t) (y : t)`, or one that an import names `M.eq_t`.
bool definesOperator(const Node &item, const std::string &op) {
  const std::string &name = item.text;
  std::string prefix = op + "_";
  size_t at =
      name.compare(0, prefix.size(), prefix) == 0 ? 0 : name.find("." + prefix);
  if (at == std::string::npos)
    return false;
  auto last = [](const std::string &s) { return s.substr(s.rfind('.') + 1); };
  std::string type = last(name.substr(name.find(prefix, at) + prefix.size()));
  return std::any_of(item.kids[0]->kids.begin(), item.kids[0]->kids.end(),
                     [&](const NodePtr &p) {
                       return containsNode(*p, [&](const Node &n) {
                         return (n.kind == N::TypeName ||
                                 n.kind == N::TypeInst) &&
                                last(n.text) == type;
                       });
                     });
}

} // namespace

bool isOperatorFunction(const Node &item) {
  return std::any_of(
      kTypeOperators.begin(), kTypeOperators.end(),
      [&](const auto &op) { return definesOperator(item, op.second); });
}

namespace {

// The names an item uses, as names and as types.
void namesIn(const Node &root, std::set<std::string> &out,
             const std::set<std::string> &rootBound = {}) {
  // Its own stack (#642), each entry with the names bound around it.
  std::deque<std::set<std::string>> scopes;
  std::vector<std::pair<const Node *, const std::set<std::string> *>> todo{
      {&root, &rootBound}};
  while (!todo.empty()) {
    auto [np, bound] = todo.back();
    todo.pop_back();
    const Node &n = *np;
    if (n.kind == N::Theory || n.kind == N::Model) {
      std::set<std::string> inner = *bound;
      if (!n.text.empty())
        inner.insert(n.text);
      size_t start = n.kind == N::Model ? 1 : 0;
      for (size_t i = start; i < n.kids.size(); ++i)
        if (!n.kids[i]->text.empty())
          inner.insert(n.kids[i]->text);
      if (n.kind == N::Model && !n.kids.empty() && !n.kids[0]->text.empty())
        inner.insert(n.kids[0]->text);
      bound = &scopes.emplace_back(std::move(inner));
    } else if (((n.kind == N::Name && n.flags.empty()) ||
                n.kind == N::TypeName || n.kind == N::TypeInst ||
                n.kind == N::SigInclude) &&
               !bound->count(n.text)) {
      out.insert(n.text);
    }
    for (auto k = n.kids.rbegin(); k != n.kids.rend(); ++k)
      todo.push_back({k->get(), bound});
  }
}

// Whether two trees are the same but for locations and comments: an
// exported definition and what its interface's text parses back to.
bool sameShape(const Node &a0, const Node &b0) {
  // Its own stack of pairs to compare (#642).
  std::vector<std::pair<const Node *, const Node *>> todo{{&a0, &b0}};
  while (!todo.empty()) {
    auto [a, b] = todo.back();
    todo.pop_back();
    if (a->kind != b->kind || a->text != b->text || a->flags != b->flags)
      return false;
    std::vector<const Node *> x, y;
    for (const NodePtr &k : a->kids)
      if (k->kind != N::Comment)
        x.push_back(k.get());
    for (const NodePtr &k : b->kids)
      if (k->kind != N::Comment)
        y.push_back(k.get());
    if (x.size() != y.size())
      return false;
    for (size_t i = x.size(); i-- > 0;)
      todo.push_back({x[i], y[i]});
  }
  return true;
}

// The first offset in `n`'s subtree: where its text begins, since a node's
// own location may be its operator's.
uint32_t firstOffset(const Node &root) {
  uint32_t first = root.loc.offset;
  preorder(root, [&](const Node &n) {
    first = std::min(first, n.loc.offset);
    return true;
  });
  return first;
}

// Where an exported function's body begins, or 0 when its text needs no
// parentheses: a concept's `sig`, a type, an `extern`.
uint32_t bodyStart(const Node &item) {
  if (item.kind != N::LetItem || item.kids.size() < 4 || item.kids[0]->kids.empty())
    return 0;
  const Node &body = *item.kids[3];
  if (body.kind == N::Sig || body.kind == N::TypeValue || body.kind == N::None ||
      body.kind == N::Lambda)
    return 0;
  if (body.kind == N::Apply && !body.kids.empty() &&
      body.kids[0]->kind == N::Name && body.kids[0]->text == "extern")
    return 0;
  return firstOffset(body);
}

// The canonical text of a top-level item: its tokens from `start` up to
// `end`, on one line. On one line, nothing marks where the contracts end
// and the body begins, so `ensures r <==> p = f x = y` would read the body
// into the clause (#259): a function's body, from `body`, is parenthesised.
// `@source "file" "o:l:c ..."` before an exported definition in an artifact:
// each of its tokens by its offset `o` from where the definition begins, with
// the line and column it was written at in `file`. Importers place the
// definition at the import, and its code where it was written, so a debugger
// steps through a generic in its own file (#928). Positions are not part of
// the interface: InterfaceArtifact::identity leaves the line out.
std::string
sourcePositions(std::string_view file,
                const std::vector<std::pair<size_t, SourceLoc>> &positions) {
  if (file.empty() || positions.empty())
    return "";
  std::string out = "@source \"";
  for (char c : file) {
    if (c == '"' || c == '\\')
      out += '\\';
    out += c;
  }
  out += "\" \"";
  for (size_t i = 0; i < positions.size(); ++i) {
    const auto &[offset, loc] = positions[i];
    if (i)
      out += ' ';
    out += cat(offset, ":", loc.line, ":", loc.column);
  }
  return cat(out, "\"\n");
}

// The file and positions of an `@source` item, as sourcePositions writes
// them, sorted by offset; no positions when it does not read as one.
struct Positions {
  std::string file;
  std::vector<std::array<uint32_t, 3>> at; // offset, line, column
};

std::string unquote(std::string_view s) {
  std::string out;
  if (s.size() < 2)
    return out;
  for (size_t i = 1; i + 1 < s.size(); ++i) {
    if (s[i] == '\\' && i + 2 < s.size())
      ++i;
    out += s[i];
  }
  return out;
}

Positions readPositions(const Node &attr) {
  Positions p;
  if (attr.kids.size() != 2)
    return p;
  p.file = unquote(attr.kids[0]->text);
  std::istringstream in(unquote(attr.kids[1]->text));
  std::string entry;
  while (in >> entry) {
    std::array<uint32_t, 3> e{};
    if (std::sscanf(entry.c_str(), "%u:%u:%u", &e[0], &e[1], &e[2]) != 3)
      return {};
    p.at.push_back(e);
  }
  std::sort(p.at.begin(), p.at.end());
  return p;
}

// Places an imported definition at the import `at`, as relocate does, with
// each node's origin where `positions` says its token was written. `base` is
// where the definition begins in its artifact, which its nodes' offsets
// still count from.
void relocate(Node &root, SourceLoc at, uint32_t base,
              const Positions &positions) {
  if (positions.at.empty())
    return relocate(root, at);
  preorder(root, [&](Node &n) {
    uint32_t origin = 0;
    if (n.loc.offset >= base) {
      std::array<uint32_t, 3> key{n.loc.offset - base, UINT32_MAX, UINT32_MAX};
      auto it = std::upper_bound(positions.at.begin(), positions.at.end(), key);
      if (it != positions.at.begin()) {
        --it;
        origin = addSourceOrigin({positions.file, (*it)[1], (*it)[2]});
      }
    }
    n.loc = at;
    n.loc.origin = origin;
    return true;
  });
}

// Each token's offset in the text, with where it was written, goes in
// `positions` when it is given.
std::string
canonicalItem(const std::vector<Token> &tokens, uint32_t start, uint32_t end,
              uint32_t body = 0,
              std::vector<std::pair<size_t, SourceLoc>> *positions = nullptr,
              const std::map<uint32_t, std::string> &replacements = {}) {
  // The body's `=`: the last one before the body begins.
  uint32_t eq = 0;
  bool found = false;
  for (const Token &t : tokens)
    if (body && t.kind == K::Eq && t.loc.offset >= start && t.loc.offset < body) {
      eq = t.loc.offset;
      found = true;
    }
  auto nextIsBody = [&](const Token &t, uint32_t) {
    return found && t.loc.offset == eq;
  };
  std::string out;
  const Token *prev = nullptr;
  bool opened = false;
  bool sawSep = false;
  int blockDepth = 0;
  for (const Token &t : tokens) {
    if (t.kind == K::Eof || t.loc.offset >= end) break;
    if (t.loc.offset < start)
      continue;
    if (t.kind == K::Sep) {
      sawSep = true;
      continue;
    }
    if (t.kind == K::End && blockDepth > 0)
      --blockDepth;
    // The `=` before the body starts a line, where the parser ends the
    // contracts, as it does in the source.
    if (body && !opened && t.kind == K::Eq && nextIsBody(t, body)) {
      out += "\n";
      opened = true;
      prev = nullptr;
    }
    // `reads` is a keyword only first on its line (ADR 0060). Inside a
    // quoted `sig ... end` or `struct ... end` (ADR 0088), keep line breaks
    // before items and `end` so they parse back identically.
    if (prev &&
        (t.kind == K::Reads ||
         (blockDepth > 0 && sawSep &&
          (t.kind == K::Let || t.kind == K::Requires || t.kind == K::Ensures ||
           t.kind == K::End || t.kind == K::SpliceIdent ||
           t.kind == K::SpliceOpen)) ||
         (blockDepth > 0 && t.kind == K::Attr && t.text == "@refutable")))
      out += "\n  ";
    else if (prev && prev->loc.offset + prev->text.size() != t.loc.offset)
      out += " ";
    if (positions)
      positions->push_back({out.size(), t.loc});
    auto rep = replacements.find(t.loc.offset);
    out += rep != replacements.end() ? rep->second : t.text;
    if (t.kind == K::Sig || t.kind == K::Struct)
      ++blockDepth;
    sawSep = false;
    prev = &t;
  }
  return cat(out, "\n");
}

// The names this file's imports bring in, written as importers can read
// them (#977): an artifact is read where this file's `import M.I { f }`
// and `import M.I as X` mean nothing, so `f` is written `M.f` and `X.g`
// is written `M.g`. Keyed by each token's offset, as canonical takes them.
// No binding shadows an imported name (ADR 0022), so a name is the import
// unless it is a field, `r.f`, or a label: `{ f : t }`, or one of
// labelOffsets.
struct ImportNames {
  std::map<std::string, std::string> unqualified; // `f` -> `M.f`
  std::map<std::string, std::string> aliases;     // `X` -> `M`
};

ImportNames importNames(const Node &program) {
  ImportNames names;
  for (const NodePtr &item : program.kids) {
    if (item->kind != N::Import)
      continue;
    size_t dot = item->text.rfind('.');
    if (dot == std::string::npos)
      continue;
    std::string module = item->text.substr(0, dot);
    for (const NodePtr &k : item->kids) {
      if (k->kind != N::Name)
        continue;
      if (k->flags == "as")
        names.aliases[k->text] = module;
      else
        names.unqualified[k->text] = cat(module, ".", k->text);
    }
  }
  return names;
}

// Where `program` writes a label before an `=`, by offset, each with its
// text: a field of a record, `{ f = e }`, or of a record pattern, and a named
// argument. Only the tree tells it from the name in `f = e`, which compares
// (#2362). A tuple's fields have no text of their own, and stand where their
// values do, so a reader compares the text too.
std::map<uint32_t, std::string> labelOffsets(const Node &program) {
  std::map<uint32_t, std::string> out;
  preorder(program, [&](const Node &n) {
    if (n.kind == N::FieldInit || n.kind == N::PField || n.kind == N::NamedArg)
      out.emplace(n.loc.offset, n.text);
    return true;
  });
  return out;
}

std::map<uint32_t, std::string>
qualifiedImports(const Node &program, const ImportNames &names,
                 const std::vector<Token> &tokens) {
  const auto &[unqualified, aliases] = names;
  std::map<uint32_t, std::string> out;
  if (unqualified.empty() && aliases.empty())
    return out;
  const std::map<uint32_t, std::string> labels = labelOffsets(program);
  // The nearest token before (step -1) or after (step 1) `tokens[i]`.
  auto neighbour = [&](size_t i, int step) -> const Token * {
    for (size_t j = i + step; j < tokens.size(); j += step) {
      if (tokens[j].kind == K::Eof)
        return nullptr;
      if (tokens[j].kind != K::Sep)
        return &tokens[j];
    }
    return nullptr;
  };
  for (size_t i = 0; i < tokens.size(); ++i) {
    const Token &t = tokens[i];
    if (t.kind != K::Ident)
      continue;
    const Token *prev = i ? neighbour(i, -1) : nullptr;
    // A field, `m.keys`, follows its dot at once; the dot that ends a
    // quantifier's binders, `forall (z : k). f z`, is followed by a space,
    // and the name after it is an ordinary one.
    if (prev && (prev->kind == K::Dot || prev->kind == K::QDot) &&
        prev->loc.offset + prev->text.size() == t.loc.offset)
      continue;
    const Token *next = neighbour(i, 1);
    std::string name(t.text);
    if (next && next->kind == K::Dot) {
      if (auto a = aliases.find(name); a != aliases.end())
        out[t.loc.offset] = a->second;
      else if (auto u = unqualified.find(name); u != unqualified.end())
        out[t.loc.offset] = u->second; // A theory's `T.f`, or a state's `s.f`.
      continue;
    }
    if (next && next->kind == K::Colon)
      continue;
    if (auto l = labels.find(t.loc.offset);
        l != labels.end() && l->second == name)
      continue;
    if (auto u = unqualified.find(name); u != unqualified.end())
      out[t.loc.offset] = u->second;
  }
  return out;
}

// `n` with every name written as qualifiedImports writes it, and each
// dotted name as one Name, so that a definition and what its qualified
// text parses back to compare the same (#259, #977).
void qualifyNames(Node &n, const ImportNames &names) {
  auto full = [&](const std::string &d) {
    if (auto u = names.unqualified.find(d); u != names.unqualified.end())
      return u->second;
    for (const auto &[alias, module] : names.aliases)
      if (d.size() > alias.size() && d.compare(0, alias.size(), alias) == 0 &&
          d[alias.size()] == '.')
        return module + d.substr(alias.size());
    const size_t dot = std::min(d.find('.'), d.size());
    if (auto u = names.unqualified.find(d.substr(0, dot));
        u != names.unqualified.end())
      return u->second + d.substr(dot);
    return d;
  };
  preorder(n, [&](Node &m) {
    if (m.kind == N::TypeName || (m.kind == N::Name && m.flags.empty())) {
      m.text = full(m.text);
      return true;
    }
    if (m.kind == N::Field)
      if (auto d = dotted(m)) {
        m.kind = N::Name;
        m.text = full(*d);
        m.kids.clear();
        return false;
      }
    return true;
  });
}

} // namespace

// What trustedContracts, oneTaskFunctions, impureFunctions and
// blockingFunctions look for: they follow the same uses from different
// functions.
enum class Seek { Trust, OneTask, Impure, Blocking };
static std::map<std::string, std::string> reaching(const Node &resolved,
                                                   Seek seek) {
  const bool oneTask = seek != Seek::Trust;
  // The theories whose axioms no model proved: a local one with axioms and
  // no `let model`, or an import its interface marks `@trusted`.
  std::set<std::string> theories;
  for (const NodePtr &item : resolved.kids) {
    if (item->kind != N::Theory || oneTask)
      continue;
    if (hasWord(item->flags, "imported")) {
      if (hasWord(item->flags, "trusted"))
        theories.insert(item->text);
      continue;
    }
    bool axioms = false, modelled = false;
    for (const NodePtr &m : item->kids)
      if (m->kind == N::LetItem && hasWord(m->flags, "axiom"))
        axioms = true;
    for (const NodePtr &other : resolved.kids)
      if (other->kind == N::Model && !other->kids.empty() &&
          other->kids[0]->text == item->text && proves(*other))
        modelled = true;
    if (axioms && !modelled)
      theories.insert(item->text);
  }
  auto ofTheory = [&](const std::string &name) -> const std::string * {
    for (const std::string &t : theories)
      if (name == t ||
          (name.size() > t.size() && name.compare(0, t.size(), t) == 0 &&
           name[t.size()] == '.'))
        return &t;
    return nullptr;
  };
  // Each function's own trusted item, and the names it uses. Overloads
  // share a name, so one trusted overload marks them all.
  // The definitions: the program's items, and those a metaprogram quotes
  // with a name as written, such as each `let max` of `order_family`,
  // whose expansions are what the interface exports.
  std::vector<const Node *> defs;
  for (const NodePtr &item : resolved.kids) {
    if (item->kind != N::LetItem)
      continue;
    if (!metaprogramItem(*item)) {
      defs.push_back(item.get());
      continue;
    }
    preorder(*item->kids.back(), [&](const Node &n) {
      if (n.kind == N::LetItem && !n.text.empty())
        defs.push_back(&n);
      return true;
    });
  }
  // A quoted definition whose name is spliced, `let $n ...`, is keyed by
  // where it is: what it expands to is named only when the metaprogram runs.
  // A generic is keyed apart from its name's other overloads, which are
  // proved on their own: `f<>`. A use of `f` may be either.
  auto keyOf = [](const Node &item) {
    if (item.text[0] == '$')
      return cat("$", item.loc.offset);
    return genericItem(item) ? cat(item.text, "<>") : item.text;
  };
  std::map<std::string, std::string> why;
  std::map<std::string, std::set<std::string>> uses;
  std::vector<std::string> walkers;
  std::map<std::string, std::set<std::string>> constrained;
  std::map<std::string, std::set<std::string>> operators;
  // A definition that states no contract has its entry's, which may name a
  // state that its text does not.
  std::map<const Node *, const Node *> entries;
  Diagnostics ignored;
  for (const InheritedContract &h : inheritedContracts(resolved, ignored))
    entries[resolved.kids[h.item].get()] = h.entry;
  for (const Node *item : defs) {
    std::string &w = why[keyOf(*item)];
    if (seek == Seek::Impure && hasWord(item->flags, "impure"))
      w = cat("'", item->text, "', which its module says is impure");
    if (seek == Seek::Blocking && hasWord(item->flags, "blocking"))
      w = cat("'", item->text, "', which its module says may block");
    if (oneTask && seek != Seek::Blocking && hasWord(item->flags, "one_task"))
      w = cat("'", item->text, "', which its module keeps to one task");
    if (oneTask && seek != Seek::Blocking && w.empty() &&
        sharedStateItem(*item) && !sidedState(*item, resolved))
      w = cat("the module state '", item->text, "'");
    // Other tasks, or an earlier call, may have changed what these hold
    // (#2305, #2308).
    if (seek == Seek::Impure && w.empty()) {
      if (stateItem(*item) || cellsItem(*item))
        w = cat("the module state '", item->text, "'");
      else if (containsNode(*item, variesHere))
        w = cat("an atomic, 'unsafe' or a GPU in '", item->text, "'");
    }
    if (!oneTask && w.empty() && hasWord(item->flags, "trusted"))
      w = cat("the contract of '", item->text, "', which its module trusts");
    if (w.empty() && item->kids.size() > 3) {
      const Node &body = *item->kids[3];
      if (body.kind == N::Apply && !body.kids.empty() &&
          body.kids[0]->kind == N::Name && body.kids[0]->text == "extern" &&
          !(oneTask && specItem(*item)) &&
          !(seek == Seek::OneTask &&
            (declared(*item, "threadsafe") || declared(*item, "serial"))) &&
          !(seek == Seek::Blocking && !declared(*item, "blocking")))
        w = cat("the extern '", item->text, "'");
    }
    // A generic's proof over sorts takes its concepts' laws and
    // requirement contracts as axioms, which the use check proves at each
    // type that meets them (ADR 0043): an instance rests on those proofs,
    // and so on the functions that meet the requirements, which its text
    // never names. Each `where` on a type parameter names its concepts.
    if (genericItem(*item))
      for (const NodePtr &p : item->kids[0]->kids)
        if (p->kind == N::Param && !p->kids.empty() &&
            p->kids[0]->kids.size() > 2 &&
            p->kids[0]->kids[1]->kind == N::TypeKind &&
            p->kids[0]->kids[2]->kind != N::None)
          namesIn(*p->kids[0]->kids[2], constrained[keyOf(*item)]);
    preorder(*item, [&](const Node &n) {
      if (!w.empty() || oneTask)
        return false;
      // A lowering may not be proved to refine the body (ADR 0065).
      if (n.kind == N::Attribute && n.text == "lower") {
        w = cat("the lowering of '", item->text, "'");
        return false;
      }
      if (n.kind == N::Assume) {
        w = cat("the 'assume' at line ", n.loc.line);
        return false;
      }
      if (auto d = dotted(n))
        if (const std::string *t = ofTheory(*d)) {
          w = cat("the theory '", *t, "', which no model proved");
          return false;
        }
      return true;
    });
    // One that waits is checked by itself, so its callers are not told.
    if (seek == Seek::Blocking &&
        (allowsBlocking(*item) || containsNode(*item, waits)))
      continue;
    std::set<std::string> &used = uses[keyOf(*item)];
    namesIn(*item, used);
    if (auto e = entries.find(item); e != entries.end())
      namesIn(*e->second->kids[2], used);
    // A static, `node.count`, is a field of a name until it is resolved.
    preorder(*item, [&](const Node &n) {
      if (n.kind == N::Field)
        if (auto name = dotted(n))
          used.insert(std::move(*name));
      return true;
    });
    // An imported generic names its own module's items by their last names
    // (#2082).
    if (size_t at = item->flags.find("from:"); at != std::string::npos) {
      std::string from = item->flags.substr(at + 5);
      from = from.substr(0, from.find(' '));
      std::set<std::string> own;
      for (const std::string &n : used)
        own.insert(cat(from, ".", n));
      used.merge(own);
    }
    preorder(*item, [&](const Node &n) {
      if (n.kind == N::Binary)
        if (const char *op = typeOperator(n.text))
          operators[keyOf(*item)].insert(op);
      return true;
    });
    // A walk over a container, `for x in m`, calls the functions that m's
    // type's module gives it (ADR 0105), which its text never names.
    if (containsNode(*item, [](const Node &n) {
          return n.kind == N::For && n.kids.size() > 1 &&
                 n.kids[1]->kind != N::Range;
        }))
      walkers.push_back(keyOf(*item));
  }
  // A name's last part, which is all that is matched where the module of
  // what a program calls is not known from its text.
  auto baseOf = [](const std::string &name) {
    return name.substr(name.rfind('.') + 1);
  };
  // `x = y` on a type of the program calls its `eq_<type>` (#1791). The
  // operands' types are not known here, so an operator uses the function
  // of every type that defines it.
  // Which definitions define each operator is worked out once per
  // operator, not once per function that uses it (#1803).
  std::map<std::string, std::vector<const Node *>> definers;
  auto operatorUses = [&](const std::string &key, const std::string &op) {
    auto [d, fresh] = definers.try_emplace(op);
    if (fresh)
      for (const Node *item : defs)
        if (definesOperator(*item, op))
          d->second.push_back(item);
    for (const Node *item : d->second)
      uses[key].insert(item->text);
  };
  for (const auto &[key, ops] : operators)
    for (const std::string &op : ops)
      operatorUses(key, op);
  // m's type is not known here, so a walk uses every definition of each
  // walk function, local or imported: never fewer than it calls (#1047).
  for (const std::string &key : walkers)
    for (const Node *item : defs) {
      std::string base = baseOf(item->text);
      for (const char *walk : {"begin", "more", "item", "advance", "left"})
        if (base == walk)
          uses[key].insert(item->text);
    }
  // The requirements of each concept, its `include`s' too, by name.
  std::map<std::string, const Node *> concepts;
  for (const NodePtr &item : resolved.kids)
    if (item->kind == N::LetItem && hasWord(item->flags, "meta") &&
        item->kids.size() > 3 && item->kids[3]->kind == N::Sig)
      concepts[baseOf(item->text)] = item.get();
  std::function<void(const std::string &, std::set<std::string> &,
                     std::set<std::string> &)>
      requirements = [&](const std::string &conceptName,
                         std::set<std::string> &seen,
                         std::set<std::string> &out) {
        auto c = concepts.find(baseOf(conceptName));
        if (c == concepts.end() || !seen.insert(c->first).second)
          return;
        for (const NodePtr &r : c->second->kids[3]->kids) {
          if (r->kind == N::SigVal)
            out.insert(r->text);
          else if (r->kind == N::SigInclude)
            requirements(r->text, seen, out);
        }
      };
  // The type a generic is used at is not known here either, so it uses
  // every definition named as one of its concepts' requirements.
  for (auto &[key, names] : constrained) {
    std::set<std::string> seen, required;
    for (const std::string &n : names)
      requirements(n, seen, required);
    for (const Node *item : defs)
      if (required.count(baseOf(item->text)))
        uses[key].insert(item->text);
  }
  // A value's drop runs where its owner's scope ends, or where another
  // value replaces it, with no call in the text (#1731). A value's type is
  // not known here either, but a definition that owns one names its type, a
  // type or constructor that holds it, or a function that takes or gives
  // it, so it uses the drop of every type it reaches that way.
  std::map<std::string, std::set<std::string>> holds, dropsOf, signature;
  // What `let ids = cell u64` names, so that its drop is `cell`'s too.
  std::map<std::string, std::string> aliasOf;
  for (const Node *item : defs) {
    if (item->kids.size() > 3 && item->kids[0]->kids.empty()) {
      const Node *value = item->kids[3].get();
      if (value->kind == N::TypeValue && value->flags == "alias")
        value = value->kids[0].get();
      if (value->kind != N::TypeValue)
        if (auto name = appliedType(*value))
          aliasOf[baseOf(item->text)] = baseOf(*name);
    }
    if (item->kids.size() > 3) {
      const Node *value = item->kids[3].get();
      if (value->kind == N::Lambda && !value->kids.empty())
        value = value->kids.back().get();
      if (value->kind == N::TypeValue) {
        std::string type = baseOf(item->text);
        std::set<std::string> names;
        namesIn(*value, names);
        for (const std::string &n : names)
          holds[type].insert(baseOf(n));
        for (const NodePtr &k : value->kids)
          if (k->kind == N::Variants)
            for (const NodePtr &c : k->kids)
              holds[baseOf(c->text)].insert(type);
        continue;
      }
    }
    std::set<std::string> names;
    namesIn(*item->kids[0], names);
    namesIn(*item->kids[1], names);
    for (const std::string &n : names)
      signature[baseOf(item->text)].insert(baseOf(n));
    const Node *type =
        baseOf(item->text) == "drop" ? droppedType(*item) : nullptr;
    if (!type)
      continue;
    dropsOf[baseOf(type->text)].insert(item->text);
  }
  for (const auto &[name, drops] : std::map(dropsOf)) {
    std::set<std::string> seen{name};
    for (auto a = aliasOf.find(name);
         a != aliasOf.end() && seen.insert(a->second).second;
         a = aliasOf.find(a->second))
      dropsOf[a->second].insert(drops.begin(), drops.end());
  }
  if (!dropsOf.empty())
    for (auto &[key, used] : uses) {
      std::set<std::string> reached;
      std::vector<std::string> todo;
      auto reach = [&](const std::string &name) {
        if (reached.insert(name).second)
          todo.push_back(name);
      };
      for (const std::string &u : used) {
        reach(baseOf(u));
        if (auto g = signature.find(baseOf(u)); g != signature.end())
          for (const std::string &n : g->second)
            reach(n);
      }
      while (!todo.empty()) {
        auto h = holds.find(todo.back());
        todo.pop_back();
        if (h != holds.end())
          for (const std::string &n : h->second)
            reach(n);
      }
      for (const auto &[type, drops] : dropsOf)
        if (reached.count(type))
          used.insert(drops.begin(), drops.end());
    }
  // A type's `with` clause or `@derive` runs a metaprogram after the interfaces
  // are written, and what it makes, under names it computes, is not here to
  // read: where there is one, a call of a function this program does not
  // define may be a call of what it made (ADR 0088, section 3).
  // One that a metaprogram quotes counts only if this program may run that
  // metaprogram: if any text outside the metaprograms, or in one it runs,
  // is its name. An interface's entry or an import only lists it.
  // The prelude's own derives call nothing but a type's operators, so what
  // they make may be called from any task if those may.
  std::multimap<std::string, const Node *> metas;
  std::set<std::string> metaNames;
  for (const NodePtr &item : resolved.kids)
    if (metaprogramItem(*item))
      metaNames.insert(baseOf(item->text));
  auto preludeDerive = [&](const Node &derive) {
    static const std::set<std::string> names = {"eq", "ord", "add", "scale",
                                                "bounds"};
    return !derive.kids.empty() &&
           std::all_of(derive.kids.begin(), derive.kids.end(),
                       [&](const NodePtr &k) {
                         return k->kind == N::Name && names.count(k->text) &&
                                !metaNames.count("derive_" + k->text);
                       });
  };
  auto derives = [&](const Node &item) {
    return containsNode(item, [&](const Node &n) {
      return (n.kind == N::TypeValue && n.kids.size() > 3) ||
             (n.kind == N::Attribute && n.text == "derive" &&
              !(oneTask && preludeDerive(n)));
    });
  };
  std::vector<const Node *> run;
  for (const NodePtr &item : resolved.kids)
    if (metaprogramItem(*item))
      metas.emplace(baseOf(item->text), item.get());
    else
      run.push_back(item.get());
  bool derived = false;
  while (!derived && !run.empty()) {
    const Node *item = run.back();
    run.pop_back();
    derived = derives(*item);
    preorder(*item, [&](const Node &n) {
      if (n.kind == N::Import)
        return false;
      if (n.kind == N::SigVal)
        return true;
      auto [from, to] = metas.equal_range(baseOf(n.text));
      for (auto it = from; it != to; ++it)
        run.push_back(it->second);
      metas.erase(from, to);
      return true;
    });
  }
  // The first function an item calls that the program does not define. Its
  // lambdas are its own, and their bodies are read too. A parameter may be a
  // function that a metaprogram made, so a call of one counts.
  auto undefinedCall = [&](const Node &item) {
    std::set<std::string> local;
    preorder(item, [&](const Node &n) {
      if (n.kind == N::LetIn && n.kids.size() > 3 &&
          n.kids[3]->kind == N::Lambda)
        local.insert(n.text);
      return true;
    });
    std::string found;
    preorder(item, [&](const Node &n) {
      if (!found.empty())
        return false;
      if (n.kind == N::Apply && !n.kids.empty() && n.kids[0]->kind == N::Name &&
          n.kids[0]->flags.empty() && !why.count(n.kids[0]->text) &&
          !local.count(n.kids[0]->text) && !isCoreBuiltin(n.kids[0]->text) &&
          !isBuiltinTypeName(n.kids[0]->text))
        found = n.kids[0]->text;
      return true;
    });
    return found;
  };
  // Whether a metaprogram of the program may define the operator `op` of a
  // type, under a name it computes: `concat "eq_" (name t)`.
  auto metaMakes = [&](const std::string &op) {
    return std::any_of(
        resolved.kids.begin(), resolved.kids.end(), [&](const NodePtr &item) {
          return metaprogramItem(*item) &&
                 containsNode(*item, [&](const Node &n) {
                   return n.kind == N::StringLit &&
                          n.text.find(op + "_") != std::string::npos;
                 });
        });
  };
  for (const NodePtr &item : resolved.kids) {
    if (item->kind != N::LetItem || metaprogramItem(*item))
      continue;
    std::string call = undefinedCall(*item);
    // `eq_t`, made by @derive(eq), compares t's fields.
    if (!call.empty())
      operatorUses(keyOf(*item), "eq");
    std::string &w = why[item->text];
    if (!derived || !w.empty())
      continue;
    if (!call.empty())
      w = cat("'", call, "', which a metaprogram may make");
    for (const std::string &op : operators[keyOf(*item)])
      if (w.empty() && metaMakes(op))
        w = cat("'", op, "_...', which a metaprogram may make");
  }
  for (bool changed = true; changed;) {
    changed = false;
    for (auto &[name, used] : uses) {
      std::string &w = why[name];
      if (!w.empty())
        continue;
      for (const std::string &u : used)
        for (const std::string &key : {u, cat(u, "<>")}) {
          auto it = why.find(key);
          if (!w.empty() || key == name || it == why.end() ||
              it->second.empty())
            continue;
          w = cat(oneTask ? "'" : "the contract of '", u, "'");
          changed = true;
        }
    }
  }
  std::map<std::string, std::string> out;
  std::string spliced;
  for (auto &[name, w] : why) {
    if (w.empty())
      continue;
    if (name[0] == '$')
      spliced = w;
    else if (name.size() < 2 || name.compare(name.size() - 2, 2, "<>") != 0)
      out.emplace(name, w);
  }
  // An export with no definition but a generic one is an instance of it.
  // One no definition here names at all is made by a metaprogram under a
  // spliced name, and is trusted if any such quoted definition may be.
  for (const NodePtr &item : resolved.kids) {
    if (item->kind != N::Interface)
      continue;
    for (const NodePtr &k : item->kids) {
      if (k->kind != N::SigVal || !k->flags.empty() || why.count(k->text))
        continue;
      auto generic = why.find(cat(k->text, "<>"));
      if (generic != why.end()) {
        if (!generic->second.empty())
          out.emplace(k->text, generic->second);
      } else if (!spliced.empty()) {
        out.emplace(k->text, spliced);
      }
    }
  }
  return out;
}

std::map<std::string, std::string> trustedContracts(const Node &resolved) {
  return reaching(resolved, Seek::Trust);
}

std::map<std::string, std::string> oneTaskFunctions(const Node &resolved) {
  return reaching(resolved, Seek::OneTask);
}

std::map<std::string, std::string> impureFunctions(const Node &resolved) {
  return reaching(resolved, Seek::Impure);
}

std::map<std::string, std::string> blockingFunctions(const Node &resolved) {
  return reaching(resolved, Seek::Blocking);
}

bool allowsLint(const Node &item, std::string_view name) {
  if (item.kids.size() < 2 || item.kids[1]->kids.size() < 2)
    return false;
  for (const NodePtr &a : item.kids[1]->kids[1]->kids)
    if (a->kind == N::Attribute && a->text == "allow")
      for (const NodePtr &k : a->kids)
        if (k->text == name)
          return true;
  return false;
}

bool allowsBlocking(const Node &item) { return allowsLint(item, "blocking"); }

namespace {

struct EffectDef {
  std::set<std::string> names;  // the names it uses, in full
  std::set<std::string> bases;  // those known by their last part alone
  std::set<std::string> claims; // those only its contracts use
  StaticEffects does;
  bool generic = false;
};
struct EffectGraph {
  std::vector<EffectDef> defs;
  std::map<std::string, std::vector<size_t>> byName;
  std::vector<size_t> metas;
};

void merge(StaticEffects &into, const StaticEffects &from) {
  into.changes.insert(from.changes.begin(), from.changes.end());
  into.reads.insert(from.reads.begin(), from.reads.end());
  into.reenters |= from.reenters;
  into.spreads |= from.spreads;
}

// What each definition may do to its caller's statics (#1840), named by the
// module that owns them. A definition may do what anything it names may do, so
// the names are followed to a fixpoint. A type stands for its drops,
// which run where no text says so, and what a concept requires or a walk
// calls for every definition of that name in any module, since the types
// are not known here. IRGen, which knows what each
// call means, checks the marks against what it finds (checkStaticMarks).
EffectGraph effectGraph(const Node &resolved) {
  auto baseOf = [](const std::string &name) {
    return name.substr(name.rfind('.') + 1);
  };
  std::string module;
  std::map<std::string, std::string> statics; // as named here, and in full
  for (const NodePtr &item : resolved.kids) {
    if (item->kind == N::ModuleHeader)
      module = item->text;
    if (item->kind == N::LetItem && staticItem(*item) && genericItem(*item))
      statics[item->text] = item->flags.find("from:") != std::string::npos
                                ? item->text
                                : cat(module, ".", item->text);
  }
  EffectGraph graph;
  std::vector<EffectDef> &defs = graph.defs;
  std::map<std::string, std::vector<size_t>> &byName = graph.byName;
  std::vector<size_t> &metas = graph.metas;
  std::map<std::string, std::vector<size_t>> byBase;
  std::set<std::string> concepts;
  for (const NodePtr &item : resolved.kids)
    if (metaprogramItem(*item) && item->kids.size() > 3 &&
        item->kids[3]->kind == N::Sig)
      concepts.insert(item->text);
  std::set<std::string> functions, defined, theories;
  for (const NodePtr &item : resolved.kids) {
    defined.insert(item->text);
    if (item->kind == N::Theory)
      theories.insert(item->text);
    if (ordinaryFunction(*item))
      functions.insert(item->text);
  }
  // The types that hold code, themselves or in a type they name: C may call
  // what an extern gives it.
  std::set<std::string> code;
  for (bool more = true; more;) {
    more = false;
    for (const NodePtr &item : resolved.kids)
      if (item->kind == N::LetItem && item->kids.size() > 3 &&
          !code.count(item->text) &&
          containsNode(*item->kids[3], [&](const Node &n) {
            return n.kind == N::TypeValue &&
                   containsNode(n, [&](const Node &t) {
                     return t.kind == N::ArrowType ||
                            (t.kind == N::TypeName && code.count(t.text));
                   });
          }))
        more = code.insert(item->text).second;
  }
  // Whether the field `f` that a call applies is a function's qualified name
  // and not code held in a value: a local, a state, or a constant.
  auto namesFunction = [&](const Node &f, const std::set<std::string> &values) {
    const auto name = dotted(f);
    if (!name)
      return false;
    if (defined.count(*name) && !values.count(*name))
      return true;
    for (size_t at = name->find('.'); at != std::string::npos;
         at = name->find('.', at + 1)) {
      const std::string of = name->substr(0, at);
      if (values.contains(of) || statics.contains(of))
        return false;
      if (theories.contains(of))
        return true;
      if (defined.contains(of))
        return false;
    }
    return f.kind == N::Field;
  };
  // Whether anything here is boxed over a concept.
  const bool boxes = containsNode(resolved, [&](const Node &n) {
    return n.kind == N::TypeApp && n.kids.size() > 1 &&
           n.kids[1]->kind == N::TypeName && concepts.count(n.kids[1]->text);
  });
  // What each type item stands for: the type an alias names, `let ids = cell
  // u64`, and the constructors of a variant.
  std::map<std::string, std::string> aliasOf;
  std::map<std::string, std::vector<std::string>> constructors;
  for (const NodePtr &item : resolved.kids) {
    if (item->kind != N::LetItem || item->kids.size() < 4 ||
        !item->kids[0]->kids.empty())
      continue;
    const Node *value = item->kids[3].get();
    if (value->kind == N::Lambda && !value->kids.empty())
      value = value->kids.back().get();
    if (value->kind == N::TypeValue && value->flags == "alias")
      value = value->kids[0].get();
    else if (value->kind == N::TypeValue)
      for (const NodePtr &k : value->kids)
        if (k->kind == N::Variants)
          for (const NodePtr &c : k->kids)
            constructors[item->text].push_back(c->text);
    if (auto name = appliedType(*value))
      aliasOf[item->text] = *name;
  }
  bool derives = false;
  // `M.f`, before anything resolves it, or a static.
  auto noteName = [&](const Node &n, std::set<std::string> &names,
                      StaticEffects &does) {
    auto name = dotted(n);
    if (!name)
      return;
    if (auto s = statics.find(*name); s != statics.end())
      does.reads.insert(s->second);
    names.insert(*name);
  };
  // The operator functions a type may define, by operator: what `x = y`
  // calls, whose operands' types are not known here (#1791).
  std::map<std::string, std::vector<const Node *>> definers;
  auto operatorUses = [&](const Node &n, std::set<std::string> &names) {
    if (n.kind != N::Binary)
      return;
    const char *op = typeOperator(n.text);
    if (!op)
      return;
    auto [d, fresh] = definers.try_emplace(op);
    if (fresh)
      for (const NodePtr &item : resolved.kids)
        if (item->kind == N::LetItem && definesOperator(*item, op))
          d->second.push_back(item.get());
    for (const Node *item : d->second)
      names.insert(item->text);
  };
  for (const NodePtr &item : resolved.kids) {
    if (item->kind != N::LetItem || statics.count(item->text))
      continue;
    EffectDef d;
    // What only claims something runs nothing, but it may read.
    if (specItem(*item) || hasWord(item->flags, "lemma")) {
      preorder(*item, [&](const Node &n) {
        noteName(n, d.claims, d.does);
        return true;
      });
      byName[item->text].push_back(defs.size());
      defs.push_back(std::move(d));
      continue;
    }
    d.generic = genericItem(*item);
    // Its locals, but for lambdas and second names for a function, `let f =
    // g`, which a call names.
    std::set<std::string> values;
    preorder(*item, [&](const Node &n) {
      const bool known =
          n.kind == N::LetIn && n.kids.size() > 3 &&
          (n.kids[3]->kind == N::Lambda ||
           (n.kids[3]->kind == N::Name && n.kids[1]->kind == N::None &&
            functions.count(n.kids[3]->text)));
      // A parameter of a named arrow type; one whose arrow is written is
      // `borrowed`, below, or taken by value and so known at each call.
      const bool code = n.kind == N::Param && !n.kids.empty() &&
                        n.kids[0]->kids.size() > 1 &&
                        n.kids[0]->kids[1]->kind != N::ArrowType;
      if (n.kind == N::PVar || n.kind == N::PAs || code ||
          (n.kind == N::LetIn && !known))
        values.insert(n.text);
      return true;
    });
    if (item->kids.size() > 3 && item->kids[3]->kind == N::Apply &&
        !item->kids[3]->kids.empty() &&
        item->kids[3]->kids[0]->text == "extern")
      d.does.reenters = containsNode(*item->kids[0], [&](const Node &n) {
        return n.kind == N::ArrowType ||
               (n.kind == N::TypeName && code.count(n.text));
      });
    // Its contract runs nothing.
    for (size_t i = 0; i < item->kids.size(); ++i)
      if (i != 2)
        namesIn(*item->kids[i], d.names);
    preorder(*item, [&](const Node &n) {
      if (n.kind == N::Contracts) {
        preorder(n, [&](const Node &c) {
          noteName(c, d.claims, d.does);
          return true;
        });
        return false;
      }
      // What another module's entry names is that module's. What this one's
      // own marks name is found in the body (checkStaticMarks).
      if (n.kind == N::Attribute && (n.text == "changes" || n.text == "reads"))
        for (const NodePtr &arg : n.kids) {
          if (arg->kind == N::StringLit)
            (n.text == "reads" ? d.does.reads : d.does.changes)
                .insert(arg->text.substr(1, arg->text.size() - 2));
          else if (arg->kind == N::Name && hasWord(item->flags, "import"))
            d.does.changes.insert(arg->text);
        }
      if (isReenters(n))
        d.does.reenters = true;
      if ((n.kind == N::Attribute && n.text == "spreads") || spreadsHere(n))
        d.does.spreads = true;
      // Code behind a function reference, `borrowed (a -> b)` or a type's
      // field or argument, or behind a box over a concept, `box C` or
      // `view e`, which `widen` and `make` give without naming it.
      if (n.kind == N::Annot && n.kids.size() > 1 &&
          n.kids[1]->kind == N::ArrowType &&
          hasWord(n.kids[0]->text, "borrowed"))
        d.does.reenters = true;
      if (n.kind == N::TypeName && n.text == "view")
        d.does.reenters = true;
      if (n.kind == N::TypeApp)
        for (size_t i = 1; i < n.kids.size(); ++i)
          if (n.kids[i]->kind == N::ArrowType ||
              (n.kids[i]->kind == N::TypeName &&
               concepts.count(n.kids[i]->text)))
            d.does.reenters = true;
      if (boxes && n.kind == N::Name) {
        std::string base = baseOf(n.text);
        if (base == "widen" || base == "make" || base == "make_in")
          d.does.reenters = true;
      }
      // A call of a value: of a local that is not a lambda of its own, a
      // field of anything, module state included, or an element.
      if (n.kind == N::Apply && !n.kids.empty()) {
        const Node &f = *n.kids[0];
        if (f.kind == N::Index || f.kind == N::Field ||
            (f.kind == N::Name && values.count(f.text)))
          d.does.reenters |= !namesFunction(f, values);
      }
      // One that a metaprogram quotes counts where it runs.
      derives |= !metaprogramItem(*item) &&
                 ((n.kind == N::TypeValue && n.kids.size() > 3) ||
                  (n.kind == N::Attribute && n.text == "derive"));
      noteName(n, d.names, d.does);
      operatorUses(n, d.names);
      // A concept's requirements, which a generic over it may call.
      if (n.kind == N::SigVal)
        d.bases.insert(n.text);
      // A walk calls what the container's module gives it (ADR 0105).
      if (n.kind == N::For && n.kids.size() > 1 && n.kids[1]->kind != N::Range)
        for (const char *walk : {"begin", "more", "item", "advance", "left"})
          d.bases.insert(walk);
      if (n.kind == N::Assign && !n.kids.empty()) {
        // `box.cache t <- e`, `box.cache t.f.[i] <- e`: some prefix of the
        // place is the static.
        for (const Node *at = n.kids[0].get();;) {
          if (auto name = dotted(*at); name && statics.count(*name)) {
            d.does.changes.insert(statics[*name]);
            break;
          }
          if (at->kids.empty())
            break;
          at = at->kids[0].get();
        }
      }
      return true;
    });
    // An imported generic names its own module's items by their last names.
    if (size_t at = item->flags.find("from:"); at != std::string::npos) {
      std::string from = item->flags.substr(at + 5);
      from = from.substr(0, from.find(' '));
      std::set<std::string> own;
      for (const std::string &n : d.names)
        if (std::string full = cat(from, ".", n); defined.count(full))
          own.insert(std::move(full));
      d.names.merge(own);
    }
    size_t id = defs.size();
    if (metaprogramItem(*item))
      metas.push_back(id);
    byName[item->text].push_back(id);
    byBase[baseOf(item->text)].push_back(id);
    // A type's drop runs wherever a value of it goes out of scope: where the
    // type, or one it is an alias of, is named, or one of its constructors.
    // The arguments of the type are other types (#1942).
    if (const Node *type =
            baseOf(item->text) == "drop" ? droppedType(*item) : nullptr) {
      std::set<std::string> types;
      if (type->kind == N::TypeName)
        types.insert(type->text);
      else
        namesIn(*type, types);
      std::vector<std::string> todo(types.begin(), types.end());
      while (!todo.empty()) {
        const std::string t = std::move(todo.back());
        todo.pop_back();
        if (auto a = aliasOf.find(t);
            a != aliasOf.end() && types.insert(a->second).second)
          todo.push_back(a->second);
        if (auto c = constructors.find(t); c != constructors.end())
          types.insert(c->second.begin(), c->second.end());
      }
      for (const std::string &t : types)
        byName[t].push_back(id);
    }
    defs.push_back(std::move(d));
  }
  // What a `with` clause or `@derive` makes has names computed later, so
  // any definition may use anything a metaprogram does.
  for (bool more = true; more;) {
    more = false;
    for (EffectDef &d : defs) {
      const size_t before = d.does.changes.size() + d.does.reads.size();
      const bool reentered = d.does.reenters, spread = d.does.spreads;
      auto add = [&](const std::vector<size_t> &ids) {
        for (size_t i : ids)
          if (&defs[i] != &d)
            merge(d.does, defs[i].does);
      };
      for (const std::string &n : d.names)
        if (auto it = byName.find(n); it != byName.end())
          add(it->second);
      for (const std::string &n : d.bases)
        if (auto it = byBase.find(n); it != byBase.end())
          add(it->second);
      for (const std::string &n : d.claims)
        if (auto it = byName.find(n); it != byName.end())
          for (size_t i : it->second)
            d.does.reads.insert(defs[i].does.reads.begin(),
                                defs[i].does.reads.end());
      if (derives)
        add(metas);
      more |= d.does.changes.size() + d.does.reads.size() != before ||
              d.does.reenters != reentered || d.does.spreads != spread;
    }
  }
  return graph;
}

} // namespace

std::map<std::string, StaticEffects> staticEffects(const Node &resolved) {
  const EffectGraph graph = effectGraph(resolved);
  const auto &[defs, byName, metas] = graph;
  std::map<std::string, StaticEffects> out;
  for (const NodePtr &item : resolved.kids) {
    if (item->kind != N::Interface)
      continue;
    for (const NodePtr &k : item->kids) {
      if (k->kind != N::SigVal || !k->flags.empty())
        continue;
      // The definition is not a generic of the same name, unless it is an
      // instance of one; where nothing here has the name, a metaprogram
      // makes it.
      std::vector<size_t> ids = metas;
      if (auto it = byName.find(k->text); it != byName.end()) {
        ids = it->second;
        std::vector<size_t> plain;
        for (size_t i : ids)
          if (!defs[i].generic)
            plain.push_back(i);
        if (!plain.empty())
          ids = plain;
      }
      StaticEffects does;
      for (size_t i : ids)
        merge(does, defs[i].does);
      if (does.reenters || does.spreads || !does.changes.empty() ||
          !does.reads.empty())
        out[k->text] = std::move(does);
    }
  }
  for (auto &[name, keeps] : storedArguments(resolved))
    out[name].keeps = std::move(keeps);
  return out;
}

std::set<std::string> mayReenter(const Node &resolved) {
  const EffectGraph graph = effectGraph(resolved);
  std::set<std::string> out;
  for (const auto &[name, ids] : graph.byName)
    for (size_t i : ids)
      if (graph.defs[i].does.reenters)
        out.insert(name);
  return out;
}

namespace {

bool callerClause(const Node &c);

// The text of the clauses a definition takes from an interface entry, each
// after a space, with the entry's parameter names renamed to the
// definition's and imported names as `qualified` writes them: what the
// definition would state had it written them.
std::string inheritedClauses(const std::vector<Token> &tokens,
                             const Node &program, const InheritedContract &h,
                             const std::map<uint32_t, std::string> &qualified) {
  // Where the entry's text ends: the next entry, or the interface's `end`.
  uint32_t limit = static_cast<uint32_t>(-1);
  bool after = false;
  for (const NodePtr &k : h.iface->kids) {
    if (after && k->kind != N::Comment) {
      limit = k->loc.offset;
      break;
    }
    after = after || k.get() == h.entry;
  }
  if (limit == static_cast<uint32_t>(-1)) {
    uint32_t next = static_cast<uint32_t>(-1);
    for (const NodePtr &other : program.kids)
      if (other->loc.offset > h.iface->loc.offset)
        next = std::min(next, other->loc.offset);
    for (const Token &t : tokens)
      if (t.kind == K::End && t.loc.offset > h.entry->loc.offset &&
          t.loc.offset < next)
        limit = t.loc.offset;
  }
  const Node &clauses = *h.entry->kids[2];
  std::string out;
  for (size_t c = 0; c < clauses.kids.size(); ++c) {
    const Node &clause = *clauses.kids[c];
    if (!callerClause(clause))
      continue;
    uint32_t begin = firstOffset(clause);
    uint32_t end = limit;
    for (size_t d = c + 1; d < clauses.kids.size(); ++d)
      end = std::min(end, firstOffset(*clauses.kids[d]));
    // The offsets of the names that are the entry's parameters.
    std::map<uint32_t, std::string> renamed;
    preorder(clause, [&](const Node &n) {
      if (n.kind == N::Name && n.flags.empty())
        if (auto r = h.rename.find(n.text); r != h.rename.end())
          renamed.emplace(n.loc.offset, r->second);
      return true;
    });
    const Token *prev = nullptr;
    for (const Token &t : tokens) {
      if (t.kind == K::Eof || t.loc.offset >= end)
        break;
      if (t.loc.offset < begin || t.kind == K::Sep)
        continue;
      // `reads` is a keyword only first on its line (ADR 0060).
      if (t.kind == K::Reads)
        out += "\n ";
      else if (!prev || prev->loc.offset + prev->text.size() != t.loc.offset)
        out += " ";
      auto r = renamed.find(t.loc.offset);
      auto q = qualified.find(t.loc.offset);
      if (r != renamed.end() && t.kind == K::Ident)
        out += r->second;
      else
        out += q != qualified.end() ? q->second : std::string(t.text);
      prev = &t;
    }
  }
  return out;
}

// The definitions that interfaces' entries say importers need, which the
// definitions' own text does not (see inlinedItem).
struct NeededByEntry {
  Suspending suspending, generic{"generic"};

  void add(const Node &iface) {
    suspending.add(iface);
    generic.add(iface);
  }
  bool has(const Node &def) const {
    return suspending.has(def) || generic.has(def);
  }
};

// `@imports "M.I" "N.J trusting"`: the interfaces `program` imports, which
// its exported definitions name things through. An importer loads them
// for those definitions alone (#1383). Empty when it imports none.
std::string importsLine(const Node &program) {
  std::set<std::string> theories;
  for (const NodePtr &item : program.kids)
    if (item->kind == N::Theory)
      theories.insert(item->text);
  std::string out;
  for (const NodePtr &item : program.kids) {
    if (item->kind != N::Import || theories.count(item->text) ||
        item->text.find('.') == std::string::npos)
      continue;
    out += cat(" \"", item->text,
               (item->flags == "trusting" ? " trusting" : ""), "\"");
  }
  return out.empty() ? out : cat("@imports", out, "\n");
}

// How many functions exported with their definitions an interface lists by
// each name, which overloads share, less how many the source defines.
std::map<std::string, int> undefinedExports(const Node &program,
                                            const Node &iface) {
  std::map<std::string, int> out;
  for (const NodePtr &k : iface.kids)
    if (inlinedSig(*k, iface))
      ++out[k->text];
  NeededByEntry byEntry;
  byEntry.add(iface);
  for (const NodePtr &def : program.kids)
    if (auto at = out.find(def->text);
        at != out.end() && (inlinedItem(*def) || byEntry.has(*def)))
      --at->second;
  for (auto at = out.begin(); at != out.end();)
    at = at->second > 0 ? std::next(at) : out.erase(at);
  return out;
}

// Whether metaprograms write some of `program`'s items: it calls one at the
// top level, as `make ()`, or derives one from a type.
bool writesItems(const Node &program) {
  bool found = false;
  for (const NodePtr &item : program.kids) {
    if (item->kind == N::ExprItem)
      return true;
    preorder(*item, [&](const Node &n) {
      found |= n.kind == N::Attribute && n.text == "derive";
      return !found;
    });
    if (found)
      return true;
  }
  return false;
}

// The items of `generated` that `iface` exports with their definitions and
// `missing` names, as the definitions importers read: with plain names, and
// the contract each takes from the interface if it states none (ADR 0077).
std::vector<NodePtr> generatedExports(const Node &program, const Node &iface,
                                      const std::map<std::string, int> &missing,
                                      const std::vector<NodePtr> &generated,
                                      std::set<std::string> taken,
                                      Diagnostics &diags) {
  // A binder may be named neither as a definition nor as a constructor,
  // which a pattern would match instead.
  for (const auto &[name, full] : importNames(program).unqualified)
    taken.insert(name);
  auto takeCtors = [&](const Node &root) {
    preorder(root, [&](const Node &n) {
      if (n.kind == N::Ctor)
        taken.insert(n.text);
      return true;
    });
  };
  takeCtors(program);
  for (const NodePtr &g : generated)
    takeCtors(*g);
  auto whole = makeNode(N::Program, program.loc);
  for (const NodePtr &item : program.kids)
    if (item->kind == N::ModuleHeader || item.get() == &iface)
      whole->add(clone(*item));
  size_t first = whole->kids.size();
  NeededByEntry byEntry;
  byEntry.add(iface);
  for (const NodePtr &g : generated)
    if (missing.contains(g->text) && (inlinedItem(*g) || byEntry.has(*g)))
      whole->add(clone(*g));
  Diagnostics ignored; // resolving the program reports them
  inheritInterfaceContracts(*whole, ignored);
  std::vector<NodePtr> out;
  for (size_t i = first; i < whole->kids.size(); ++i) {
    NodePtr def = std::move(whole->kids[i]);
    if (def->kids.size() > 2)
      def->kids[2]->flags.clear(); // the text states the clauses
    if (std::optional<std::string> clash = plainNames(*def, taken)) {
      diags.error(def->loc,
                  cat("a metaprogram wrote '", def->text,
                      "', which is exported with its definition, and that "
                      "cannot be written as source: it binds the name '",
                      *clash, "' and uses the module's '", *clash, "' too"));
      continue;
    }
    out.push_back(std::move(def));
  }
  return out;
}

} // namespace

static void takeEntryClauses(Node &program, Diagnostics &diags);

void markValueGenerics(Node &program, const Node &resolved) {
  // Which parameters of each generic type are values: neither `type` nor
  // `region`.
  std::map<std::string, std::vector<bool>> types;
  auto note = [&](const std::string &name, const Node &value) {
    if (value.kind != N::Lambda || value.kids.empty() ||
        value.kids.back()->kind != N::TypeValue)
      return;
    std::vector<bool> values;
    for (size_t i = 0; i + 1 < value.kids.size(); ++i) {
      const Node &p = *value.kids[i];
      if (p.kids.size() < 2 || p.kids[1]->kids.size() < 2)
        return;
      const Node &t = *p.kids[1]->kids[1];
      values.push_back(t.kind != N::TypeKind && t.text != "region");
    }
    types.emplace(name, std::move(values));
  };
  for (const NodePtr &item : resolved.kids) {
    if (item->kind == N::LetItem && item->kids.size() > 3)
      note(item->text, *item->kids[3]);
    if (item->kind == N::Interface)
      for (const NodePtr &k : item->kids)
        if (k->kind == N::SigType && !k->kids.empty())
          note(k->text, *k->kids[0]);
  }
  // A name in a value's place is a value parameter, since a value argument
  // is a literal otherwise (sema's valueParamsIn). A shape is a list of
  // them, `[m; k]`.
  auto names = [](const Node &arg) {
    auto isName = [](const Node &n) {
      return n.kind == N::Name || n.kind == N::TypeName;
    };
    return isName(arg) ||
           ((arg.kind == N::ListLit || arg.kind == N::ArrayType ||
             arg.kind == N::SliceType) &&
            std::any_of(arg.kids.begin(), arg.kids.end(),
                        [&](const NodePtr &k) { return isName(*k); }));
  };
  std::set<uint32_t> found;
  for (const NodePtr &item : resolved.kids)
    if (item->kind == N::Interface)
      for (const NodePtr &k : item->kids) {
        if (k->kind != N::SigVal || k->flags == "meta" || k->flags == "spec" ||
            genericSig(*k))
          continue;
        preorder(*k->kids[0], [&](const Node &n) {
          if (n.kind != N::TypeApp || n.kids.empty())
            return true;
          auto t = types.find(n.kids[0]->text);
          if (t != types.end())
            for (size_t i = 1; i < n.kids.size() && i <= t->second.size(); ++i)
              if (t->second[i - 1] && names(*n.kids[i]))
                found.insert(k->loc.offset);
          return true;
        });
      }
  for (NodePtr &item : program.kids)
    if (item->kind == N::Interface)
      for (NodePtr &k : item->kids)
        if (k->kind == N::SigVal && k->kids.size() > 1 &&
            k->kids[1]->kind == N::Attrs && found.contains(k->loc.offset))
          k->kids[1]->add(makeNode(N::Attribute, k->loc, "generic"));
}

bool needsGenerated(const Node &program) {
  for (const NodePtr &item : program.kids)
    if (item->kind == N::Interface && !undefinedExports(program, *item).empty())
      return true;
  return false;
}

// The `with` clause of the type an interface shows at `k`, or null.
static const Node *shownWith(const Node &k) {
  if (k.kind != N::SigType || k.kids.empty())
    return nullptr;
  const Node *type = k.kids[0].get();
  if (type->kind == N::Lambda && !type->kids.empty())
    type = type->kids.back().get();
  return type->kind == N::TypeValue && type->kids.size() > 3
             ? type->kids[3].get()
             : nullptr;
}

bool exportsUnknownNames(
    const Node &program,
    const std::function<bool(const std::string &)> &builtin) {
  if (!writesItems(program))
    return false;
  std::set<std::string> known{"result", "concept", "min",        "max",
                              "zeros",  "calls",   "iterations", "spent"};
  for (const auto &[name, full] : importNames(program).unqualified)
    known.insert(name);
  for (const NodePtr &item : program.kids)
    known.insert(item->text);
  for (const NodePtr &item : program.kids) {
    // The `Pia` of `import Pia.Core.Order.Ops`.
    if (item->kind == N::Import)
      known.insert(item->text.substr(0, item->text.find('.')));
    preorder(*item, [&](const Node &n) {
      if (n.kind == N::Ctor)
        known.insert(n.text);
      return true;
    });
  }
  // `part` is what importers read of `exported`.
  auto unknownIn = [&](const Node &exported, const Node &part,
                       const std::set<std::string> &listed = {}) {
    std::set<std::string> uses, bound;
    namesIn(part, uses);
    // No name is bound and also an item's (ADR 0022), so where it is bound
    // does not matter.
    preorder(exported, [&](const Node &n) {
      for (size_t i = 0; i < n.kids.size(); ++i)
        for (std::string &b : boundAround(n, i))
          bound.insert(std::move(b));
      return true;
    });
    return std::any_of(uses.begin(), uses.end(), [&](const std::string &u) {
      // `M.f` is an import's, and `cost of f` names what `f` does.
      return u.find_first_of(". ") == std::string::npos && !known.contains(u) &&
             !bound.contains(u) && !listed.contains(u) && !isCoreBuiltin(u) &&
             !isBuiltinTypeName(u) &&
             !(metaprogramItem(exported) && builtin && builtin(u));
    });
  };
  for (const NodePtr &item : program.kids) {
    // A theory goes into every artifact of its module.
    if (item->kind == N::Theory && unknownIn(*item, *item))
      return true;
    if (item->kind != N::Interface)
      continue;
    std::set<std::string> listed, inlined;
    for (const NodePtr &k : item->kids)
      if (k->kind == N::SigVal || k->kind == N::SigType)
        listed.insert(k->text);
    for (const NodePtr &k : item->kids) {
      if (const Node *with = shownWith(*k);
          with && unknownIn(*k, *with, listed))
        return true;
      if (inlinedSig(*k, *item))
        inlined.insert(k->text);
    }
    NeededByEntry byEntry;
    byEntry.add(*item);
    for (const NodePtr &def : program.kids)
      if (inlined.contains(def->text) &&
          (inlinedItem(*def) || byEntry.has(*def)) &&
          unknownIn(*def, *def, listed))
        return true;
  }
  return false;
}

// `@derived(stores("x"))`: the arguments that a call of the entry `k` may keep,
// as piac worked them out (ADR 0141).
static std::string keepsMark(const Node &k,
                             const std::map<size_t, bool> &keeps) {
  if (keeps.empty() || storesMark(*k.kids[1]))
    return {};
  std::string names;
  size_t i = 0;
  for (const Node *t = k.kids[0]->kids[1].get(); t->kind == N::ArrowType;
       t = t->kids[1].get(), ++i)
    if (auto it = keeps.find(i); it != keeps.end() && it->second) {
      // An importer refuses a parameter with no name.
      if (t->kids[0]->text.empty())
        return {};
      names += cat(names.empty() ? "\"" : ", \"", t->kids[0]->text, "\"");
    }
  return cat(" @derived(stores(", names, "))");
}

std::vector<InterfaceArtifact>
interfaceArtifacts(const Node &program, std::string_view source, bool literate,
                   Diagnostics &diags, const EmbedOptions *embeds,
                   const std::map<std::string, std::string> *trusted,
                   std::string_view file, const ModuleInit *init,
                   const std::map<std::string, std::string> *oneTask,
                   const std::map<std::string, std::string> *impure,
                   const std::vector<NodePtr> *generated,
                   const std::map<std::string, StaticEffects> *effects,
                   const std::map<std::string, std::string> *blocking) {
  std::vector<InterfaceArtifact> out;
  const Node *header = nullptr;
  for (const NodePtr &item : program.kids)
    if (item->kind == N::ModuleHeader) header = item.get();
  // `module M @trusted`, or `@trusted` on a line of its own.
  bool trustedFile = false;
  for (const NodePtr &item : program.kids) {
    trustedFile |= item->kind == N::FileAttr && item->text == "trusted";
    if (item->kind == N::ModuleHeader && !item->kids.empty())
      for (const NodePtr &a : item->kids[0]->kids)
        trustedFile |= a->text == "trusted";
  }
  LexOptions lex;
  lex.literate = literate;
  std::vector<Token> tokens = tokenize(source, diags, lex);
  const ImportNames importedNames = importNames(program);
  const std::map<uint32_t, std::string> qualified =
      qualifiedImports(program, importedNames, tokens);
  // The text a token is written as in the artifact.
  auto written = [&](const Token &t) {
    auto q = qualified.find(t.loc.offset);
    return q != qualified.end() ? q->second : std::string(t.text);
  };
  // A spec function exported with a definition that states no contract
  // carries the one it takes from its interface (ADR 0077, #591), so that
  // importers see what the module proved. Resolving the program reports
  // the ones that cannot take one.
  std::map<size_t, InheritedContract> inherits;
  {
    Diagnostics ignored;
    NeededByEntry byEntry;
    for (const NodePtr &item : program.kids)
      if (item->kind == N::Interface)
        byEntry.add(*item);
    for (InheritedContract &h : inheritedContracts(program, ignored))
      if (inlinedItem(*program.kids[h.item]) ||
          byEntry.has(*program.kids[h.item]))
        inherits.emplace(h.item, std::move(h));
  }
  NodePtr withInherited;
  if (!inherits.empty()) {
    withInherited = clone(program);
    Diagnostics ignored;
    // The parts of parameters that an entry's `@changes` names stay in its
    // mark, from which an importer makes the clauses.
    takeEntryClauses(*withInherited, ignored);
    // The text states the clauses, so it reads back without the mark.
    for (const auto &[index, h] : inherits)
      withInherited->kids[index]->kids[2]->flags.clear();
  }
  for (const NodePtr &item : program.kids) {
    if (item->kind != N::Interface) continue;
    if (!header) {
      diags.error(item->loc, cat("the interface '", item->text,
                                 "' belongs to no module: give the file a "
                                 "header, 'module M : ",
                                 item->text, "'"));
      continue;
    }
    size_t first = 0;
    while (first < tokens.size() &&
           !(tokens[first].kind == K::Interface &&
             tokens[first].loc.offset == item->loc.offset))
      ++first;
    if (first == tokens.size()) {
      diags.error(item->loc, cat("the interface '", item->text,
                                 "' was made by a metaprogram, so it has no "
                                 "source to publish"));
      continue;
    }
    // Explicitly exported `@embed` bindings record exact byte length and
    // SHA-256 content hash in `.piai`; private `@embed` bindings stay out of
    // `.piai` and are never read here (ADR 0070, section 5).
    std::map<uint32_t, std::string> embedReplacements = qualified;
    for (const NodePtr &k : item->kids) {
      if (k->kind != N::SigVal)
        continue;
      const Node *sigAttr = findSigEmbedAttr(*k);
      if (!sigAttr)
        continue;
      if (!sigAttr->kids.empty()) {
        diags.error(sigAttr->loc,
                    cat("in an interface, write 'let ", k->text,
                        " : [u8] @embed' without arguments; "
                        "piac --emit=interface fills in len and sha256"));
        continue;
      }
      const Node *def = nullptr;
      for (const NodePtr &other : program.kids)
        if (other->kind == N::LetItem && other->text == k->text &&
            findEmbedAttr(*other)) {
          def = other.get();
          break;
        }
      if (!def) {
        diags.error(k->loc,
                    cat("the interface '", item->text,
                        "' exports '@embed' binding '", k->text,
                        "', which is not defined as an @embed binding in this "
                        "module"));
        continue;
      }
      const Node *defAttr = findEmbedAttr(*def);
      auto spec = parseEmbedAttr(*defAttr, diags);
      if (!spec)
        continue;
      EmbedOptions emptyOpts;
      auto bytes = resolveEmbedFile(spec->file, embeds ? *embeds : emptyOpts,
                                    defAttr->loc, diags);
      if (!bytes)
        continue;
      std::string rep = cat("@embed(len = ", bytes->size(), ", sha256 = \"",
                            sha256Hex(*bytes), "\"");
      if (spec->hasExplicitSymbol)
        rep += cat(", symbol = \"", spec->symbol, "\"");
      rep += ")";
      embedReplacements[sigAttr->loc.offset] = std::move(rep);
    }
    // `-> borrowed(m) view` is the view the body builds, whose type names
    // its stages' closures (ADR 0105, section 5): an importer, which sees
    // no body, could not form it.
    bool ownView = std::any_of(
        program.kids.begin(), program.kids.end(), [](const NodePtr &other) {
          return other->kind == N::LetItem && other->text == "view";
        });
    // What a `@refutable` lemma claims is false in some model, so no
    // importer may assume it (ADR 0102, section 3).
    for (const NodePtr &k : item->kids)
      if (k->kind == N::SigVal)
        for (const NodePtr &def : program.kids)
          if (def->kind == N::LetItem && def->text == k->text &&
              hasWord(def->flags, "refutable"))
            diags.error(k->loc, cat("'", k->text,
                                    "' is @refutable: its claim need not "
                                    "hold, so it cannot be exported; remove "
                                    "it from the interface"));
    for (const NodePtr &k : item->kids) {
      if (ownView || k->kind != N::SigVal || k->kids.empty() ||
          k->kids[0]->kids.size() < 2)
        continue;
      const Node *t = k->kids[0]->kids[1].get();
      while (t->kind == N::ArrowType)
        t = t->kids[1].get();
      while (t->kind == N::Annot && t->kids.size() > 1)
        t = t->kids[1].get();
      // `@inline` exports the definition, whose view importers expand; it
      // is for nothing else.
      if (sigInline(*k)) {
        const Node *head = t;
        if (head->kind == N::TypeApp && head->kids.size() == 2)
          head = head->kids[0].get();
        if (head->kind != N::TypeName || head->text != "view" ||
            !head->kids.empty())
          diags.error(k->loc, cat("'", k->text,
                                  "' is @inline, which exports a function "
                                  "returning a view with its definition; its "
                                  "result is not written ': borrowed(m) "
                                  "view'"));
        continue;
      }
      // `view e`, naming its entries' type, is exported as a box over
      // Pia.Range's View at e (ADR 0105, views as boxes), which an
      // importer can form.
      if (t->kind == N::TypeName && t->text == "view" && t->kids.empty())
        diags.error(k->loc, cat("'", k->text,
                                "' returns a view, whose type comes from its "
                                "body, and an importer does not see the "
                                "body; name its entries' type, as in "
                                "'view u8', to export it as a box, or export "
                                "a function that walks or consumes the view"));
    }
    // Writes `marks` after the last token of an entry's type and its
    // attributes: the one before the first contract, or before the next entry.
    auto markEntry = [&](const Node &k, const std::string &marks) {
      size_t i = 0;
      while (i < tokens.size() && tokens[i].loc.offset <= k.loc.offset)
        ++i;
      int parens = 0;
      size_t last = i;
      for (; i < tokens.size() && tokens[i].kind != K::Eof; ++i) {
        const Token &t = tokens[i];
        if (t.kind == K::Sep)
          continue;
        if (parens == 0 &&
            (t.kind == K::Requires || t.kind == K::Ensures ||
             t.kind == K::Reads || t.kind == K::End ||
             (t.kind == K::Ident && t.text == "costs" &&
              i + 2 < tokens.size() && tokens[i + 1].kind == K::Ident &&
              tokens[i + 2].text == "<=") ||
             (t.kind == K::Ident && t.text == "tells") ||
             (t.kind == K::Let &&
              !(i + 1 < tokens.size() && tokens[i + 1].kind == K::LParen))))
          break;
        if (t.kind == K::LParen || t.kind == K::LBracket ||
            t.kind == K::LBrace || t.kind == K::LBraceAdj)
          ++parens;
        if ((t.kind == K::RParen || t.kind == K::RBracket ||
             t.kind == K::RBrace) &&
            parens > 0)
          --parens;
        last = i;
      }
      embedReplacements[tokens[last].loc.offset] =
          written(tokens[last]) + marks;
    };
    // A type of a `@trusted` module that does not say whether its values may
    // cross to another task is marked `@local`: they may not (#75).
    if (trustedFile)
      for (const NodePtr &k : item->kids) {
        if (k->kind != N::SigType || k->kids.empty())
          continue;
        const Node *tv = k->kids.back().get();
        if (tv->kind == N::Lambda && !tv->kids.empty())
          tv = tv->kids.back().get();
        if (tv->kind != N::TypeValue || tv->kids.size() < 2 ||
            tv->flags == "alias")
          continue;
        bool says = false;
        for (const NodePtr &a : tv->kids[1]->kids)
          says |= a->text == "sendable" || a->text == "shareable" ||
                  a->text == "local";
        if (!says)
          markEntry(*k, " @local");
      }
    // An exported function whose contract may rest on a trusted item is
    // marked `@trusted`, after its type, so an importer optimises from its
    // `ensures` only when asked to (ADR 0098, section 5). The mark is part
    // of the artifact, so the certificates' interface hashes tie what an
    // importer saw to the object that provides it.
    for (const NodePtr &k : item->kids) {
      if (sigSays(*k, "generic")) {
        // One in the source is not where markValueGenerics puts its own.
        for (const NodePtr &a : k->kids[1]->kids)
          if (a->text == "generic" && a->loc.offset != k->loc.offset)
            diags.error(a->loc, cat("in an interface, write 'let ", k->text,
                                    "' without @generic; piac "
                                    "--emit=interface records it"));
        markEntry(*k, " @generic");
        continue;
      }
      if (k->kind != N::SigVal || k->flags == "meta" || k->flags == "spec" ||
          findSigEmbedAttr(*k) || inlinedSig(*k, *item) || listsState(*k))
        continue;
      if (k->kids.size() > 1 && k->kids[1]->kind == N::Attrs)
        for (const NodePtr &a : k->kids[1]->kids)
          if (a->kind == N::Attribute &&
              (a->text == "trusted" || a->text == "initialised" ||
               a->text == "one_task" || a->text == "impure" ||
               a->text == "blocking"))
            diags.error(a->loc, cat("in an interface, write 'let ", k->text,
                                    "' without @", a->text,
                                    "; piac --emit=interface records it"));
      std::string marks;
      if (trusted && trusted->count(k->text))
        marks += " @trusted";
      if (oneTask && oneTask->count(k->text))
        marks += " @one_task";
      // What only one task may call is impure already.
      else if (impure && impure->count(k->text))
        marks += " @impure";
      if (blocking && blocking->count(k->text))
        marks += " @blocking";
      // The modules it needs initialised (ADR 0033), so an importer's init
      // that calls it is ordered after them.
      if (init)
        if (auto n = init->needs.find(k->text); n != init->needs.end())
          marks += cat(" ", initialisedMark(n->second));
      // What it may do to its caller's statics (#1840), but for what the
      // entry says already. A generic's definition is exported instead.
      if (effects)
        if (auto e = effects->find(k->text); e != effects->end()) {
          StaticEffects does = e->second;
          if (k->kids.size() > 1 && k->kids[1]->kind == N::Attrs)
            for (const NodePtr &a : k->kids[1]->kids) {
              if (isReenters(*a))
                does.reenters = does.spreads = false;
              if (a->text == "changes" || a->text == "reads")
                for (const NodePtr &arg : a->kids) {
                  std::string s;
                  if (arg->kind == N::StringLit) {
                    s = arg->text.substr(1, arg->text.size() - 2);
                  } else {
                    // Another module's state, by whatever name.
                    NodePtr full = clone(*arg);
                    qualifyNames(*full, importedNames);
                    if (auto d = dotted(*full))
                      s = *d;
                  }
                  does.reads.erase(s);
                  if (a->text == "changes")
                    does.changes.erase(s);
                }
            }
          for (const std::string &c : does.changes)
            does.reads.erase(c);
          auto mark = [&](const char *name, const std::set<std::string> &of) {
            std::string list;
            for (const std::string &s : of)
              list += cat(list.empty() ? "\"" : ", \"", s, "\"");
            if (!list.empty())
              marks += cat(" @", name, "(", list, ")");
          };
          mark("changes", does.changes);
          mark("reads", does.reads);
          if (does.reenters)
            marks += " @reenters";
          else if (does.spreads)
            marks += " @spreads";
          marks += keepsMark(*k, does.keeps);
        }
      if (marks.empty())
        continue;
      markEntry(*k, marks);
    }
    // An exported theory goes into the artifact with its declaration, and
    // its entry gets the status importers trust it by (ADR 0088).
    std::vector<size_t> theoryStarts;
    for (const NodePtr &k : item->kids) {
      if (k->kind != N::SigTheory)
        continue;
      if (!k->kids.empty() && !k->kids[0]->kids.empty()) {
        diags.error(k->kids[0]->kids[0]->loc,
                    cat("in an interface, write 'let theory ", k->text,
                        "' without a status; piac --emit=interface records "
                        "whether it is modelled or trusted"));
        continue;
      }
      const Node *decl = nullptr;
      bool modelled = false, axioms = false;
      for (const NodePtr &other : program.kids) {
        if (other->kind == N::Theory && other->text == k->text)
          decl = other.get();
        if (other->kind == N::Model && !other->kids.empty() &&
            other->kids[0]->text == k->text && proves(*other))
          modelled = true;
      }
      if (!decl) {
        diags.error(k->loc, cat("the interface '", item->text,
                                "' lists the "
                                "theory '",
                                k->text,
                                "', which this module "
                                "does not declare"));
        continue;
      }
      if (decl->flags == "call" || decl->flags == "alias") {
        diags.error(k->loc, cat("the theory '", k->text,
                                "' is built by a "
                                "metaprogram, so it has no declaration to "
                                "export yet: export the metaprogram, which "
                                "importers apply (ADR 0088, section 3)"));
        continue;
      }
      for (const NodePtr &m : decl->kids)
        if (m->kind == N::LetItem && hasWord(m->flags, "axiom"))
          axioms = true;
      size_t at = 0;
      while (at < tokens.size() &&
             !(tokens[at].kind == K::Ident && tokens[at].text == k->text &&
               tokens[at].loc.offset > k->loc.offset))
        ++at;
      if (at < tokens.size())
        embedReplacements[tokens[at].loc.offset] =
            k->text + (modelled || !axioms ? " @modelled" : " @trusted");
      size_t start = 0;
      while (start < tokens.size() &&
             !(tokens[start].kind == K::Let &&
               tokens[start].loc.offset == decl->loc.offset))
        ++start;
      if (start == tokens.size()) {
        diags.error(k->loc, cat("the theory '", k->text,
                                "' was made by a "
                                "metaprogram, so it has no source to publish"));
        continue;
      }
      theoryStarts.push_back(start);
    }
    // A postcondition `result ~= e` without `within` is published with the
    // bound derived from the module's definition, the one the module is
    // proved with (ADR 0038, step 6; Tolerance.cpp).
    {
      std::map<std::string, const Node *> sigs, defs;
      for (const NodePtr &k : item->kids)
        if (k->kind == N::SigVal)
          sigs[k->text] = k.get();
      for (const NodePtr &other : program.kids)
        if (other->kind == N::LetItem)
          defs[other->text] = other.get();
      std::string entry;
      int depth = 0;
      for (size_t i = first; i < tokens.size(); ++i) {
        const Token &t = tokens[i];
        if (t.kind == K::Sig || t.kind == K::Struct)
          ++depth;
        if (t.kind == K::End && --depth == 0)
          break;
        if (t.kind == K::Let && i + 1 < tokens.size())
          entry = std::string(tokens[i + 1].text);
        if (!(t.kind == K::Op && (t.text == "~=" || t.text == "\xE2\x89\x88")))
          continue;
        // The real ends where the clause or the conjunction does.
        size_t j = i + 1;
        int parens = 0;
        bool bounded = false;
        for (; j < tokens.size(); ++j) {
          const Token &u = tokens[j];
          if (u.kind == K::LParen || u.kind == K::LBracket)
            ++parens;
          if (u.kind == K::RParen || u.kind == K::RBracket) {
            if (parens == 0)
              break;
            --parens;
          }
          if (parens > 0)
            continue;
          if (u.kind == K::Ident && u.text == "within")
            bounded = true;
          if (u.kind == K::Ensures || u.kind == K::Requires ||
              u.kind == K::Let || u.kind == K::End || u.kind == K::Sep ||
              u.kind == K::Eof || u.kind == K::Eq ||
              (u.kind == K::Ident && u.text == "tells") ||
              (u.kind == K::Op && (u.text == "&&" || u.text == "||" ||
                                   u.text == "==>" || u.text == "<==>")))
            break;
        }
        if (bounded || j == i + 1)
          continue;
        auto sig = sigs.find(entry);
        auto def = defs.find(entry);
        if (sig == sigs.end() || def == defs.end())
          continue;
        std::string why;
        const Node *sigContracts = nullptr;
        for (const NodePtr &part : sig->second->kids)
          if (part->kind == N::Contracts)
            sigContracts = part.get();
        auto bound = deriveBound(*def->second, sigParamNames(*sig->second),
                                 sigContracts, why);
        if (!bound)
          continue; // deriveTolerances has said why
        const Token &last = tokens[j - 1];
        embedReplacements[last.loc.offset] =
            cat(written(last), " within ", *bound);
      }
    }
    InterfaceArtifact a;
    a.module = header->text;
    a.name = item->text;
    a.text = cat("module ", header->text,
                 (init ? initHeaderText(init->graph()) : std::string()), "\n",
                 canonical(tokens, first, embedReplacements));
    // The interfaces the module imports, so that an importer checks the
    // definitions below with the names they were written with, whatever it
    // imports itself (#1383).
    if (std::string line = importsLine(program); !line.empty()) {
      if (!a.text.empty() && a.text.back() != '\n')
        a.text += '\n';
      a.text += line;
    }
    // Generic functions and concepts are exported with their definitions,
    // which importers instantiate and run (ADR 0039): the inline surface.
    std::set<std::string> listed, inlined;
    for (const NodePtr &k : item->kids)
      if (k->kind == N::SigVal || k->kind == N::SigType) {
        listed.insert(k->text);
        if (inlinedSig(*k, *item))
          inlined.insert(k->text);
      }
    std::set<std::string> topLevel;
    for (const NodePtr &other : program.kids)
      if (other->kind == N::LetItem) topLevel.insert(other->text);
    if (generated)
      for (const NodePtr &g : *generated)
        if (g->kind == N::LetItem)
          topLevel.insert(g->text);
    // A shown type's `with` clause runs in importers, so the metaprogram it
    // names must be listed in the interface too (ADR 0088, section 3).
    for (const NodePtr &k : item->kids) {
      if (k->kind != N::SigType || k->kids.empty())
        continue;
      const Node *tv = k->kids[0].get();
      std::set<std::string> tparams;
      if (tv->kind == N::Lambda && !tv->kids.empty()) {
        for (const NodePtr &p : tv->kids)
          if (p->kind == N::LParam && !p->kids.empty() &&
              p->kids[0]->kind == N::PVar)
            tparams.insert(p->kids[0]->text);
        tv = tv->kids.back().get();
      }
      if (tv->kind != N::TypeValue || tv->kids.size() <= 3)
        continue;
      std::set<std::string> uses;
      namesIn(*tv->kids[3], uses, tparams);
      for (const std::string &u : uses)
        if (topLevel.count(u) && !listed.count(u))
          diags.error(k->loc,
                      cat("the type '", k->text, "' uses '", u,
                          "' in its 'with' clause, which the interface '",
                          item->text, "' does not list"));
    }
    // A theory may name only what the interface lists, as an inlined
    // definition may: its importers form its types.
    for (size_t start : theoryStarts) {
      const Node *decl = nullptr;
      for (const NodePtr &other : program.kids)
        if (other->kind == N::Theory &&
            other->loc.offset == tokens[start].loc.offset)
          decl = other.get();
      std::set<std::string> uses;
      namesIn(*decl, uses);
      for (const std::string &u : uses)
        if (topLevel.count(u) && !listed.count(u))
          diags.error(decl->loc,
                      cat("the theory '", decl->text,
                          "' is "
                          "exported with its declaration, which uses "
                          "'",
                          u, "', which the interface '", item->text,
                          "' does not list"));
      a.text += canonical(tokens, start, qualified);
    }
    std::vector<const Node *> exported;
    NeededByEntry byEntry;
    byEntry.add(*item);
    auto checkUses = [&](const Node &def) {
      std::set<std::string> uses;
      namesIn(def, uses);
      for (const std::string &u : uses)
        if (u != def.text && topLevel.count(u) && !listed.count(u))
          diags.error(def.loc, cat("'", def.text,
                                   "' is exported with its "
                                   "definition, which uses '",
                                   u,
                                   "', which "
                                   "the interface '",
                                   item->text, "' does not list"));
    };
    for (size_t i = 0; i < program.kids.size(); ++i) {
      const Node &def = *program.kids[i];
      if (!inlined.contains(def.text) ||
          (!inlinedItem(def) && !byEntry.has(def)))
        continue;
      checkUses(def);
      uint32_t end = i + 1 < program.kids.size()
                         ? program.kids[i + 1]->loc.offset
                         : static_cast<uint32_t>(source.size());
      std::vector<std::pair<size_t, SourceLoc>> positions;
      std::string text = canonicalItem(tokens, def.loc.offset, end,
                                       bodyStart(def), &positions, qualified);
      if (auto h = inherits.find(i); h != inherits.end()) {
        // Before any `with`, else before the body's `=`, which
        // canonicalItem starts a line with.
        size_t at = text.find("\n=");
        for (const NodePtr &c : def.kids[2]->kids)
          if (c->kind == N::Reveal) {
            std::string before = canonicalItem(
                tokens, def.loc.offset, firstOffset(*c), 0, nullptr, qualified);
            at = before.size() - 1;
            break;
          }
        if (at != std::string::npos) {
          std::string clauses =
              inheritedClauses(tokens, program, h->second, qualified);
          text.insert(at, clauses);
          for (auto &[offset, loc] : positions)
            if (offset >= at)
              offset += clauses.size();
        }
        exported.push_back(withInherited->kids[i].get());
      } else {
        exported.push_back(&def);
      }
      a.text += sourcePositions(file, positions);
      a.text += text;
    }
    // One a metaprogram wrote has no source to copy, so it is printed
    // (#1863). It must not be left out: importers would find a name the
    // interface lists with no definition.
    std::vector<NodePtr> made;
    if (generated) {
      std::map<std::string, int> missing = undefinedExports(program, *item);
      made = generatedExports(program, *item, missing, *generated, topLevel,
                              diags);
      for (const NodePtr &def : made)
        --missing[def->text];
      for (const auto &[name, left] : missing)
        if (left > 0 && !diags.hasErrors())
          diags.error(item->loc,
                      cat("the interface '", item->text, "' lists '", name,
                          "', which importers need the definition of, and "
                          "neither the module nor its metaprograms define it"));
      for (const NodePtr &def : made) {
        checkUses(*def);
        std::string why;
        if (std::optional<std::string> text = printItem(*def, why)) {
          a.text += *text;
          exported.push_back(def.get());
        } else {
          diags.error(def->loc,
                      cat("a metaprogram wrote '", def->text,
                          "', which is exported with its definition, and "
                          "that has no source form to export: ",
                          why));
        }
      }
    }
    // A static of a listed generic type (ADR 0120, section 2) goes with it, as
    // a generic definition does: importers instantiate this module's generic
    // functions, which thread its instances, and lay out each instance's
    // constant initial value. Only this module's functions may name it
    // (sema::moduleState); importers' own code may not. A plain type's
    // static is one state, bound by this module's own functions.
    for (size_t i = 0; i < program.kids.size(); ++i) {
      const Node &def = *program.kids[i];
      if (def.kind != N::LetItem || !staticItem(def) || !genericItem(def) ||
          !listed.count(def.text.substr(0, def.text.find('.'))))
        continue;
      uint32_t end = i + 1 < program.kids.size()
                         ? program.kids[i + 1]->loc.offset
                         : static_cast<uint32_t>(source.size());
      std::vector<std::pair<size_t, SourceLoc>> positions;
      std::string text = canonicalItem(tokens, def.loc.offset, end,
                                       bodyStart(def), &positions, qualified);
      a.text += sourcePositions(file, positions);
      a.text += text;
    }
    // An ordinary function an exported metaprogram calls runs compiled in
    // the importer's expansion (ADR 0097), so its definition, and every
    // item of this module that it reaches, goes into the artifact marked
    // `@comptime`. Importers compile and prove these only for compile-time
    // calls; their programs keep the function's declaration.
    std::set<std::string> comptime;
    std::vector<std::string> work;
    for (const Node *def : exported) {
      if (!metaprogramItem(*def))
        continue;
      std::set<std::string> uses;
      callNames(*def, uses, false);
      for (const std::string &u : uses)
        if (listed.count(u) && !inlined.count(u))
          for (const NodePtr &other : program.kids)
            if (other->text == u && ordinaryFunction(*other))
              work.push_back(u);
    }
    while (!work.empty()) {
      std::string n = work.back();
      work.pop_back();
      if (!comptime.insert(n).second)
        continue;
      for (const NodePtr &other : program.kids) {
        if (other->kind != N::LetItem || other->text != n ||
            metaprogramItem(*other))
          continue;
        std::set<std::string> uses;
        namesIn(*other, uses);
        for (const std::string &u : uses)
          if (topLevel.count(u) && !comptime.count(u) && !inlined.count(u))
            work.push_back(u);
      }
    }
    for (size_t i = 0; i < program.kids.size(); ++i) {
      const Node &def = *program.kids[i];
      if (def.kind != N::LetItem || !comptime.count(def.text) ||
          metaprogramItem(def) || inlined.count(def.text) ||
          (listed.count(def.text) && !ordinaryFunction(def)))
        continue;
      uint32_t end = i + 1 < program.kids.size()
                         ? program.kids[i + 1]->loc.offset
                         : static_cast<uint32_t>(source.size());
      a.text +=
          cat("@comptime ", canonicalItem(tokens, def.loc.offset, end,
                                          bodyStart(def), nullptr, qualified));
    }
    // Each exported definition must read back as it was written: importers
    // instantiate and run what they parse, and a body read into a contract
    // is a different function from the one proved (#259). The artifact is
    // plain Pia even when the module is literate, so it is parsed as such.
    Diagnostics reread;
    NodePtr back = parseProgram(a.text, reread);
    if (reread.hasErrors() || !back) {
      diags.error(item->loc,
                  cat("the interface '", item->text,
                      "' does not "
                      "parse back from its text",
                      (reread.errors().empty()
                           ? std::string()
                           : cat(": ", reread.errors()[0].message, " at line ",
                                 reread.errors()[0].loc.line, " of it"))));
    } else {
      std::map<std::string, size_t> seen;
      for (const Node *def : exported) {
        size_t nth = seen[def->text]++;
        const Node *copy = nullptr;
        size_t k = 0;
        for (const NodePtr &b : back->kids)
          if (b->kind == N::LetItem && b->text == def->text && k++ == nth) {
            copy = b.get();
            break;
          }
        bool same = copy && sameShape(*def, *copy);
        if (copy && !same) {
          NodePtr ours = clone(*def), theirs = clone(*copy);
          qualifyNames(*ours, importedNames);
          qualifyNames(*theirs, importedNames);
          same = sameShape(*ours, *theirs);
        }
        if (!same)
          diags.error(def->loc, cat("'", def->text,
                                    "' would read back from "
                                    "the interface '",
                                    item->text,
                                    "' as a "
                                    "different definition (#259)"));
      }
    }
    out.push_back(std::move(a));
  }
  return out;
}

std::string InterfaceArtifact::identity() const {
  std::string out;
  size_t line = 0;
  while (line < text.size()) {
    size_t next = text.find('\n', line);
    next = next == std::string::npos ? text.size() : next + 1;
    std::string_view l(text.data() + line, next - line);
    if (l.substr(0, 8) != "@source " && l.substr(0, 9) != "@imports ")
      out += l;
    line = next;
  }
  // What keepsMark writes: names in quotes, which hold no parenthesis.
  static constexpr std::string_view kMark = " @derived(stores(";
  for (size_t at = 0; (at = out.find(kMark, at)) != std::string::npos;) {
    size_t end = out.find("))", at);
    if (end == std::string::npos)
      break;
    out.erase(at, end + 2 - at);
  }
  return out;
}

std::vector<InterfaceArtifact::Derived> InterfaceArtifact::derived() const {
  std::vector<Derived> out;
  if (text.find("@derived(stores(") == std::string::npos)
    return out;
  Diagnostics ignored; // whoever imports it reports them
  NodePtr tree = parseProgram(text, ignored);
  if (!tree)
    return out;
  for (const NodePtr &item : tree->kids) {
    if (item->kind != N::Interface)
      continue;
    for (const NodePtr &k : item->kids) {
      if (k->kind != N::SigVal || k->kids.size() < 2)
        continue;
      auto mark = storesMark(*k->kids[1]);
      if (!mark || !mark->derived)
        continue;
      unsigned i = 0;
      for (const Node *t = k->kids[0]->kids[1].get(); t->kind == N::ArrowType;
           t = t->kids[1].get(), ++i)
        if (t->kids[0]->kids.size() > 1 && !plainType(*t->kids[0]->kids[1]))
          out.push_back({cat(module, ".", k->text), i, t->kids[0]->text,
                         mark->kept.contains(t->kids[0]->text)});
    }
  }
  return out;
}

std::map<std::string, std::vector<NodePtr>> &comptimeDefinitions() {
  struct Notes {
    std::map<std::string, std::vector<NodePtr>> defs;
  };
  return Compilation::current().notes<Notes>().defs;
}

namespace {
std::map<std::string, std::string> &definitionTexts() {
  struct Notes {
    std::map<std::string, std::string> texts;
  };
  return Compilation::current().notes<Notes>().texts;
}
} // namespace

static void namesNoInterface(const std::string &path, SourceLoc at,
                             Diagnostics &diags) {
  diags.error(at, cat("'import ", path,
                      "' names no interface: an import "
                      "names one interface of a module, as in 'import ",
                      path, ".I'"));
}

std::string importList(const Node &program, Diagnostics &diags) {
  std::set<std::string> theories;
  for (const NodePtr &item : program.kids)
    if (item->kind == N::Theory)
      theories.insert(item->text);
  std::string module, provided, imported;
  for (const NodePtr &item : program.kids) {
    if (item->kind == N::ModuleHeader) {
      module = cat("module ", item->text, "\n");
    } else if (item->kind == N::Interface) {
      provided += cat("interface ", item->text, "\n");
    } else if (item->kind == N::Import && !theories.count(item->text)) {
      if (item->text.find('.') == std::string::npos)
        namesNoInterface(item->text, item->loc, diags);
      imported += cat("import ", item->text,
                      item->flags == "trusting" ? " trusting" : "", "\n");
    }
  }
  return cat(module, provided, imported);
}

std::vector<std::string>
importedBitcode(const std::vector<InterfaceArtifact> &imported,
                const std::vector<std::string> &paths) {
  std::vector<std::string> modules, found;
  for (const InterfaceArtifact &a : imported)
    modules.push_back(a.module);
  std::set<std::string> seen;
  while (!modules.empty()) {
    std::string module = std::move(modules.back());
    modules.pop_back();
    if (!seen.insert(module).second)
      continue;
    for (const std::string &dir : paths) {
      std::string beside = cat(dir, "/", module);
      if (!std::ifstream(beside + ".bc"))
        continue;
      found.push_back(beside + ".bc");
      std::ifstream imports(beside + ".imports");
      std::string word, name;
      for (std::string line; std::getline(imports, line);) {
        std::istringstream words(line);
        if (words >> word >> name && word == "import")
          modules.push_back(name.substr(0, name.rfind('.')));
      }
      break;
    }
  }
  return found;
}

namespace {
void giveParts(const Node &entry, Node &item);
void giveStates(const Node &entry, Node &item);
} // namespace

std::string importedDefinitionText(const std::string &qualified) {
  auto it = definitionTexts().find(qualified);
  return it == definitionTexts().end() ? std::string() : it->second;
}

void resolveImports(Node &program, const std::vector<std::string> &paths,
                    Diagnostics &diags, std::vector<InterfaceArtifact> *loaded,
                    const std::vector<std::string> &depPaths,
                    InterfaceFiles *files) {
  std::set<std::string> theories;
  for (const NodePtr &item : program.kids)
    if (item->kind == N::Theory)
      theories.insert(item->text);
  std::set<std::string> seen;
  std::set<std::string> imported;  // `M.f : <shape of its type>`
  std::vector<NodePtr> out;
  bool any = false;
  // The program's own items, which `as` and `{ }` apply to; imported
  // items name things as their own module does.
  std::set<const Node *> own;
  std::set<std::string> binders;
  bindersIn(program, binders);
  // What this file's own items see: its imports, as `as` and `{ }` say.
  Imported visible;
  // The interfaces its imported modules import (`@imports`), which their
  // definitions name things through and this file's items do not (#1383).
  Imported hid;
  std::set<std::string> hidden;
  struct Wanted {
    std::string path;
    bool trusting;
    SourceLoc at;
  };
  std::vector<Wanted> wanted;
  // Loads the interface `path`, imported at `at`: `item` is this file's
  // import, or null for an interface an imported module imports.
  auto load = [&](const std::string &path, SourceLoc at, bool trustingImport,
                  const Node *item) {
    Imported &imp = item ? visible : hid;
    size_t dot = path.rfind('.');
    if (dot == std::string::npos) {
      namesNoInterface(path, at, diags);
      return;
    }
    if (!item) {
      // Loaded already, as an import of this file or of another module.
      if (seen.count(path) || !hidden.insert(path).second)
        return;
    } else if (!seen.insert(path).second) {
      diags.error(at, cat("'", path, "' is already imported"));
      return;
    }
    std::string module = path.substr(0, dot), name = path.substr(dot + 1);
    std::string file = cat(path, ".piai"), found;
    std::optional<std::string> text;
    std::vector<std::string> dirs = paths;
    if (!item)
      dirs.insert(dirs.end(), depPaths.begin(), depPaths.end());
    for (const std::string &dir : dirs) {
      found = dir.empty() ? file : cat(dir, "/", file);
      if (files)
        if (auto kept = files->find(found); kept != files->end()) {
          text = kept->second;
          break;
        }
      if ((text = readFile(found))) {
        if (files)
          files->emplace(found, *text);
        break;
      }
    }
    if (!text) {
      // A module's own imports need not be on this file's path: its
      // definitions are then checked with what this file imports.
      if (item)
        diags.error(at, cat("no interface artifact '", file,
                            "' on the interface path; make it with 'piac "
                            "--emit=interface' and pass its directory with "
                            "--iface-path"));
      return;
    }
    Diagnostics parsed;
    NodePtr artifact = parseProgram(*text, parsed);
    const Node *iface = nullptr, *header = nullptr;
    if (!parsed.hasErrors() && artifact->kids.size() >= 2) {
      header = artifact->kids[0].get();
      iface = artifact->kids[1].get();
    }
    if (!header || header->kind != N::ModuleHeader ||
        iface->kind != N::Interface) {
      std::string why =
          parsed.hasErrors() ? cat(": ", parsed.errors()[0].message) : "";
      diags.error(at, cat("'", found, "' is not an interface artifact", why));
      return;
    }
    if (loaded && item)
      loaded->push_back({module, name, *text});
    if (header->text != module || iface->text != name) {
      diags.error(at, cat("'", found, "' holds '", header->text, ".",
                          iface->text, "', not '", path, "'"));
      return;
    }
    std::string where = cat("'", path, "'");
    // An exported theory is a member too, so a contract that names its
    // items, `T.f x`, names them through the module (ADR 0088).
    std::set<std::string> members;
    for (const NodePtr &k : iface->kids)
      if (k->kind == N::SigVal || k->kind == N::SigType ||
          k->kind == N::SigTheory)
        members.insert(k->text);
    // Shown types and concepts, which an inlined definition names through
    // the module; its calls find the module's functions by their own
    // names, as in the module (ADR 0039, section 6).
    std::set<std::string> typesAndConcepts, inlined;
    for (const NodePtr &k : iface->kids) {
      // Spec functions are named through the module too: they are not
      // overloaded, so the name finds the one definition. So are states.
      if (k->kind == N::SigType || listsState(*k) ||
          (k->kind == N::SigVal && (k->flags == "meta" || k->flags == "spec")))
        typesAndConcepts.insert(k->text);
      if (inlinedSig(*k, *iface))
        inlined.insert(k->text);
    }
    NeededByEntry byEntry;
    byEntry.add(*iface);
    std::set<std::string> exportedTheories;
    for (const NodePtr &k : iface->kids)
      if (k->kind == N::SigTheory)
        exportedTheories.insert(k->text);
    // Exported theories, by name, and whether a model proved them.
    std::map<std::string, bool> theoriesListed;
    for (const NodePtr &k : iface->kids) {
      if (k->kind != N::SigTheory)
        continue;
      std::string status;
      if (!k->kids.empty() && !k->kids[0]->kids.empty())
        status = k->kids[0]->kids[0]->text;
      if (status != "modelled" && status != "trusted") {
        diags.error(at, cat("'", found,
                            "' is not an interface artifact: its "
                            "theory '",
                            k->text,
                            "' has no status, @modelled "
                            "or @trusted"));
        continue;
      }
      theoriesListed[k->text] = status == "modelled";
    }
    std::set<std::string> listed;
    for (const NodePtr &k : iface->kids) {
      if (k->kind == N::Attrs || k->kind == N::Comment ||
          k->kind == N::SigTheory)
        continue;
      // A generic function or a concept comes in with its definition,
      // below. Each entry by its own shape: a plain overload of the same
      // name, such as iota at u8 beside a generic iota, still comes in as
      // a declaration.
      if (k->kind == N::SigVal && inlinedSig(*k, *iface)) {
        imp.items.insert(cat(module, ".", k->text));
        continue;
      }
      if (k->kind == N::SigType) {
        std::string qualified = cat(module, ".", k->text);
        // Two interfaces of one module may show the same type.
        if (!imp.types.insert(qualified).second)
          continue;
        collectCtors(*k, module, imp.ctors);
        out.push_back(importedType(*k, module, members, at));
        continue;
      }
      if (k->kind != N::SigVal) {
        diags.error(at, cat("importing '", k->text, "' from ", where,
                            " is not supported yet"));
        continue;
      }
      if (k->kids[0]->kids[1]->kind == N::TypeKind) {
        diags.error(at, cat("importing the abstract type '", k->text, "' from ",
                            where,
                            " is not supported yet: show "
                            "its definition with '=' (ADR 0039, step 3)"));
        continue;
      }
      // An overload set comes in whole: each overload is its own bodyless
      // item, told apart by its parameter types (ADR 0034), so the calls
      // resolve and link as they do in the defining module.
      std::string sig = shape(*k->kids[0]);
      if (!listed.insert(cat(k->text, " : ", sig)).second) {
        diags.error(at, cat("'", k->text, "' is listed twice in ", where,
                            " with the same type"));
        continue;
      }
      std::string qualified = cat(module, ".", k->text);
      // Two interfaces of one module may list the same function.
      std::string key = qualified;
      key += " : ";
      key += sig;
      if (!imported.insert(key).second)
        continue;
      NodePtr fn = importedFunction(*k, module, members, at, where, diags);
      if (!fn)
        continue;
      imp.items.insert(qualified);
      out.push_back(std::move(fn));
    }
    // The definitions compile-time calls compile (ADR 0097), each named
    // through the module, as are the names they use of each other; a
    // metaprogram's call of one names it so too, as `M.f`.
    std::set<std::string> comptimeNames = typesAndConcepts, ownComptime;
    for (size_t i = 2; i < artifact->kids.size(); ++i) {
      const Node &def = *artifact->kids[i];
      if (def.kind == N::FileAttr && def.text == "comptime" &&
          !def.kids.empty()) {
        comptimeNames.insert(def.kids[0]->text);
        ownComptime.insert(def.kids[0]->text);
      }
    }
    std::set<std::string> metaCalls;
    for (const std::string &n : ownComptime)
      if (members.count(n))
        metaCalls.insert(n);
    std::vector<NodePtr> &compiledHere = comptimeDefinitions()[module];
    compiledHere.clear();
    Positions positions; // from an `@source` item, for the next definition
    for (size_t i = 2; i < artifact->kids.size(); ++i) {
      const Node &def = *artifact->kids[i];
      if (def.kind == N::Comment)
        continue;
      if (def.kind == N::FileAttr && def.text == "comptime") {
        if (def.kids.empty() || def.kids[0]->kind != N::LetItem) {
          diags.error(at, cat("'", found,
                              "' is not an interface artifact: "
                              "'@comptime' holds no definition"));
          continue;
        }
        NodePtr copy = clone(*def.kids[0]);
        copy->text = cat(module, ".", copy->text);
        std::set<std::string> params;
        for (const NodePtr &p : copy->kids[0]->kids)
          if (p->kind == N::Param)
            params.insert(p->text);
        qualify(*copy, module, comptimeNames, params, params);
        relocate(*copy, at);
        compiledHere.push_back(std::move(copy));
        continue;
      }
      // The interfaces the module imports, loaded after this file's own
      // imports for its definitions (#1383).
      if (def.kind == N::FileAttr && def.text == "imports") {
        for (const NodePtr &s : def.kids) {
          std::string dep = unquote(s->text);
          const std::string mark = " trusting";
          bool trusts =
              dep.size() > mark.size() &&
              dep.compare(dep.size() - mark.size(), mark.size(), mark) == 0;
          if (trusts)
            dep.resize(dep.size() - mark.size());
          wanted.push_back({dep, trusts, at});
        }
        continue;
      }
      if (def.kind == N::FileAttr && def.text == "source") {
        positions = readPositions(def);
        continue;
      }
      // An `@source` item is for the definition right after it.
      Positions here = std::exchange(positions, {});
      if (def.kind == N::Theory && theoriesListed.count(def.text)) {
        std::string qualified = cat(module, ".", def.text);
        if (!imported.insert(cat(qualified, " = theory")).second)
          continue;
        imp.theories.insert(qualified);
        bool modelled = theoriesListed.at(def.text);
        std::vector<std::string> axioms;
        for (const NodePtr &m : def.kids) {
          if (m->kind == N::SortItem) {
            imp.types.insert(cat(qualified, ".", m->text));
            continue;
          }
          if (m->kind != N::LetItem || hasWord(m->flags, "refutable"))
            continue;
          imp.items.insert(cat(qualified, ".", m->text));
          if (hasWord(m->flags, "axiom"))
            axioms.push_back(m->text);
        }
        // A trusted theory's axioms are facts no model proved, so the
        // importer says it trusts them (ADR 0088, section 2).
        bool trusting = trustingImport;
        if (!modelled && !trusting) {
          std::string list;
          for (const std::string &x : axioms)
            list += cat((list.empty() ? "'" : ", '"), qualified, ".", x, "'");
          diags.error(at, cat(where, " exports the theory '", qualified,
                              "', whose ",
                              (axioms.size() == 1 ? "axiom " : "axioms "), list,
                              " no model proved; "
                              "write 'import ",
                              path,
                              " trusting' to trust "
                              "them (ADR 0088)"));
          continue;
        }
        NodePtr copy = clone(def);
        // What the axioms must not imply is checked where the theory is
        // declared, and no importer may use it (ADR 0102, section 3).
        copy->kids.erase(std::remove_if(copy->kids.begin(), copy->kids.end(),
                                        [](const NodePtr &m) {
                                          return m->kind == N::LetItem &&
                                                 hasWord(m->flags, "refutable");
                                        }),
                         copy->kids.end());
        copy->text = qualified;
        copy->flags = std::string("imported ") +
                      (modelled ? "proved" : "trusted") +
                      (trusting ? " trusting" : "") +
                      (hasWord(def.flags, "generic") ? " generic" : "");
        // Its own members are qualified by the theory itself, when it is
        // flattened; the module's types and spec functions, here. So are
        // the parameters of a theory over types (#1404).
        std::set<std::string> own;
        for (const NodePtr &m : def.kids) {
          own.insert(m->text);
          if (m->kind == N::Params)
            for (const NodePtr &p : m->kids)
              own.insert(p->text);
        }
        std::set<std::string> outer;
        for (const std::string &x : typesAndConcepts)
          if (!own.count(x))
            outer.insert(x);
        qualify(*copy, module, outer, {}, {});
        // What a member binds is seen beside its module's names, not the
        // importer's (IRGen's scopeModule).
        for (const NodePtr &m : copy->kids)
          if (m->kind == N::LetItem)
            m->flags +=
                m->flags.empty() ? cat("in:", module) : cat(" in:", module);
        relocate(*copy, at);
        out.push_back(std::move(copy));
        continue;
      }
      // A static of a type the interface lists (ADR 0120, section 2),
      // which this module's exported generic functions thread.
      bool isStatic =
          def.kind == N::LetItem && staticItem(def) &&
          typesAndConcepts.count(def.text.substr(0, def.text.find('.')));
      if (!isStatic && (def.kind != N::LetItem || !inlined.contains(def.text) ||
                        (!inlinedItem(def) && !byEntry.has(def)))) {
        diags.error(at, cat("'", found,
                            "' is not an interface artifact: it "
                            "defines '",
                            def.text,
                            "', which is not a generic "
                            "function, spec function or concept the interface "
                            "lists"));
        continue;
      }
      uint32_t end = i + 1 < artifact->kids.size()
                         ? artifact->kids[i + 1]->loc.offset
                         : static_cast<uint32_t>(text->size());
      if (def.loc.offset < end)
        definitionTexts()[cat(module, ".", def.text)] =
            text->substr(def.loc.offset, end - def.loc.offset);
      NodePtr copy = clone(def);
      copy->text = cat(module, ".", def.text);
      copy->flags +=
          copy->flags.empty() ? cat("from:", module) : cat(" from:", module);
      // A definition may leave `@suspends` to its interface (#77).
      if (byEntry.suspending.has(def) && copy->kids[1]->kids.size() > 1) {
        Node &attrs = *copy->kids[1]->kids[1];
        if (std::none_of(attrs.kids.begin(), attrs.kids.end(),
                         [](const NodePtr &a) { return isReenters(*a); }))
          attrs.add(makeNode(N::Attribute, def.loc, "suspends"));
      }
      // So may it leave the parts of parameters that it changes.
      auto named = [&](const NodePtr &k) {
        return k->kind == N::SigVal && k->text == def.text;
      };
      bool overloaded =
          std::count_if(iface->kids.begin(), iface->kids.end(), named) > 1;
      for (const NodePtr &k : iface->kids)
        if (named(k) && meetsEntry(def, *k, overloaded)) {
          giveStates(*k, *copy);
          giveParts(*k, *copy);
        }
      if (!imported.insert(cat(copy->text, " = ", shape(*copy))).second)
        continue;
      // Parameters keep their names; no binding shadows a member, since
      // Pia has no shadowing.
      std::set<std::string> params;
      for (const NodePtr &p : copy->kids[0]->kids)
        if (p->kind == N::Param)
          params.insert(p->text);
      qualify(*copy, module, typesAndConcepts, params, params,
              exportedTheories);
      // A type of the importer's own by that name is another.
      preorder(*copy, [](Node &n) {
        if (literalType(n))
          n.flags = "core";
        return true;
      });
      if (metaprogramItem(*copy) && !metaCalls.empty())
        qualifyCalls(*copy, module, metaCalls, params, false);
      relocate(*copy, at, def.loc.offset, here);
      out.push_back(std::move(copy));
    }
    imp.modules.insert(module);
    if (!item)
      return;
    for (const NodePtr &k : item->kids) {
      if (k->kind != N::Name)
        continue;
      if (k->flags == "as") {
        if (binders.count(k->text) || imp.aliases.count(k->text) ||
            imp.unqualified.count(k->text))
          diags.error(k->loc, cat("'", k->text,
                                  "' is already a name in this "
                                  "file, so it cannot also name the module '",
                                  module, "'"));
        else
          imp.aliases[k->text] = module;
        continue;
      }
      if (!members.count(k->text)) {
        diags.error(k->loc,
                    cat("the interface ", where, " has no '", k->text, "'"));
        continue;
      }
      std::string qualified = cat(module, ".", k->text);
      auto prior = imp.unqualified.find(k->text);
      if (prior != imp.unqualified.end() && prior->second == qualified)
        continue;  // two interfaces of one module may list it
      if (binders.count(k->text) || prior != imp.unqualified.end() ||
          imp.aliases.count(k->text))
        diags.error(k->loc, cat("importing '", k->text,
                                "' unqualified would "
                                "shadow ",
                                (prior != imp.unqualified.end()
                                     ? cat("'", prior->second, "'")
                                     : "a name this file binds"),
                                "; use '", qualified, "' instead (ADR 0022)"));
      else
        imp.unqualified[k->text] = qualified;
    }
  };
  for (NodePtr &item : program.kids) {
    if (item->kind != N::Import || theories.count(item->text)) {
      own.insert(item.get());
      out.push_back(std::move(item));
      continue;
    }
    any = true;
    load(item->text, item->loc, item->flags == "trusting", item.get());
  }
  // Each is loaded once, after this file's own imports, so one that is
  // also this file's is in its scope.
  // By index, and each copied: loading one may add to `wanted`.
  for (size_t i = 0; i < wanted.size(); ++i) { // NOLINT(modernize-loop-convert)
    Wanted w = wanted[i]; // NOLINT(performance-unnecessary-copy-initialization)
    load(w.path, w.at, w.trusting, nullptr);
  }
  program.kids = std::move(out);
  // An imported definition names what its own module imports.
  Imported all = visible;
  all.modules.insert(hid.modules.begin(), hid.modules.end());
  all.items.insert(hid.items.begin(), hid.items.end());
  all.types.insert(hid.types.begin(), hid.types.end());
  all.ctors.insert(hid.ctors.begin(), hid.ctors.end());
  if (any)
    for (NodePtr &item : program.kids) {
      if (own.count(item.get()))
        rewrite(*item, visible, diags);
      else
        resolveDotted(*item, all);
    }
}

namespace {

// A clause that is part of what a function promises its callers. A
// `decreases` measure is about the body, so a definition that states only
// one still takes its interface's contract.
bool callerClause(const Node &c) {
  return c.kind == N::Requires || c.kind == N::Ensures || c.kind == N::Costs ||
         c.kind == N::Reads || c.kind == N::Tells;
}

bool statesContract(const Node &item) {
  for (const NodePtr &c : item.kids[2]->kids)
    if (callerClause(*c))
      return true;
  return false;
}

} // namespace

// The parameter domains of a sig entry's arrow type, outermost first.
std::vector<const Node *> domainsOf(const Node &val) {
  std::vector<const Node *> out;
  for (const Node *cur = val.kids[0]->kids[1].get(); cur->kind == N::ArrowType;
       cur = cur->kids[1].get())
    out.push_back(cur->kids[0].get());
  return out;
}

namespace {

// Whether a definition's parameters have the types an entry's domains
// name, as written. Only overloads need this: a name defined once is
// matched by its arity, and `checkInterface` checks its types.
bool sameParamTypes(const Node &item, const std::vector<const Node *> &doms) {
  const Node &params = *item.kids[0];
  for (size_t i = 0; i < doms.size(); ++i) {
    const Node &p = *params.kids[i];
    if (p.kind != N::Param || p.kids.empty() || p.kids[0]->kids.size() < 2 ||
        doms[i]->kids.size() < 2 ||
        !sameShape(*p.kids[0]->kids[1], *doms[i]->kids[1]))
      return false;
  }
  return true;
}

// The names a contract binds itself: quantifier binders and patterns.
void contractBinders(const Node &root, std::set<std::string> &out) {
  preorder(root, [&](const Node &n) {
    if (n.kind == N::Binder || n.kind == N::RangeBinder || n.kind == N::PVar)
      out.insert(n.text);
    return true;
  });
}

void renameParams(Node &root, const std::map<std::string, std::string> &to) {
  preorder(root, [&](Node &n) {
    if (n.kind == N::Name && n.flags.empty())
      if (auto it = to.find(n.text); it != to.end())
        n.text = it->second;
    return true;
  });
}

struct Entry {
  const Node *iface;
  const Node *val;
};

} // namespace

bool listsState(const Node &entry) {
  return entry.kind == N::SigVal && entry.flags.empty() &&
         entry.kids.size() > 2 && entry.kids[0]->kids.size() > 1 &&
         entry.kids[0]->kids[0]->text == "fixed" &&
         entry.kids[0]->kids[1]->kind != N::ArrowType &&
         !findSigEmbedAttr(entry);
}

bool meetsEntry(const Node &item, const Node &entry, bool overloaded) {
  std::vector<const Node *> doms = domainsOf(entry);
  return item.text == entry.text && doms.size() == item.kids[0]->kids.size() &&
         (!overloaded || sameParamTypes(item, doms));
}

void takeEntryContract(Node &item, const Node &entry) {
  std::map<std::string, std::string> rename;
  std::vector<const Node *> doms = domainsOf(entry);
  for (size_t i = 0; i < doms.size(); ++i)
    if (const Node &p = *item.kids[0]->kids[i]; p.kind == N::Param)
      rename[doms[i]->text] = p.text;
  auto contracts = makeNode(N::Contracts, item.kids[2]->loc);
  contracts->flags = "inherited";
  for (const NodePtr &c : entry.kids[2]->kids)
    if (callerClause(*c)) {
      NodePtr copy = clone(*c);
      renameParams(*copy, rename);
      contracts->add(std::move(copy));
    }
  item.kids[2] = std::move(contracts);
}

std::vector<InheritedContract>
inheritedContracts(const Node &program, Diagnostics &diags, bool listed) {
  std::vector<InheritedContract> out;
  const Node *header = nullptr;
  std::map<std::string, const Node *> interfaces;
  for (const NodePtr &item : program.kids) {
    if (item->kind == N::ModuleHeader)
      header = item.get();
    if (item->kind == N::Interface)
      interfaces.emplace(item->text, item.get());
  }
  if (!header || header->kids.size() < 2)
    return out;
  // The ordinary functions, spec functions and lemmas the claimed
  // interfaces list with a contract. A spec function is exported with its
  // definition, so the contract it takes is the one importers see, and it
  // is proved like any other (#591). A generic takes its interface's
  // contract the same way (#1197): it is proved once over its type
  // parameters, and its interface artifact states the clauses it took.
  std::map<std::string, std::vector<Entry>> entries;
  std::set<std::string> claimed;
  for (const NodePtr &path : header->kids[1]->kids) {
    auto it = interfaces.find(path->text);
    if (it == interfaces.end() || !claimed.insert(path->text).second)
      continue;
    for (const NodePtr &k : it->second->kids) {
      const Node &val = *k;
      if (val.kind != N::SigVal || val.kids.size() < 3 || val.flags == "meta")
        continue;
      bool any = listed;
      for (const NodePtr &c : val.kids[2]->kids)
        any = any || callerClause(*c);
      if (any)
        entries[val.text].push_back({it->second, &val});
    }
  }
  if (entries.empty())
    return out;
  std::map<std::string, unsigned> defined;
  for (const NodePtr &item : program.kids)
    if (item->kind == N::LetItem)
      ++defined[item->text];
  for (size_t index = 0; index < program.kids.size(); ++index) {
    const NodePtr &item = program.kids[index];
    if (item->kind != N::LetItem || item->kids.size() < 4 ||
        metaprogramItem(*item) || (!listed && statesContract(*item)))
      continue;
    auto e = entries.find(item->text);
    if (e == entries.end())
      continue;
    // Each entry this definition meets: one per interface that lists it.
    std::vector<Entry> mine;
    for (const Entry &x : e->second) {
      std::vector<const Node *> doms = domainsOf(*x.val);
      if (doms.size() != item->kids[0]->kids.size())
        continue;
      if (defined[item->text] > 1 && !sameParamTypes(*item, doms))
        continue;
      mine.push_back(x);
    }
    if (mine.empty())
      continue;
    // Two interfaces that promise different things leave no one contract
    // to take, so the definition states the one that meets both.
    std::vector<const Node *> first = domainsOf(*mine[0].val);
    for (size_t i = 1; i < mine.size(); ++i) {
      std::vector<const Node *> doms = domainsOf(*mine[i].val);
      bool same = mine[i].val->kids[2]->kids.size() ==
                  mine[0].val->kids[2]->kids.size();
      for (size_t j = 0; same && j < doms.size(); ++j)
        same = doms[j]->text == first[j]->text;
      same = same && sameShape(*mine[i].val->kids[2], *mine[0].val->kids[2]);
      if (same)
        continue;
      diags.error(item->loc,
                  cat("'", item->text,
                      "' states no contract, and the "
                      "interfaces '",
                      mine[0].iface->text, "' and '", mine[i].iface->text,
                      "' give it different ones; state "
                      "the contract that meets both on the definition"));
      mine.clear();
      break;
    }
    if (mine.empty())
      continue;
    // The interface names the parameters its own way; the copy uses the
    // definition's names.
    std::map<std::string, std::string> rename;
    std::set<std::string> targets;
    const Node &params = *item->kids[0];
    for (size_t i = 0; i < first.size(); ++i) {
      if (params.kids[i]->kind != N::Param || first[i]->text.empty())
        continue;
      targets.insert(params.kids[i]->text);
      if (first[i]->text != params.kids[i]->text)
        rename[first[i]->text] = params.kids[i]->text;
    }
    std::set<std::string> bound;
    contractBinders(*mine[0].val->kids[2], bound);
    std::string clash;
    if (!rename.empty())
      for (const std::string &b : bound)
        if (targets.count(b))
          clash = b;
    if (!clash.empty()) {
      diags.error(item->loc,
                  cat("'", item->text,
                      "' takes its contract from the "
                      "interface '",
                      mine[0].iface->text, "', which binds '", clash,
                      "', the name of one of its parameters; rename the "
                      "parameter or the binder"));
      continue;
    }
    out.push_back({index, mine[0].iface, mine[0].val, std::move(rename)});
  }
  return out;
}

namespace {

// `@changes(d.depth)` on an `inout` parameter `d` (ADR 0144, section 2) says
// that `d`'s other fields are as they were. Each is an `ensures` from here
// on, which the function is proved to meet and its callers use.
class FieldFrames {
public:
  FieldFrames(const Node &program, Diagnostics &diags) : diags_(diags) {
    // A type that the module leaves to its interface is found there.
    for (const NodePtr &item : program.kids)
      if (item->kind == N::Interface)
        for (const NodePtr &k : item->kids)
          if (k->kind == N::SigType && !k->kids.empty())
            types_[k->text] = k->kids[0].get();
    for (const NodePtr &item : program.kids)
      if (item->kind == N::LetItem && item->kids.size() > 3)
        types_[item->text] = item->kids[3].get();
  }

  // Takes the parts out of the marks in `attrs`, and gives `contracts` the
  // clauses they stand for. `params` are the parameters' annotations.
  void take(Node &attrs, const std::map<std::string, const Node *> &params,
            Node &contracts) {
    std::map<std::string, std::vector<Part>> parts;
    for (const NodePtr &a : attrs.kids) {
      if (a->text != "changes")
        continue;
      dropIf(a->kids, [&](const NodePtr &arg) {
        std::optional<std::string> name = dotted(*arg);
        if (!name)
          return false;
        size_t dot = name->find('.');
        auto p = params.find(name->substr(0, dot));
        if (dot == std::string::npos || p == params.end())
          return false;
        if (!hasWord(p->second->kids[0]->text, "inout")) {
          diags_.error(arg->loc, cat("'", p->first,
                                     "' is not 'inout', so a call cannot "
                                     "change a part of it"));
          return true;
        }
        parts[p->first].push_back({name->substr(dot + 1), arg->loc});
        return true;
      });
    }
    dropIf(attrs.kids, [](const NodePtr &a) {
      return a->text == "changes" && a->kids.empty();
    });
    for (const auto &[param, named] : parts) {
      auto root = makeNode(N::Name, named.front().loc, param);
      frame(*root, param, *params.at(param)->kids[1], named, contracts);
    }
  }

private:
  struct Part {
    std::string path; // `at.x` of `d.at.x`
    SourceLoc loc;
  };

  template <class Kids, class Fn>
  static void dropIf(Kids &kids, const Fn &drop) {
    kids.erase(std::remove_if(kids.begin(), kids.end(), drop), kids.end());
  }

  // The fields of the record type `type`, or null where it is none.
  const Node *fieldsOf(const Node &type) const {
    const Node *t = &type;
    if (t->kind == N::TypeApp && !t->kids.empty())
      t = t->kids[0].get();
    if (t->kind != N::TypeName)
      return nullptr;
    auto it = types_.find(t->text);
    if (it == types_.end())
      return nullptr;
    const Node *value = it->second;
    if (value->kind == N::Lambda && !value->kids.empty())
      value = value->kids.back().get();
    if (value->kind != N::TypeValue || value->kids.empty())
      return nullptr;
    const Node *record = value->kids[0].get();
    // `type t = u`, another name of the type.
    if (hasWord(value->flags, "alias"))
      return fieldsOf(*record);
    return record->kind == N::RecordType ? record : nullptr;
  }

  // Clauses for all of `value`, a `type`, but what `named` names.
  void frame(const Node &value, const std::string &shown, const Node &type,
             const std::vector<Part> &named, Node &contracts) {
    const Node *record = fieldsOf(type);
    if (!record) {
      diags_.error(named.front().loc,
                   cat("'@changes' names a part of '", shown,
                       "', whose type is not a record with fields known here"));
      return;
    }
    std::map<std::string, std::vector<Part>> below;
    for (const Part &p : named) {
      size_t dot = p.path.find('.');
      std::vector<Part> &in = below[p.path.substr(0, dot)];
      in.push_back(
          {dot == std::string::npos ? "" : p.path.substr(dot + 1), p.loc});
    }
    for (const NodePtr &f : record->kids) {
      if (f->kind != N::FieldDecl)
        continue;
      auto at = named.front().loc;
      auto field = makeNode(N::Field, at, f->text);
      field->add(clone(value));
      std::string name = cat(shown, ".", f->text);
      if (auto it = below.find(f->text); it != below.end()) {
        bool whole = std::any_of(it->second.begin(), it->second.end(),
                                 [](const Part &p) { return p.path.empty(); });
        if (!whole)
          frame(*field, name, *f->kids[0]->kids[1], it->second, contracts);
        below.erase(it);
        continue;
      }
      auto same = makeNode(N::Binary, at, "=");
      same->flags = "same_value"; // Gen::kSameValue
      auto old = makeNode(N::Apply, at);
      old->add(makeNode(N::Name, at, "old"));
      old->add(clone(*field));
      same->add(std::move(field));
      same->add(std::move(old));
      auto ensures = makeNode(
          N::Ensures, at,
          cat("'", name, "' is as it was, as '@changes' does not name it"));
      ensures->add(std::move(same));
      // Before any `with`, as a clause that is written is.
      auto end =
          std::find_if(contracts.kids.begin(), contracts.kids.end(),
                       [](const NodePtr &c) { return c->kind == N::Reveal; });
      contracts.kids.insert(end, std::move(ensures));
    }
    for (const auto &[name, parts] : below)
      diags_.error(parts.front().loc,
                   cat("'", shown, "' has no field '", name, "'"));
  }

  Diagnostics &diags_;
  std::map<std::string, const Node *> types_;
};

// Whether a mark in `attrs` names a part of something.
bool namesPart(const Node &attrs) {
  for (const NodePtr &a : attrs.kids)
    if (a->text == "changes")
      for (const NodePtr &arg : a->kids)
        if (arg->kind == N::Field)
          return true;
  return false;
}

// Gives what the marks in `entry` name, where `is` holds of it, to the
// definition `item`, which has names of its own for the parameters.
void giveMarks(const Node &entry, Node &item,
               const std::function<bool(const Node &)> &is) {
  std::map<std::string, std::string> rename;
  std::vector<const Node *> doms = domainsOf(entry);
  for (size_t i = 0; i < doms.size(); ++i)
    if (const Node &p = *item.kids[0]->kids[i]; p.kind == N::Param)
      rename[doms[i]->text] = p.text;
  for (const NodePtr &a : entry.kids[1]->kids) {
    if (a->text != "changes")
      continue;
    NodePtr mark = clone(*a);
    mark->kids.erase(std::remove_if(mark->kids.begin(), mark->kids.end(),
                                    [&](const NodePtr &k) { return !is(*k); }),
                     mark->kids.end());
    renameParams(*mark, rename);
    if (!mark->kids.empty())
      item.kids[1]->kids[1]->add(std::move(mark));
  }
}

void giveParts(const Node &entry, Node &item) {
  if (entry.kids.size() < 2 || item.kids[1]->kids.size() < 2 ||
      !namesPart(*entry.kids[1]))
    return;
  giveMarks(entry, item, [](const Node &k) { return k.kind == N::Field; });
}

// As giveParts, of the states that a definition leaves to its entry to name,
// each `line` or `line r.id`. One that names any names all of them.
void giveStates(const Node &entry, Node &item) {
  auto state = [](const Node &k) {
    return k.kind == N::Name || k.kind == N::Apply;
  };
  if (entry.kids.size() < 2 || item.kids[1]->kids.size() < 2)
    return;
  for (const NodePtr &a : item.kids[1]->kids[1]->kids)
    if (a->text == "changes" &&
        std::any_of(a->kids.begin(), a->kids.end(),
                    [&](const NodePtr &k) { return state(*k); }))
      return;
  giveMarks(entry, item, state);
}

void takeFieldFrames(Node &program, Diagnostics &diags) {
  // Entries and requirements first, so that a definition with a contract of
  // its own is held to what its entry says of parts too.
  std::map<std::string, unsigned> defined;
  std::map<std::string, std::vector<Node *>> items;
  for (const NodePtr &item : program.kids)
    if (item->kind == N::LetItem && item->kids.size() > 2) {
      ++defined[item->text];
      items[item->text].push_back(item.get());
    }
  for (const NodePtr &iface : program.kids)
    if (iface->kind == N::Interface)
      for (const NodePtr &k : iface->kids)
        if (k->kind == N::SigVal && k->kids.size() > 2 &&
            k->kids[1]->kind == N::Attrs)
          for (Node *item : items[k->text])
            if (statesContract(*item) &&
                meetsEntry(*item, *k, defined[item->text] > 1))
              giveParts(*k, *item);

  FieldFrames frames(program, diags);
  preorder(program, [&](Node &n) {
    std::map<std::string, const Node *> params;
    if (n.kind == N::SigVal && n.kids.size() > 2 &&
        n.kids[1]->kind == N::Attrs && namesPart(*n.kids[1])) {
      for (const Node *d : domainsOf(n))
        if (!d->kids.empty() || d->kind != N::ParamUnit)
          params[d->text] = d;
      frames.take(*n.kids[1], params, *n.kids[2]);
    } else if (n.kind == N::LetItem && n.kids.size() > 2 &&
               n.kids[1]->kids.size() > 1 && namesPart(*n.kids[1]->kids[1])) {
      for (const NodePtr &p : n.kids[0]->kids)
        if (p->kind == N::Param && !p->kids.empty())
          params[p->text] = p->kids[0].get();
      frames.take(*n.kids[1]->kids[1], params, *n.kids[2]);
    }
    return true;
  });
}

} // namespace

// As inheritInterfaceContracts, of the clauses as they are written.
static void takeEntryClauses(Node &program, Diagnostics &diags) {
  for (InheritedContract &h : inheritedContracts(program, diags)) {
    Node &contracts = *program.kids[h.item]->kids[2];
    // Marked, so that IRGen does not prove that the interface's contract
    // implies itself (#1293), nor try to where no lemma over the
    // definition can be formed, as for a collective's (ADR 0086).
    contracts.flags = "inherited";
    // Before any `with`, where the clauses would be written: a spec
    // function's are written so in its interface artifact (#591).
    auto at =
        std::find_if(contracts.kids.begin(), contracts.kids.end(),
                     [](const NodePtr &c) { return c->kind == N::Reveal; });
    std::vector<NodePtr> copies;
    for (const NodePtr &c : h.entry->kids[2]->kids) {
      if (!callerClause(*c))
        continue;
      NodePtr copy = clone(*c);
      renameParams(*copy, h.rename);
      copies.push_back(std::move(copy));
    }
    contracts.kids.insert(at, std::make_move_iterator(copies.begin()),
                          std::make_move_iterator(copies.end()));
  }
}

void inheritInterfaceContracts(Node &program, Diagnostics &diags) {
  Sides sides(program, diags);
  sides.take();
  takeNamedStates(program, diags);
  sides.clauses();
  takeFieldFrames(program, diags);
  takeEntryClauses(program, diags);
  sides.stands();
}

bool inheritInterfaceTypes(Node &program, Diagnostics &diags) {
  const Node *header = nullptr;
  std::map<std::string, size_t> ifaceIndex;
  std::set<std::string> definedTypes;
  for (size_t i = 0; i < program.kids.size(); ++i) {
    const Node &item = *program.kids[i];
    if (item.kind == N::ModuleHeader)
      header = &item;
    else if (item.kind == N::Interface)
      ifaceIndex.emplace(item.text, i);
    else if (item.kind == N::LetItem && item.kids.size() >= 4) {
      const Node &v = *item.kids[3];
      bool isType =
          v.kind == N::TypeValue || (v.kind == N::Lambda && !v.kids.empty() &&
                                     v.kids.back()->kind == N::TypeValue);
      if (isType)
        definedTypes.insert(item.text);
    }
  }
  if (!header || header->kids.size() < 2)
    return false;

  struct ShownType {
    size_t ifacePos;
    std::string ifaceName;
    const Node *sigType;
  };
  std::map<std::string, ShownType> seen;
  std::set<std::string> conflicting;
  std::vector<std::string> order;
  std::set<std::string> claimed;
  for (const NodePtr &path : header->kids[1]->kids) {
    auto it = ifaceIndex.find(path->text);
    if (it == ifaceIndex.end() || !claimed.insert(path->text).second)
      continue;
    const Node &iface = *program.kids[it->second];
    for (const NodePtr &k : iface.kids) {
      if (k->kind != N::SigType || k->kids.empty())
        continue;
      if (definedTypes.count(k->text))
        continue;
      auto prev = seen.find(k->text);
      if (prev == seen.end()) {
        seen.emplace(k->text, ShownType{it->second, iface.text, k.get()});
        order.push_back(k->text);
      } else if (!conflicting.count(k->text)) {
        const Node &first = *prev->second.sigType;
        if (first.flags != k->flags ||
            !sameShape(*first.kids[0], *k->kids[0])) {
          diags.error(k->loc, cat("the interfaces '", prev->second.ifaceName,
                                  "' and '", iface.text, "' define the type '",
                                  k->text, "' differently"));
          conflicting.insert(k->text);
        }
      }
    }
  }
  if (order.empty())
    return false;

  // Group synthesized types by the interface that defines them, preserving
  // declaration order within each interface so later types can name earlier
  // ones, and insert each group right after its interface.
  std::map<size_t, std::vector<NodePtr>> byIface;
  bool added = false;
  for (const std::string &name : order) {
    if (conflicting.count(name))
      continue;
    const ShownType &st = seen.at(name);
    const Node &sig = *st.sigType;
    auto item = makeNode(N::LetItem, sig.loc, sig.text);
    item->flags = sig.flags;
    item->add(makeNode(N::Params, sig.loc));
    item->add(makeNode(N::None, sig.loc));
    item->add(makeNode(N::Contracts, sig.loc));
    item->add(clone(*sig.kids[0]));
    byIface[st.ifacePos].push_back(std::move(item));
    added = true;
  }
  for (auto it = byIface.rbegin(); it != byIface.rend(); ++it) {
    auto pos = program.kids.begin() + static_cast<ptrdiff_t>(it->first + 1);
    program.kids.insert(pos, std::make_move_iterator(it->second.begin()),
                        std::make_move_iterator(it->second.end()));
  }
  return added;
}

}  // namespace pia::syntax
