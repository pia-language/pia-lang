// ADR 0062, amended (#711, Dean 2026-12-10): the concepts Eq (and so Hash
// and Ord) and Pia.Mem.Release.Release require `weight`, a number that
// bounds what `same`, `hash` and `release` cost on a value, so a container
// over them states proved cost bounds. A type that met one of them before
// meets it again once it has a weight.
//
// The rule reads the syntax alone. For each concrete type the file
// declares, with a `same`, `hash` or `release` of the concepts' shape and
// no `weight` in the same file, it adds `let weight (a : T) : usize = 0`
// before the first of them. That weight is right for a compare, hash or
// release that calls nothing and has no loop. Where it is too small, the
// proof of the instance says that the cost on calls or iterations is not
// within its bound, so a wrong weight never proves. A generic instance,
// over a type parameter, is reported with no rewrite, since its weight
// depends on its parameters' (Pia.Core.Option's is one more than its
// value's).

#include <algorithm>
#include <regex>
#include <set>
#include <string>
#include <string_view>

#include "migrate/rules/Rules.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;

// The type an instance function is at, or "" when the item is not one.
// `generic` says the signature has a type parameter.
std::string instanceType(std::string_view sig, bool &generic) {
  // Type and region parameters, `(t : type where ...)`, `(r : region)`,
  // may come first.
  static const std::string params =
      R"((?:\(\s*\w+\s*:\s*(?:type|region)[^()]*\)\s*)*)";
  static const std::regex same(
      R"(^let\s+same\s*)" + params +
      R"(\(\s*\w+\s*:\s*([^()]+?)\s*\)\s*\(\s*\w+\s*:\s*\1\s*\)\s*:\s*bool)");
  static const std::regex hash(R"(^let\s+hash\s*)" + params +
                               R"(\(\s*\w+\s*:\s*([^()]+?)\s*\)\s*:\s*u64)");
  static const std::regex release(R"(^let\s+release\s*)" + params +
                                  R"(\(\s*\w+\s*:\s*region\s*\)\s*)" + params +
                                  R"(\(\s*\w+\s*:\s*moved\s+([^()]+?)\s*\))");
  std::string text(sig);
  generic = text.find("type where") != std::string::npos ||
            text.find(": type)") != std::string::npos;
  std::smatch m;
  if (std::regex_search(text, m, same) || std::regex_search(text, m, hash) ||
      std::regex_search(text, m, release))
    return m[1].str();
  return "";
}

// The type a `weight` is at, or "".
std::string weightType(std::string_view sig) {
  static const std::regex weight(
      R"(^let\s+(?:spec\s+)?weight\s*(?:\(\s*\w+\s*:\s*(?:type|region)[^()]*\)\s*)*\(\s*\w+\s*:\s*([^()]+?)\s*\)\s*:\s*usize)");
  std::string text(sig);
  std::smatch m;
  if (std::regex_search(text, m, weight))
    return m[1].str();
  return "";
}

void find(const Rule &rule, const Node &program, std::string_view source,
          std::vector<syntax::Lint> &out) {
  struct Item {
    const Node *node;
    std::string_view sig;
  };
  std::vector<Item> items;
  std::set<std::string> weighed;
  // The types this file declares, `let pixel = type ...` or a type
  // function, `let pair = let (t : type) => type ...`. Only their
  // instances can lack a weight: the library's types have theirs.
  std::set<std::string> declared;
  static const std::regex typeDecl(R"(^let\s+(\w+)\s*=\s*(?:type\b|let\s*\())");
  // A top-level item's text runs to the next item's start; its signature
  // to the first `=` that starts a line.
  for (size_t i = 0; i < program.kids.size(); ++i) {
    const Node &item = *program.kids[i];
    if (item.kind != NodeKind::LetItem)
      continue;
    size_t from = item.loc.offset;
    size_t to = i + 1 < program.kids.size() ? program.kids[i + 1]->loc.offset
                                            : source.size();
    if (from >= to || to > source.size())
      continue;
    std::string_view text = source.substr(from, to - from);
    std::string_view sig = text.substr(0, text.find("\n="));
    std::smatch d;
    std::string head(text.substr(0, std::min<size_t>(text.size(), 200)));
    if (std::regex_search(head, d, typeDecl))
      declared.insert(d[1].str());
    std::string w = weightType(sig);
    if (!w.empty())
      weighed.insert(w);
    items.push_back({&item, sig});
  }
  std::set<std::string> done;
  for (const Item &it : items) {
    bool generic = false;
    std::string t = instanceType(it.sig, generic);
    if (t.empty() || weighed.count(t) || done.count(t))
      continue;
    // The type's name, before any type arguments: `pair` of `pair t`.
    std::string name = t.substr(0, t.find(' '));
    if (!declared.count(name))
      continue;
    done.insert(t);
    syntax::Lint l;
    l.name = rule.id;
    l.loc = it.node->loc;
    l.end = it.node->loc.offset;
    if (generic) {
      l.message = "'" + it.node->text + "' is an instance at '" + t +
                  "' of Eq, Hash or Release, which require 'weight' since " +
                  rule.adr +
                  ": add a generic 'weight' that bounds what it costs, from "
                  "its type parameters' weights";
      l.preferred = false;
      out.push_back(std::move(l));
      continue;
    }
    l.message = "'" + t +
                "' meets Eq, Hash or Release only with a 'weight' since " +
                rule.adr + ", which bounds the calls and iterations of its '" +
                it.node->text +
                "'; 0 fits one that calls nothing and has no loop, and its "
                "proof says when it needs more";
    l.preferred = true;
    l.fixTitle = "Add 'weight' for " + t;
    l.edits.push_back({it.node->loc.offset, it.node->loc.offset,
                       "let weight (a : " + t + ") : usize = 0\n\n"});
    out.push_back(std::move(l));
  }
}

} // namespace

Rule eqWeight() {
  return {"eq-weight",
          "0.1.0+1135",
          "Eq, Hash and Release require 'weight', which bounds what same, "
          "hash and release cost, so a type that meets them states one",
          "ADR 0062",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
