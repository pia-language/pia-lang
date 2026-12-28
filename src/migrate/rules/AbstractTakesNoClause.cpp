// #2205: a contract clause on a theory's abstract spec function was accepted
// and never checked, neither where the function was used nor of the theory's
// model; now it is an error.
//
// Deleting the clause would keep the old meaning and lose what its author
// meant, and only a person can say which axioms and functions it belongs to,
// so the rule has no rewrite.

#include <string>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

void walk(const Rule &rule, const Node &n, std::vector<syntax::Lint> &out) {
  for (const NodePtr &k : n.kids)
    walk(rule, *k, out);
  // The parser marks a bodyless `let spec` in a theory `spec abstract`.
  if (n.kind != NodeKind::LetItem ||
      n.flags.find("abstract") == std::string::npos)
    return;
  for (const NodePtr &k : n.kids) {
    if (k->kind != NodeKind::Contracts)
      continue;
    for (const NodePtr &c : k->kids) {
      bool ensures = c->kind == NodeKind::Ensures;
      if (!ensures && c->kind != NodeKind::Requires)
        continue;
      syntax::Lint l;
      l.name = rule.id;
      l.loc = c->loc;
      l.end = c->loc.offset;
      l.message =
          cat("the '", ensures ? "ensures" : "requires",
              "' of the abstract spec function '", n.text,
              "' was never checked, and is an error since ", rule.adr, ": ",
              ensures ? "state it as an axiom, which the model proves"
                      : cat("put it on the axioms it is for, and on the "
                            "functions whose contracts use '",
                            n.text, "'"));
      l.preferred = false;
      out.push_back(std::move(l));
    }
  }
}

void find(const Rule &rule, const Node &program, std::string_view,
          std::vector<syntax::Lint> &out) {
  walk(rule, program, out);
}

} // namespace

Rule abstractTakesNoClause() {
  return {"abstract-takes-no-clause",
          "0.2.0+1610",
          "a contract clause on a theory's abstract spec function is an error",
          "#2205",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
