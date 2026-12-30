// #2205: an `ensures` on a theory's abstract spec function was accepted and
// never checked, neither where the function was used nor of the theory's
// model; now it is an error. A `requires` there is the step's guard, checked
// wherever the step is taken (ADR 0144), so it stays.
//
// Deleting the clause would keep the old meaning and lose what its author
// meant, and only a person can say which axiom it belongs in, so the rule has
// no rewrite.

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
      if (c->kind != NodeKind::Ensures)
        continue;
      syntax::Lint l;
      l.name = rule.id;
      l.loc = c->loc;
      l.end = c->loc.offset;
      l.message = cat("the 'ensures' of the abstract spec function '", n.text,
                      "' was never checked, and is an error since ", rule.adr,
                      ": state it as an axiom, which the model proves");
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
          "an `ensures` on a theory's abstract spec function is an error",
          "#2205",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
