// ADR 0062, key weights (#711): Pia.Mem.Nodes's slot searches state cost
// bounds written with Pia.Math.Cost's `scan` and `sadd`, as the hash maps'
// do (hash-map-imports-cost, sparse-map-imports-cost), and an importer
// must import an interface to read the names in it. A file that imports
// Pia.Mem.Nodes.NodeStore without Pia.Math.Cost.Scan no longer resolves
// those names; the rule imports Pia.Math.Cost.Scan on the line after it.

#include <string>
#include <string_view>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;

void find(const Rule &rule, const Node &program, std::string_view source,
          std::vector<syntax::Lint> &out) {
  const Node *nodes = nullptr;
  for (const auto &kid : program.kids) {
    if (kid->kind != NodeKind::Import)
      continue;
    if (kid->text == "Pia.Math.Cost.Scan")
      return;
    if (kid->text == "Pia.Mem.Nodes.NodeStore" && !nodes)
      nodes = kid.get();
  }
  if (!nodes)
    return;
  syntax::Lint l;
  l.name = rule.id;
  l.loc = nodes->loc;
  l.end = nodes->loc.offset;
  l.message = cat("Pia.Mem.Nodes's operations state their costs with "
                  "Pia.Math.Cost's 'scan' since ",
                  rule.adr, ", so its importer imports Pia.Math.Cost.Scan too");
  l.preferred = true;
  l.fixTitle = "Import Pia.Math.Cost.Scan";
  size_t eol = source.find('\n', nodes->loc.offset);
  if (eol == std::string_view::npos)
    return;
  l.edits.push_back(
      {uint32_t(eol + 1), uint32_t(eol + 1), "import Pia.Math.Cost.Scan\n"});
  out.push_back(std::move(l));
}

} // namespace

Rule nodesImportsCost() {
  return {"nodes-imports-cost",
          "0.1.0+1417",
          "An importer of Pia.Mem.Nodes imports Pia.Math.Cost.Scan, "
          "whose names its cost bounds use",
          "ADR 0062",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
