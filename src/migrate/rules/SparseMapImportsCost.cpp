// ADR 0062, key weights (#711): Pia.Mem.SparseHash's searches, inserts
// and erases state cost bounds written with Pia.Math.Cost's `scan` and
// `sadd`, as Pia.Mem.HashMap's do (hash-map-imports-cost), and an
// importer must import an interface to read the names in it. A file that
// imports Pia.Mem.SparseHash.SparseHashes without Pia.Math.Cost.Scan no
// longer resolves those names; the rule imports Pia.Math.Cost.Scan on the
// line after it.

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
  const Node *sparse = nullptr;
  for (const auto &kid : program.kids) {
    if (kid->kind != NodeKind::Import)
      continue;
    if (kid->text == "Pia.Math.Cost.Scan")
      return;
    if (kid->text == "Pia.Mem.SparseHash.SparseHashes" && !sparse)
      sparse = kid.get();
  }
  if (!sparse)
    return;
  syntax::Lint l;
  l.name = rule.id;
  l.loc = sparse->loc;
  l.end = sparse->loc.offset;
  l.message = cat("Pia.Mem.SparseHash's operations state their costs with "
                  "Pia.Math.Cost's 'scan' since ",
                  rule.adr, ", so its importer imports Pia.Math.Cost.Scan too");
  l.preferred = true;
  l.fixTitle = "Import Pia.Math.Cost.Scan";
  size_t eol = source.find('\n', sparse->loc.offset);
  if (eol == std::string_view::npos)
    return;
  l.edits.push_back(
      {uint32_t(eol + 1), uint32_t(eol + 1), "import Pia.Math.Cost.Scan\n"});
  out.push_back(std::move(l));
}

} // namespace

Rule sparseMapImportsCost() {
  return {"sparse-map-imports-cost",
          "0.1.0+1205",
          "An importer of Pia.Mem.SparseHash imports Pia.Math.Cost.Scan, "
          "whose names its cost bounds use",
          "ADR 0062",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
