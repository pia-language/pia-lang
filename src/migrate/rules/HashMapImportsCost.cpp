// ADR 0062, key weights (#711): Pia.Mem.HashMap's searches state cost
// bounds written with Pia.Math.Cost's `scan` and `sadd`, and an importer
// must import an interface to read the names in it, as an importer of
// Pia.Core.Algo.BinarySearch imports Pia.Math.Log. A file that imports
// Pia.Mem.HashMap.HashMaps without Pia.Math.Cost.Scan no longer resolves
// those names; the rule imports Pia.Math.Cost.Scan on the line after it,
// which keeps it apart from hash-map-takes-release's import, made before.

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
  const Node *hashMaps = nullptr;
  for (const auto &kid : program.kids) {
    if (kid->kind != NodeKind::Import)
      continue;
    if (kid->text == "Pia.Math.Cost.Scan")
      return;
    if (kid->text == "Pia.Mem.HashMap.HashMaps" && !hashMaps)
      hashMaps = kid.get();
  }
  if (!hashMaps)
    return;
  syntax::Lint l;
  l.name = rule.id;
  l.loc = hashMaps->loc;
  l.end = hashMaps->loc.offset;
  l.message = cat("Pia.Mem.HashMap's searches state their costs with "
                  "Pia.Math.Cost's 'scan' since ",
                  rule.adr, ", so its importer imports Pia.Math.Cost.Scan too");
  l.preferred = true;
  l.fixTitle = "Import Pia.Math.Cost.Scan";
  size_t eol = source.find('\n', hashMaps->loc.offset);
  if (eol == std::string_view::npos)
    return;
  l.edits.push_back(
      {uint32_t(eol + 1), uint32_t(eol + 1), "import Pia.Math.Cost.Scan\n"});
  out.push_back(std::move(l));
}

} // namespace

Rule hashMapImportsCost() {
  return {"hash-map-imports-cost",
          "0.1.0+1136",
          "An importer of Pia.Mem.HashMap imports Pia.Math.Cost.Scan, whose "
          "names its cost bounds use",
          "ADR 0062",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
