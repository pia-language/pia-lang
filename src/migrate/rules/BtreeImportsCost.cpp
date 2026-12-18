// ADR 0062, key weights (#711): the B+ tree's row searches, descent and
// node pools state cost bounds written with Pia.Math.Cost's `scan`,
// `sadd`, `runs` and `steps`, as the hash maps' do (hash-map-imports-cost),
// and an importer must import an interface to read the names in it. A file
// that imports Pia.Mem.Rows, Pia.Mem.BtreePools, Pia.Mem.BtreeNodes,
// Pia.Mem.BtreeNodeInsert, Pia.Mem.BtreeNodeWalk or Pia.Mem.BtreeMap
// without Pia.Math.Cost.Scan no longer resolves those names; the rule
// imports Pia.Math.Cost.Scan on the line after the first of them.

#include <array>
#include <string>
#include <string_view>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;

constexpr std::array<std::string_view, 6> kBounded = {
    "Pia.Mem.Rows.RowStore",
    "Pia.Mem.BtreePools.BtreePoolStore",
    "Pia.Mem.BtreeNodes.BtreeNodeKernels",
    "Pia.Mem.BtreeNodeInsert.BtreeNodeInserts",
    "Pia.Mem.BtreeNodeWalk.BtreeNodeWalks",
    "Pia.Mem.BtreeMap.BtreeMaps"};

bool bounded(std::string_view name) {
  for (std::string_view b : kBounded)
    if (name == b)
      return true;
  return false;
}

void find(const Rule &rule, const Node &program, std::string_view source,
          std::vector<syntax::Lint> &out) {
  const Node *first = nullptr;
  for (const auto &kid : program.kids) {
    if (kid->kind != NodeKind::Import)
      continue;
    if (kid->text == "Pia.Math.Cost.Scan")
      return;
    if (!first && bounded(kid->text))
      first = kid.get();
  }
  if (!first)
    return;
  syntax::Lint l;
  l.name = rule.id;
  l.loc = first->loc;
  l.end = first->loc.offset;
  l.message = cat("the B+ tree's operations state their costs with "
                  "Pia.Math.Cost's 'scan' and 'runs' since ",
                  rule.adr, ", so their importer imports Pia.Math.Cost.Scan too");
  l.preferred = true;
  l.fixTitle = "Import Pia.Math.Cost.Scan";
  size_t eol = source.find('\n', first->loc.offset);
  if (eol == std::string_view::npos)
    return;
  l.edits.push_back(
      {uint32_t(eol + 1), uint32_t(eol + 1), "import Pia.Math.Cost.Scan\n"});
  out.push_back(std::move(l));
}

} // namespace

Rule btreeImportsCost() {
  return {"btree-imports-cost",
          "0.1.0+PRNUM",
          "An importer of the B+ tree's modules imports Pia.Math.Cost.Scan, "
          "whose names their cost bounds use",
          "ADR 0062",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
