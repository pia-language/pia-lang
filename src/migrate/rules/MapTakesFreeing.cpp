// ADR 0100, step 7 (#1076): Pia.Mem.Map's `flat_map k v ka va r` and
// `flat_set k ka r` held `Allocator`s, such as bumps, that never give
// memory back, so a growth abandoned the old buffers. They now hold
// `Pia.Mem.Pool.Freeing` allocators, taken by move at construction, keep
// their buffers as leases (`m.keys.slot` where it was `m.keys`), give the
// old buffers back on growth, and are ended by `free` or `reclaim`. Their
// keys and values meet `Pia.Mem.Release.Release`.
//
// The rule reads the syntax alone. It adds the imports the new interface
// needs before `import Pia.Mem.Map.Maps`, which is safe: they only add
// names. A top-level item that makes a flat map or set over a bump is
// reported with no rewrite, since making a heap and freeing the container
// are new code that a person or an agent writes.

#include <algorithm>
#include <array>
#include <string>
#include <string_view>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;

constexpr std::string_view kMaps = "Pia.Mem.Map.Maps";

// What Pia.Mem.Map's interface newly names, in the order an importer lists
// them.
constexpr std::array<std::string_view, 3> kNeeded = {
    "Pia.Mem.Blocks.Protocol", "Pia.Mem.Pool.Pools",
    "Pia.Mem.Release.Releases"};

void find(const Rule &rule, const Node &program, std::string_view source,
          std::vector<syntax::Lint> &out) {
  const Node *maps = nullptr;
  std::vector<std::string_view> imported;
  for (const syntax::NodePtr &k : program.kids) {
    if (k->kind != NodeKind::Import)
      continue;
    if (k->text == kMaps && !maps)
      maps = k.get();
    imported.push_back(k->text);
  }
  if (!maps)
    return;
  std::string missing;
  for (std::string_view m : kNeeded)
    if (std::find(imported.begin(), imported.end(), m) == imported.end())
      missing += cat("import ", std::string(m), "\n");
  if (!missing.empty()) {
    syntax::Lint l;
    l.name = rule.id;
    l.loc = maps->loc;
    l.end = maps->loc.offset;
    l.message =
        cat("Pia.Mem.Map's flat maps and sets hold "
            "'Pia.Mem.Pool.Freeing' allocators and their keys and values "
            "meet 'Pia.Mem.Release.Release' since ",
            rule.adr, ", so import what its interface names before it");
    l.preferred = true;
    l.fixTitle = "Import what Pia.Mem.Map's interface names";
    l.edits.push_back({maps->loc.offset, maps->loc.offset, missing});
    out.push_back(std::move(l));
  }
  // A top-level item's text runs to the next item's start.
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
    if ((text.find("Pia.Mem.Map.flat_map") == std::string_view::npos &&
         text.find("Pia.Mem.Map.flat_set") == std::string_view::npos) ||
        text.find("Pia.Mem.Alloc.bump") == std::string_view::npos)
      continue;
    syntax::Lint l;
    l.name = rule.id;
    l.loc = item.loc;
    l.end = item.loc.offset;
    l.message =
        cat("'", item.text,
            "' makes a Pia.Mem.Map flat map or set over a bump, which "
            "never gives memory back; since ",
            rule.adr,
            " it takes 'Pia.Mem.Pool.Freeing' allocators by move, such "
            "as 'Pia.Mem.Heap.of_heap<k> h', gives its old buffers back "
            "when it grows, reads its buffers as 'm.keys.slot' and "
            "'m.vals.slot', and is ended by 'Pia.Mem.Map.free m' or "
            "'Pia.Mem.Map.reclaim m'");
    l.preferred = false;
    out.push_back(std::move(l));
  }
}

} // namespace

Rule mapTakesFreeing() {
  return {"map-takes-freeing",
          "0.1.0+1040",
          "Pia.Mem.Map's flat maps and sets hold Pia.Mem.Pool.Freeing "
          "allocators, give their old buffers back when they grow, and are "
          "ended by free or reclaim",
          "ADR 0100",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
