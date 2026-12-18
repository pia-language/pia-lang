// ADR 0100, steps 3 and 7 (Dean, 2026-12-03: vec, box and the maps move
// onto the freeing default heap): Pia.Mem.Vec's `vec t a r` held an
// `Allocator`, such as a bump, that never gives memory back, so a growth
// abandoned the old buffer. It now holds a `Pia.Mem.Pool.Freeing`
// allocator, taken by move at `with_capacity`, keeps its buffer as a
// lease (`v.buf.slot` where it was `v.buf`), gives the old buffer back on
// growth, and is ended by `free` or `reclaim`. Its elements meet
// `Pia.Mem.Release.Release`.
//
// The rule reads the syntax alone. It adds the imports the new interface
// needs before `import Pia.Mem.Vec.Vectors`, which is safe: they only add
// names. A top-level item that uses the vector with a bump is reported
// with no rewrite, since making a heap and freeing the vector are new
// code that a person or an agent writes.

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

constexpr std::string_view kVectors = "Pia.Mem.Vec.Vectors";

// What Pia.Mem.Vec's interface names, in the order an importer lists them.
constexpr std::array<std::string_view, 5> kNeeded = {
    "Pia.Core.Order.Ops", "Pia.Core.Option.Optional", "Pia.Mem.Blocks.Protocol",
    "Pia.Mem.Pool.Pools", "Pia.Mem.Release.Releases"};

void find(const Rule &rule, const Node &program, std::string_view source,
          std::vector<syntax::Lint> &out) {
  const Node *vectors = nullptr;
  std::vector<std::string_view> imported;
  for (const syntax::NodePtr &k : program.kids) {
    if (k->kind != NodeKind::Import)
      continue;
    if (k->text == kVectors && !vectors)
      vectors = k.get();
    imported.push_back(k->text);
  }
  if (!vectors)
    return;
  std::string missing;
  for (std::string_view m : kNeeded)
    if (std::find(imported.begin(), imported.end(), m) == imported.end())
      missing += cat("import ", std::string(m), "\n");
  if (!missing.empty()) {
    syntax::Lint l;
    l.name = rule.id;
    l.loc = vectors->loc;
    l.end = vectors->loc.offset;
    l.message = cat("Pia.Mem.Vec's vector holds a 'Pia.Mem.Pool.Freeing' "
                    "allocator and its elements meet 'Pia.Mem.Release.Release' "
                    "since ",
                    rule.adr, ", so import what its interface names before it");
    l.preferred = true;
    l.fixTitle = "Import what Pia.Mem.Vec's interface names";
    l.edits.push_back({vectors->loc.offset, vectors->loc.offset, missing});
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
    if (text.find("Pia.Mem.Vec.") == std::string_view::npos ||
        text.find("Pia.Mem.Alloc.bump") == std::string_view::npos)
      continue;
    syntax::Lint l;
    l.name = rule.id;
    l.loc = item.loc;
    l.end = item.loc.offset;
    l.message = cat("'", item.text,
                    "' makes a Pia.Mem.Vec vector over a bump, which never "
                    "gives memory back; since ",
                    rule.adr,
                    " a vector takes a 'Pia.Mem.Pool.Freeing' allocator by "
                    "move, such as 'Pia.Mem.Heap.of_heap<t> h', gives its old "
                    "buffer back when it grows, reads its buffer as "
                    "'v.buf.slot', and is ended by 'Pia.Mem.Vec.free v' or "
                    "'Pia.Mem.Vec.reclaim v'");
    l.preferred = false;
    out.push_back(std::move(l));
  }
}

} // namespace

Rule vecTakesFreeing() {
  return {"vec-takes-freeing",
          "0.1.0+1035",
          "Pia.Mem.Vec's vector holds a Pia.Mem.Pool.Freeing allocator, "
          "gives its old buffer back when it grows, and is ended by free or "
          "reclaim",
          "ADR 0100",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
