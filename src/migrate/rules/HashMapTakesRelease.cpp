// ADR 0114, amended 2026-12-06 (Dean, 2026-12-04: maps give back what
// their keys and values hold): Pia.Mem.HashMap's maps and sets give back,
// through `Pia.Mem.Release.Release`, the blocks their keys and values
// hold, so the module imports Pia.Mem.Release and every key and value type
// must meet `Release`. A file that imports `Pia.Mem.HashMap.HashMaps`
// needs `import Pia.Mem.Release.Releases` before it, and a generic
// function over a map or set needs `Pia.Mem.Release.Release k r` beside
// `Pia.Core.Hash.Hash k` on its key and value types.
//
// The rule reads the syntax alone. It adds the missing import, which is
// safe: the release interface needs only Pia.Core.Order and
// Pia.Core.Option, which every importer of the hash map already imports.
// A generic signature over the map is reported with no rewrite, since the
// rule cannot tell which type parameter is a key or a value, nor the name
// of the map's region.

#include <string>
#include <string_view>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;

constexpr std::string_view kHashMaps = "Pia.Mem.HashMap.HashMaps";
constexpr std::string_view kReleases = "Pia.Mem.Release.Releases";

void find(const Rule &rule, const Node &program, std::string_view source,
          std::vector<syntax::Lint> &out) {
  const Node *hashMaps = nullptr;
  bool releases = false;
  for (const syntax::NodePtr &k : program.kids) {
    if (k->kind != NodeKind::Import)
      continue;
    if (k->text == kHashMaps && !hashMaps)
      hashMaps = k.get();
    if (k->text == kReleases)
      releases = true;
  }
  if (hashMaps && !releases) {
    syntax::Lint l;
    l.name = rule.id;
    l.loc = hashMaps->loc;
    l.end = hashMaps->loc.offset;
    l.message =
        cat("Pia.Mem.HashMap's keys and values meet "
            "'Pia.Mem.Release.Release' since ",
            rule.adr, ", so import 'Pia.Mem.Release.Releases' before it");
    l.preferred = true;
    l.fixTitle = "Import Pia.Mem.Release.Releases";
    l.edits.push_back({hashMaps->loc.offset, hashMaps->loc.offset,
                       "import Pia.Mem.Release.Releases\n"});
    out.push_back(std::move(l));
  }
  if (!hashMaps)
    return;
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
    // Only the signature: up to the first `=` that starts a line, or the
    // whole item.
    size_t body = text.find("\n=");
    std::string_view sig = text.substr(0, body);
    bool overMap =
        sig.find("Pia.Mem.HashMap.flat_hash_") != std::string_view::npos;
    bool hashed = sig.find("Pia.Core.Hash.Hash ") != std::string_view::npos;
    bool released =
        sig.find("Pia.Mem.Release.Release ") != std::string_view::npos;
    if (!overMap || !hashed || released)
      continue;
    syntax::Lint l;
    l.name = rule.id;
    l.loc = item.loc;
    l.end = item.loc.offset;
    l.message = cat("'", item.text,
                    "' is generic over a Pia.Mem.HashMap map or set, whose key "
                    "and value types meet 'Pia.Mem.Release.Release' since ",
                    rule.adr,
                    ": add '&& Pia.Mem.Release.Release k r' to the key type's "
                    "'where', and 'where Pia.Mem.Release.Release v r' to the "
                    "value type's, with the map's region r");
    l.preferred = false;
    out.push_back(std::move(l));
  }
}

} // namespace

Rule hashMapTakesRelease() {
  return {"hash-map-takes-release",
          "0.1.0+1012",
          "Pia.Mem.HashMap's keys and values meet Pia.Mem.Release.Release, "
          "so its importers import Pia.Mem.Release.Releases",
          "ADR 0114",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
