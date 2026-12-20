// ADR 0128, rung A (#1251): Eq, Ord, Hash and Pia.Mem.Release.Release no
// longer require `weight`. A container's bound names what a compare, hash
// or release costs by `cost of same e x`, `cost of hash x` or `cost of
// release x`, which every instance proves against its own body, so a
// number that stood in for those costs is gone. Rules eq-weight and
// ord-less-cost, which added weights and bounds over them, are retired
// with it.
//
// The rule reads the text alone. It deletes:
//
// - a top-level `let weight ... : usize` at a type the file gives a
//   `same`, `hash`, `less` or `release`, with its body;
// - an interface line `let weight : (a : T) -> usize` at such a type, with
//   its contract lines;
// - every contract line that is exactly a concept's old bound, `costs
//   calls <= weight b` or `costs iterations <= weight b`.
//
// Any other read of `weight` in a `costs` line is reported with no
// rewrite: the bound it stood for is now `cost of same`, `cost of less`,
// `cost of hash` or `cost of release` on the values compared, hashed or
// released.

#include <regex>
#include <set>
#include <string>
#include <string_view>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

// The line of an offset, counted from 1.
uint32_t lineAt(std::string_view source, size_t at) {
  uint32_t line = 1;
  for (size_t i = 0; i < at && i < source.size(); ++i)
    line += source[i] == '\n';
  return line;
}

// The types the file gives an instance of same, less, hash or release at:
// the type of their first value parameter, as a definition `let same (a :
// T) ...` or an interface line `let same : (a : T) -> ...` writes it.
std::set<std::string> instanceTypes(std::string_view source) {
  static const std::regex def(
      R"(^[ \t]*let\s+(?:same|less|hash|release)\s*(?::\s*)?((?:\(\s*\w+\s*:\s*(?:type|region)[^()]*\)\s*(?:->\s*)?)*)\(\s*\w+\s*:\s*(?:moved\s+)?([^()]+?)\s*\))",
      std::regex::ECMAScript | std::regex::multiline);
  std::set<std::string> out;
  std::string text(source);
  for (auto it = std::sregex_iterator(text.begin(), text.end(), def,
                                      std::regex_constants::match_not_null);
       it != std::sregex_iterator(); ++it) {
    std::string t = (*it)[2].str();
    // release's first value parameter is the region it gives back to.
    if (t == "region")
      continue;
    out.insert(t);
  }
  // release's value comes after its region: `(g : region) (x : moved T)`.
  static const std::regex rel(
      R"(let\s+release\b[^\n]*?\(\s*\w+\s*:\s*moved\s+([^()]+?)\s*\))");
  for (auto it = std::sregex_iterator(text.begin(), text.end(), rel);
       it != std::sregex_iterator(); ++it)
    out.insert((*it)[1].str());
  return out;
}

void find(const Rule &rule, const syntax::Node &, std::string_view source,
          std::vector<syntax::Lint> &out) {
  std::set<std::string> types = instanceTypes(source);
  // `let weight (r : region) (a : T) : usize`, or as an interface line,
  // `let weight : (a : T) -> usize`.
  static const std::regex weightDef(
      R"(^([ \t]*)let\s+(?:spec\s+)?weight\s*(:\s*)?(?:\(\s*\w+\s*:\s*(?:type|region)[^()]*\)\s*(?:->\s*)?)*\(\s*\w+\s*:\s*([^()]+?)\s*\)\s*(?:->|:)\s*usize\b)");
  static const std::regex oldBound(
      R"(^[ \t]*costs\s+(?:calls|iterations)\s*<=\s*weight\s+\w+\s*$)");
  static const std::regex readsWeight(R"(^[ \t]*costs\b.*\bweight\b)");
  auto lint = [&](size_t from, size_t to, size_t column) {
    syntax::Lint l;
    l.name = rule.id;
    l.loc.offset = uint32_t(from);
    l.loc.line = lineAt(source, from);
    l.loc.column = uint32_t(column + 1);
    l.end = uint32_t(to);
    return l;
  };
  size_t at = 0;
  while (at < source.size()) {
    size_t eol = source.find('\n', at);
    if (eol == std::string_view::npos)
      eol = source.size();
    std::string line(source.substr(at, eol - at));
    size_t next = eol < source.size() ? eol + 1 : eol;
    std::smatch m;
    if (std::regex_search(line, m, weightDef) && types.count(m[3].str())) {
      size_t indent = m[1].length();
      // The item runs on while lines are indented past it, or, for a
      // top-level definition, until the next line that starts at column
      // 0 with something other than `=` or a contract.
      size_t end = next;
      while (end < source.size()) {
        size_t e = source.find('\n', end);
        if (e == std::string_view::npos)
          e = source.size();
        std::string_view l = source.substr(end, e - end);
        size_t lead = l.find_first_not_of(" \t");
        bool blank = lead == std::string_view::npos;
        bool inside = !blank && (lead > indent ||
                                 (indent == 0 && l.substr(lead, 1) == "="));
        if (!inside)
          break;
        end = e < source.size() ? e + 1 : e;
      }
      // A top-level item takes the blank lines after it, so none pile up.
      if (indent == 0)
        while (end < source.size() && source[end] == '\n')
          ++end;
      syntax::Lint l = lint(at, end, indent);
      l.message = cat("'weight' at '", m[3].str(),
                      "' is no longer part of Eq, Ord, Hash or Release since ",
                      rule.adr,
                      ": a container's bound names 'cost of same', 'cost of "
                      "hash' or 'cost of release' instead");
      l.preferred = true;
      l.fixTitle = cat("Delete 'weight' at ", m[3].str());
      l.edits.push_back({uint32_t(at), uint32_t(end), ""});
      out.push_back(std::move(l));
      at = end;
      continue;
    }
    if (std::regex_search(line, oldBound)) {
      syntax::Lint l = lint(at, next, line.find_first_not_of(" \t"));
      l.message = cat("a concept's bound over 'weight' is gone since ",
                      rule.adr, ": an instance's cost is named 'cost of f'");
      l.preferred = true;
      l.fixTitle = "Delete the bound over 'weight'";
      l.edits.push_back({uint32_t(at), uint32_t(next), ""});
      out.push_back(std::move(l));
    } else if (std::regex_search(line, readsWeight)) {
      syntax::Lint l = lint(at, at, line.find_first_not_of(" \t"));
      l.message =
          cat("this bound reads 'weight', which Eq, Ord, Hash and Release no "
              "longer require since ",
              rule.adr,
              ": name the cost of the compare, hash or release instead, as "
              "'cost of same e x', 'cost of less x e', 'cost of hash x' or "
              "'cost of release x'");
      l.preferred = false;
      out.push_back(std::move(l));
    }
    at = next;
  }
}

} // namespace

Rule dropWeight() {
  return {"drop-weight",
          "0.1.0+1640",
          "Eq, Ord, Hash and Release no longer require 'weight': bounds name "
          "'cost of same', 'cost of hash' or 'cost of release' instead",
          "ADR 0128",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
