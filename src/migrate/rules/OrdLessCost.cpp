// ADR 0062, key weights (#711): Ord's `less` states a cost bound, as Eq's
// `same` does, `costs calls <= weight b` and the same on iterations, so a
// container over Ord (the B+ tree map) bounds its own costs. A generic
// over Ord reads an instance's `less` through that bound, so a module whose
// interface lists a `less` with no cost bound no longer gives its
// importers an Ord instance they can use.
//
// The rule reads the text alone. For each interface line
// `let less : (a : T) -> (b : T) -> bool` at a concrete type T whose
// contract lines state no `costs`, it adds the concept's two bounds after
// them. They are right for a compare whose cost is within the type's
// weight; where it is not, the proof of the instance says that the cost
// is not within its bound, so a wrong bound never proves.

#include <regex>
#include <string>
#include <string_view>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

void find(const Rule &rule, const syntax::Node &, std::string_view source,
          std::vector<syntax::Lint> &out) {
  static const std::regex less(
      R"(^([ \t]+)let\s+less\s*:\s*\(\s*\w+\s*:\s*([^()]+?)\s*\)\s*->\s*\(\s*(\w+)\s*:\s*\2\s*\)\s*->\s*bool\s*$)");
  size_t at = 0;
  while (at < source.size()) {
    size_t eol = source.find('\n', at);
    if (eol == std::string_view::npos)
      return;
    std::string line(source.substr(at, eol - at));
    std::smatch m;
    if (!std::regex_match(line, m, less) ||
        m[2].str().find("type") != std::string::npos) {
      at = eol + 1;
      continue;
    }
    size_t indent = m[1].length();
    // The item's contract lines: those indented past it.
    size_t end = eol + 1;
    bool costed = false;
    while (end < source.size()) {
      size_t next = source.find('\n', end);
      if (next == std::string_view::npos)
        break;
      std::string_view l = source.substr(end, next - end);
      size_t lead = l.find_first_not_of(" \t");
      if (lead == std::string_view::npos || lead <= indent)
        break;
      if (l.substr(lead).rfind("costs", 0) == 0)
        costed = true;
      end = next + 1;
    }
    if (!costed) {
      syntax::Lint lint;
      lint.name = rule.id;
      lint.loc.offset = uint32_t(at);
      // Line and column: count the newlines before it.
      uint32_t lineNo = 1;
      for (size_t i = 0; i < at; ++i)
        lineNo += source[i] == '\n';
      lint.loc.line = lineNo;
      lint.loc.column = uint32_t(indent + 1);
      lint.end = uint32_t(at);
      lint.message =
          cat("Ord's 'less' states 'costs calls <= weight b' since ", rule.adr,
              ", so an interface's 'less' states its bound too");
      lint.preferred = true;
      lint.fixTitle = "Add the concept's cost bounds";
      std::string pad = cat(m[1].str(), "  ");
      std::string b = m[3].str();
      std::string text = pad;
      text += "costs calls <= weight ";
      text += b;
      text += "\n";
      text += pad;
      text += "costs iterations <= weight ";
      text += b;
      text += "\n";
      lint.edits.push_back({uint32_t(end), uint32_t(end), std::move(text)});
      out.push_back(std::move(lint));
    }
    at = end;
  }
}

} // namespace

Rule ordLessCost() {
  return {"ord-less-cost",
          "0.1.0+1443",
          "An interface's Ord 'less' states the concept's cost bounds, "
          "'costs calls <= weight b'",
          "ADR 0062",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
