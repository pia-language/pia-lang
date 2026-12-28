// #2238: string literals work in ordinary code, and each has the escapes
// \n, \t, \r, \0, \", \\ and \x with two hex digits. Before, a backslash
// before any other character was dropped, and `\0` was the digit 0.
//
// The rule drops the backslash of an escape that Pia does not have, which
// keeps the string's old value. `\0` and `\x41` are escapes now, so new code
// may mean either; the rule reports those inside a metaprogram, where old
// code could hold one, and leaves them to a person.

#include <string>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

void inString(const Rule &rule, const Node &n, bool meta,
              std::vector<syntax::Lint> &out) {
  for (size_t i = 1; i + 2 < n.text.size(); ++i) {
    if (n.text[i] != '\\')
      continue;
    // The escape alone, as a literal of its own.
    std::string one = cat("\"", n.text.substr(i, n.text[i + 1] == 'x' ? 4 : 2));
    if (one.back() != '"' || one.size() == 3)
      one += '"';
    const bool bad = syntax::badEscape(one) != std::string::npos;
    const char c = n.text[i + 1];
    if (bad || (meta && (c == '0' || c == 'x'))) {
      const auto at = static_cast<uint32_t>(n.loc.offset + i);
      syntax::Lint l;
      l.name = rule.id;
      l.loc = n.loc;
      l.loc.offset = at;
      l.loc.column += i;
      l.end = at + 2;
      const std::string was = cat("'\\", std::string(1, c), "'");
      l.message =
          bad ? cat("there is no escape ", was, " since ", rule.adr,
                    "; it stood for '", std::string(1, c), "'")
              : cat(was, " is an escape since ", rule.adr, "; it stood for '",
                    std::string(1, c), "' before, so check which is meant");
      l.fixTitle = "Drop the backslash";
      l.edits.push_back({at, at + 1, ""});
      l.preferred = bad;
      out.push_back(std::move(l));
    }
    ++i;
  }
}

void walk(const Rule &rule, const Node &n, bool meta,
          std::vector<syntax::Lint> &out) {
  if (n.kind == NodeKind::StringLit)
    inString(rule, n, meta, out);
  const bool within = meta || (n.kind == NodeKind::LetItem &&
                               n.flags.find("meta") != std::string::npos);
  for (const NodePtr &k : n.kids)
    walk(rule, *k, within, out);
}

void find(const Rule &rule, const Node &program, std::string_view,
          std::vector<syntax::Lint> &out) {
  walk(rule, program, false, out);
}

} // namespace

Rule stringEscapes() {
  return {"string-escapes",
          "0.2.0+1623",
          "a string literal's unknown escapes are errors, and \\0 is a zero "
          "byte",
          "#2238",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
