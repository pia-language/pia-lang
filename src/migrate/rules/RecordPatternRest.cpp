// ADR 0112 (core tuples and destructuring): a record pattern names every
// field of its record, or ends with `; _` to leave the rest, so that a
// field added later finds every pattern that meant to see them all.
// Before, `| { i } -> ...` silently ignored the fields it did not name.
// Adding `; _` keeps that meaning, so `piac migrate` applies it. The rule
// runs before types are known, so it leaves alone a pattern that names
// every field of a record type declared in the same file, and adds `; _`
// to every other one, which is harmless where the pattern did name every
// field. Spec fields are not read by code, so piac lets a pattern name
// them or leave them out; the rule does the same.

#include <set>
#include <string>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

// The fields of a record type: those a pattern must name, and the spec
// fields it may name as well.
struct Fields {
  std::set<std::string> runtime;
  std::set<std::string> spec;

  // Whether a pattern naming exactly `named` names every field.
  bool namedBy(const std::set<std::string> &named) const {
    for (const std::string &f : runtime)
      if (!named.count(f))
        return false;
    for (const std::string &f : named)
      if (!runtime.count(f) && !spec.count(f))
        return false;
    return true;
  }
};

// The fields of each record type in `n`.
void recordTypes(const Node &n, std::vector<Fields> &out) {
  if (n.kind == NodeKind::RecordType) {
    Fields fields;
    for (const NodePtr &f : n.kids)
      if (f->kind == NodeKind::FieldDecl)
        (f->flags == "spec" ? fields.spec : fields.runtime).insert(f->text);
    out.push_back(std::move(fields));
  }
  for (const NodePtr &k : n.kids)
    recordTypes(*k, out);
}

// The offset of the `}` that closes the `{` at `open`, or npos.
size_t closing(std::string_view source, size_t open) {
  int depth = 0;
  for (size_t i = open; i < source.size(); ++i) {
    char c = source[i];
    if (c == '"') {
      for (++i; i < source.size() && source[i] != '"'; ++i)
        if (source[i] == '\\')
          ++i;
      continue;
    }
    if (c == '{' || c == '(' || c == '[') {
      ++depth;
    } else if (c == '}' || c == ')' || c == ']') {
      if (--depth == 0)
        return c == '}' ? i : std::string_view::npos;
    }
  }
  return std::string_view::npos;
}

void patterns(const Rule &rule, const Node &n, std::string_view source,
              const std::vector<Fields> &types,
              std::vector<syntax::Lint> &out) {
  for (const NodePtr &k : n.kids)
    patterns(rule, *k, source, types, out);
  if (n.kind != NodeKind::PRecord || !n.flags.empty() ||
      n.loc.offset >= source.size() || source[n.loc.offset] != '{')
    return;
  std::set<std::string> named;
  for (const NodePtr &f : n.kids)
    named.insert(f->text);
  for (const Fields &t : types)
    if (t.namedBy(named))
      return;
  size_t close = closing(source, n.loc.offset);
  if (close == std::string_view::npos)
    return;
  size_t at = close;
  while (at > n.loc.offset &&
         (source[at - 1] == ' ' || source[at - 1] == '\n' ||
          source[at - 1] == '\t'))
    --at;
  syntax::Lint l;
  l.name = rule.id;
  l.loc = n.loc;
  l.end = static_cast<uint32_t>(close + 1);
  l.message = cat("a record pattern names every field, or ends with '; _' to "
                  "leave the rest, since ",
                  rule.adr, "; this one may leave some");
  l.fixTitle = "Keep leaving the other fields: add '; _'";
  auto offset = static_cast<uint32_t>(at);
  l.edits.push_back({offset, offset, source[at - 1] == ';' ? " _" : "; _"});
  l.preferred = true;
  out.push_back(std::move(l));
}

void find(const Rule &rule, const Node &program, std::string_view source,
          std::vector<syntax::Lint> &out) {
  std::vector<Fields> types;
  recordTypes(program, types);
  patterns(rule, program, source, types, out);
}

} // namespace

Rule recordPatternRest() {
  return {"record-pattern-rest",
          "0.0.0+946",
          "a record pattern names every field, or ends with `; _`",
          "ADR 0112",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
