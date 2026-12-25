// #1741: a type's attributes come after it, `let file = type ... @linear`.
// Before, one written before the '=', `let file @linear = type ...`, parsed
// and did nothing, so the type was not linear; since, it is an error.
//
// The rule moves the attributes after the type, where they do what they
// say. The program may then be rejected, where a value of a type that is
// now linear is forgotten: that is the mistake the attribute was written
// to find.

#include <string>
#include <vector>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

bool space(char c) { return c == ' ' || c == '\t' || c == '\n' || c == '\r'; }

// The offset one past the last token before `at`: back over the spaces and
// the comments, which nest, that follow it.
size_t endOfTokenBefore(std::string_view source, size_t at) {
  for (;;) {
    while (at > 0 && space(source[at - 1]))
      --at;
    if (at < 4 || source.substr(at - 2, 2) != "*)")
      return at;
    size_t i = at - 2;
    int depth = 1;
    while (i >= 2 && depth) {
      std::string_view two = source.substr(i - 2, 2);
      if (two == "(*" || two == "*)") {
        depth += two == "*)" ? 1 : -1;
        i -= 2;
      } else {
        --i;
      }
    }
    if (depth)
      return at;
    at = i;
  }
}

// The offset of the '=' that ends the attributes at `at`: the first one
// outside their arguments, `@backend(size = 4)`, or npos.
size_t equalsAfter(std::string_view source, size_t at) {
  int depth = 0;
  for (; at < source.size(); ++at) {
    char c = source[at];
    if (c == '(')
      ++depth;
    else if (c == ')')
      --depth;
    else if (c == '=' && !depth)
      return at;
  }
  return std::string_view::npos;
}

void find(const Rule &rule, const Node &program, std::string_view source,
          std::vector<syntax::Lint> &out) {
  for (const NodePtr &item : program.kids) {
    if (item->kind != NodeKind::LetItem || item->kids.size() < 4 ||
        !item->kids[0]->kids.empty())
      continue;
    const Node *type = item->kids[3].get();
    if (type->kind == NodeKind::Lambda && !type->kids.empty())
      type = type->kids.back().get();
    if (type->kind != NodeKind::TypeValue)
      continue;
    const Node *early = nullptr, *own = nullptr;
    for (const NodePtr &k : item->kids[1]->kids)
      if (k->kind == NodeKind::Attrs && !k->kids.empty())
        early = k.get();
    for (const NodePtr &k : type->kids)
      if (k->kind == NodeKind::Attrs)
        own = k.get();
    if (!early || !own)
      continue;
    size_t from = early->kids[0]->loc.offset;
    size_t to = equalsAfter(source, from);
    if (to == std::string_view::npos)
      continue;
    size_t last = endOfTokenBefore(source, to);
    std::string attrs(source.substr(from, last - from));
    size_t end = endOfTokenBefore(source, own->loc.offset);
    syntax::Lint l;
    l.name = rule.id;
    l.loc = early->kids[0]->loc;
    l.end = static_cast<uint32_t>(last);
    l.message = cat("the attributes of '", item->text,
                    "' come after its type, where they have an effect, since ",
                    rule.adr);
    l.fixTitle =
        cat("Move the attributes of '", item->text, "' after its type");
    l.edits.push_back(
        {static_cast<uint32_t>(from), static_cast<uint32_t>(to), ""});
    l.edits.push_back({static_cast<uint32_t>(end), static_cast<uint32_t>(end),
                       cat(" ", attrs)});
    l.preferred = true;
    out.push_back(std::move(l));
  }
}

} // namespace

Rule typeAttributesAfter() {
  return {"type-attributes-after",
          "0.2.0+1391",
          "a type's attributes come after it",
          "#1741",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
