// ADR 0102, section 2 (#751): the model check proves that every axiom can
// apply, so an axiom whose `requires` no value meets, which every model met
// and which said nothing, is an error.
//
// The rule reads the syntax alone, so it finds the usual typo: one term held
// between bounds that leave nothing, as in `requires f x > 10 && f x < 5`.
// Which fact was meant is for a person to say, so it has no rewrite. The
// rest take the solver, and piac --verify reports them.

#include <algorithm>
#include <cstdlib>
#include <limits>
#include <map>
#include <optional>
#include <string>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

// What a conjunction says of one term: its bounds, each strict or not.
struct Bounds {
  long double lo = -std::numeric_limits<long double>::infinity();
  long double hi = std::numeric_limits<long double>::infinity();
  bool loStrict = false, hiStrict = false;
  void above(long double v, bool strict) {
    if (v > lo || (v == lo && strict))
      lo = v, loStrict = strict;
  }
  void below(long double v, bool strict) {
    if (v < hi || (v == hi && strict))
      hi = v, hiStrict = strict;
  }
  bool empty() const { return lo > hi || (lo == hi && (loStrict || hiStrict)); }
};

std::optional<long double> literal(const Node &n) {
  if (n.kind == NodeKind::Neg && n.kids.size() == 1) {
    std::optional<long double> v = literal(*n.kids[0]);
    return v ? std::optional<long double>(-*v) : std::nullopt;
  }
  if (n.kind != NodeKind::IntLit && n.kind != NodeKind::FloatLit)
    return std::nullopt;
  std::string digits;
  for (char c : n.text)
    if (c != '_' && c != '\'')
      digits += c;
  char *end = nullptr;
  long double v = std::strtold(digits.c_str(), &end);
  if (end != digits.c_str() + digits.size())
    return std::nullopt;
  return v;
}

// Adds what `p` says of the terms it compares with a literal; `never` is
// the term left with no value.
void read(const Node &p, std::map<std::string, Bounds> &terms,
          std::string &never) {
  if (p.kind != NodeKind::Binary || p.kids.size() != 2)
    return;
  if (p.text == "&&") {
    read(*p.kids[0], terms, never);
    read(*p.kids[1], terms, never);
    return;
  }
  std::string op = p.text;
  const Node *term = p.kids[0].get();
  std::optional<long double> v = literal(*p.kids[1]);
  if (!v) {
    term = p.kids[1].get();
    v = literal(*p.kids[0]);
    // `5 < t` says `t > 5`.
    if (op[0] == '<' && op != "<>")
      op[0] = '>';
    else if (op[0] == '>')
      op[0] = '<';
  }
  std::string name = syntax::show(*term);
  // `...` stands for a term with no short form, so two may differ.
  if (!v || name.find("...") != std::string::npos)
    return;
  Bounds &b = terms[name];
  if (op == ">" || op == ">=" || op == "=")
    b.above(*v, op == ">");
  if (op == "<" || op == "<=" || op == "=")
    b.below(*v, op == "<");
  if (b.empty() && never.empty())
    never = name;
}

void walk(const Rule &rule, const Node &n, std::vector<syntax::Lint> &out) {
  for (const NodePtr &k : n.kids)
    walk(rule, *k, out);
  if (n.kind != NodeKind::LetItem || n.flags.find("axiom") == std::string::npos)
    return;
  std::map<std::string, Bounds> terms;
  std::string never;
  bool denies = false;
  for (const NodePtr &k : n.kids)
    if (k->kind == NodeKind::Contracts)
      for (const NodePtr &c : k->kids) {
        if (c->kind == NodeKind::Requires)
          read(*c->kids[0], terms, never);
        denies |= c->kind == NodeKind::Ensures &&
                  c->kids[0]->kind == NodeKind::BoolLit &&
                  c->kids[0]->text == "false";
      }
  if (never.empty() || denies)
    return;
  syntax::Lint l;
  l.name = rule.id;
  l.loc = n.loc;
  l.end = n.loc.offset;
  l.message = cat("the axiom '", n.text,
                  "' never applies, since its "
                  "'requires' leaves '",
                  never,
                  "' no value, and that is an "
                  "error since ",
                  rule.adr,
                  ": fix the 'requires', or delete "
                  "the axiom, which says nothing");
  l.preferred = false;
  out.push_back(std::move(l));
}

void find(const Rule &rule, const Node &program, std::string_view,
          std::vector<syntax::Lint> &out) {
  walk(rule, program, out);
}

} // namespace

Rule axiomNeverApplies() {
  return {"axiom-never-applies",
          "0.2.0+1389",
          "an axiom whose 'requires' no value meets is an error",
          "ADR 0102",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
