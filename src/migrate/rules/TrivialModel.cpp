// ADR 0102, section 3 (#752): a theory whose axioms hold when each of its
// sorts has one value cannot tell any two of them apart, and that is an
// error, `trivial_model`, unless the theory says `@allow(trivial_model)`.
//
// Such a theory is weak, not wrong, so the rewrite keeps it accepted by
// adding the attribute, which the trust report then lists. Only the solver
// knows which theories have such a model, so the syntax alone finds nothing
// here: piac migrate asks piac about each theory `trivialModelCandidates`
// names, and gives the answer to `allowTrivialModel`.

#include <string>
#include <utility>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

bool has(const Node &n, std::string_view flag) {
  return n.flags.find(flag) != std::string::npos;
}

// Declared here, with a sort and an axiom, and no `@allow` yet.
bool candidate(const Node &item) {
  if (item.kind != NodeKind::Theory || has(item, "alias") ||
      has(item, "imported") || has(item, "allow_trivial_model"))
    return false;
  bool sort = false, axiom = false;
  for (const NodePtr &m : item.kids) {
    sort |= m->kind == NodeKind::SortItem;
    axiom |= m->kind == NodeKind::LetItem && has(*m, "axiom");
  }
  return sort && axiom;
}

void find(const Rule &, const Node &, std::string_view,
          std::vector<syntax::Lint> &) {}

} // namespace

std::vector<std::string> trivialModelCandidates(const Node &program) {
  std::vector<std::string> out;
  for (const NodePtr &item : program.kids)
    if (candidate(*item))
      out.push_back(item->text);
  return out;
}

std::vector<syntax::Lint>
allowTrivialModel(const Node &program, std::string_view source,
                  const std::set<std::string> &theories) {
  const Rule rule = trivialModel();
  std::vector<syntax::Lint> out;
  for (const NodePtr &item : program.kids) {
    if (!candidate(*item) || !theories.count(item->text))
      continue;
    // The name is the first word after `let theory`.
    size_t at = source.find("theory", item->loc.offset);
    at = at == std::string_view::npos ? at : source.find(item->text, at + 6);
    if (at == std::string_view::npos)
      continue;
    uint32_t end = uint32_t(at + item->text.size());
    syntax::Lint l;
    l.name = rule.id;
    l.loc = item->loc;
    l.end = end;
    l.message = cat("the axioms of the theory '", item->text,
                    "' hold when each of its sorts has one value, and that is "
                    "an error since ",
                    rule.adr,
                    ": add the axioms that tell values apart, or accept it "
                    "with '@allow(trivial_model)'");
    l.fixTitle = "accept the theory as it is with '@allow(trivial_model)'";
    l.edits.push_back({end, end, " @allow(trivial_model)"});
    out.push_back(std::move(l));
  }
  return out;
}

Rule trivialModel() {
  Rule r;
  r.id = "trivial-model";
  r.introduced = "0.2.0+1369";
  r.summary = "a theory with a one-point model says so";
  r.adr = "ADR 0102";
  r.find = find;
  return r;
}

} // namespace pia::migrate
