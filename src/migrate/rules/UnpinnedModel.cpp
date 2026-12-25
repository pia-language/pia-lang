// ADR 0102, section 4 (#753): a model proved in Lean names the Lean terms
// that the theory's functions are, `with rsin = "Real.sin"`. One that names
// none proves only that the axioms can be met, and is an error,
// `unpinned_model`, unless it says `@allow(unpinned_model)`.
//
// Which terms a proof uses is in its Lean file, which piac does not read, so
// the rewrite adds the attribute. The statement stays as it was, so the
// receipt still proves it, and the trust report lists the model.

#include <string>
#include <utility>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

void find(const Rule &rule, const Node &program, std::string_view source,
          std::vector<syntax::Lint> &out) {
  for (const NodePtr &item : program.kids) {
    if (item->kind != NodeKind::Model || item->kids.size() != 2 ||
        item->kids[1]->kind != NodeKind::ByLean ||
        !item->kids[1]->kids.empty() ||
        item->flags.find("allow_unpinned_model") != std::string::npos)
      continue;
    // The attribute goes after the theory's name, before the `=`.
    const Node &theory = *item->kids[0];
    if (source.compare(theory.loc.offset, theory.text.size(), theory.text) != 0)
      continue;
    uint32_t end = uint32_t(theory.loc.offset + theory.text.size());
    syntax::Lint l;
    l.name = rule.id;
    l.loc = item->loc;
    l.end = end;
    l.message = cat(
        "the Lean model '", item->text, "' of '", theory.text,
        "' names no Lean term, and that is an error since ", rule.adr,
        ": pin what the theory's functions are, 'by lean ", item->kids[1]->text,
        " with f = \"Real.sin\"', or accept it with "
        "'@allow(unpinned_model)'");
    l.preferred = true;
    l.fixTitle = "accept the model as it is with '@allow(unpinned_model)'";
    l.edits.push_back({end, end, " @allow(unpinned_model)"});
    out.push_back(std::move(l));
  }
}

} // namespace

Rule unpinnedModel() {
  Rule r;
  r.id = "unpinned-model";
  r.introduced = "0.2.0+1440";
  r.summary = "a Lean model that pins no term says so";
  r.adr = "ADR 0102";
  r.find = find;
  return r;
}

} // namespace pia::migrate
