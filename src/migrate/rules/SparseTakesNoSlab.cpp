// ADR 0100, amended, and ADR 0092 (Dean, 2026-12-03): a container takes
// its allocators once, at construction, and never per call. Pia.Mem.
// SparseHash's map and set took the slab their groups' blocks come from as
// a second argument of every call that can allocate or free, as
// `insert m sp k v`, `erase m sp x`, `take m sp x`, `consume m sp x`,
// `move m sp x d` and `update m sp x e`; the map now owns its slab, built
// from leases of the allocators `with_capacity` takes, so the calls are
// `insert m k v`, `erase m x` and so on.
//
// The rule reads the syntax alone, so it drops the slab only where the
// count of arguments says the call is the old one: a map's `insert` with
// four, an `erase`, `take` or `consume` with three, a `move` or an entry's
// `update` with four. A set's old `insert s sp x` has as many arguments as
// a map's new `insert m k v`, and `with_capacity` now takes five
// allocators where it took four and a slab, so neither is touched: their
// old forms fail to type, and the error names what each argument must be.
// The rewrite drops an argument that is a plain name, the usual slab, and
// is applied by `piac migrate`; any other slab expression is reported with
// no rewrite.

#include <string>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;

// Whether a path to a function goes through Pia.Mem.SparseHash.
bool sparsePath(const Node &fn) {
  const Node *n = &fn;
  while (n->kind == NodeKind::Field && !n->kids.empty()) {
    n = n->kids[0].get();
    if ((n->kind == NodeKind::Field || n->kind == NodeKind::Name) &&
        n->text == "SparseHash")
      return true;
  }
  return false;
}

// How many arguments the old call with a slab took, or 0 when `name` took
// none or cannot be told from the new call by its arguments.
size_t oldArity(const std::string &name) {
  if (name == "insert" || name == "move" || name == "update")
    return 4;
  if (name == "erase" || name == "take" || name == "consume")
    return 3;
  return 0;
}

void visit(const Rule &rule, const Node &n, std::vector<syntax::Lint> &out) {
  if (n.kind != NodeKind::Apply || n.kids.empty())
    return;
  const Node &fn = *n.kids[0];
  if (fn.kind != NodeKind::Field || !sparsePath(fn))
    return;
  size_t arity = oldArity(fn.text);
  // kids[0] is the function, so a call of k arguments has k + 1 kids.
  if (arity == 0 || n.kids.size() != arity + 1)
    return;
  const Node &slab = *n.kids[2];
  const Node &next = *n.kids[3];
  syntax::Lint l;
  l.name = rule.id;
  l.loc = slab.loc;
  l.end = next.loc.offset;
  l.message =
      cat("Pia.Mem.SparseHash's '", fn.text, "' takes no slab since ", rule.adr,
          ": the map owns its slab, built from the allocators "
          "'with_capacity' took");
  if (slab.kind == NodeKind::Name) {
    l.preferred = true;
    l.fixTitle = cat("Drop the slab argument '", slab.text, "'");
    l.edits.push_back({slab.loc.offset, next.loc.offset, ""});
  }
  out.push_back(std::move(l));
}

void find(const Rule &rule, const Node &program, std::string_view,
          std::vector<syntax::Lint> &out) {
  syntax::preorder(program, [&](const Node &n) {
    visit(rule, n, out);
    return true;
  });
}

} // namespace

Rule sparseTakesNoSlab() {
  return {"sparse-takes-no-slab",
          "0.1.0+990",
          "Pia.Mem.SparseHash's map and set take their allocators once, at "
          "`with_capacity`, so `insert`, `erase`, `take`, `consume`, `move` "
          "and `update` take no slab argument",
          "ADR 0100",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
