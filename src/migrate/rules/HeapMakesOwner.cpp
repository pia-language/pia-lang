// ADR 0120, step 9 (Dean, 2026-12-10: leases as tokens): a heap's leases
// prove their blocks live only if no other allocator shares the heap's
// owner, so Pia.Mem.Heap's `make` picks the owner itself and no longer
// takes one: `Pia.Mem.Heap.make sp id n0 n1 n2 n3` is now
// `Pia.Mem.Heap.make sp n0 n1 n2 n3`.
//
// The rule reads the syntax alone: a call of `make` through a path that
// names `Heap`, or a name the file imports Pia.Mem.Heap's interface as
// (`import Pia.Mem.Heap.Heaps as H`), with six arguments is the old one,
// and its second argument is dropped. Any id expression is dropped, since
// the new `make` has no use for it.

#include <algorithm>
#include <set>
#include <string>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;

// The names `make` may be called through for Pia.Mem.Heap: `Heap`, and
// each `as` name of an import of its interface.
std::set<std::string> heapNames(const Node &program) {
  std::set<std::string> out{"Heap"};
  for (const syntax::NodePtr &k : program.kids) {
    if (k->kind != NodeKind::Import || k->text.rfind("Pia.Mem.Heap.", 0) != 0)
      continue;
    for (const syntax::NodePtr &a : k->kids)
      if (a->flags == "as")
        out.insert(a->text);
  }
  return out;
}

// Where an argument starts in the source: its leftmost node, since a
// binary expression is located at its operator, and then any parentheses
// around it.
uint32_t argStart(std::string_view src, const Node &arg) {
  uint32_t p = arg.loc.offset;
  syntax::preorder(arg, [&](const Node &k) {
    p = std::min<uint32_t>(p, k.loc.offset);
    return true;
  });
  for (;;) {
    uint32_t q = p;
    while (q > 0 && q <= src.size() &&
           (src[q - 1] == ' ' || src[q - 1] == '\t'))
      --q;
    if (q == 0 || q > src.size() || src[q - 1] != '(')
      return p;
    p = q - 1;
  }
}

void visit(const Rule &rule, const std::set<std::string> &names,
           std::string_view src, const Node &n,
           std::vector<syntax::Lint> &out) {
  if (n.kind != NodeKind::Apply || n.kids.size() != 7)
    return;
  const Node &fn = *n.kids[0];
  if (fn.kind != NodeKind::Field || fn.text != "make" || fn.kids.empty())
    return;
  const Node &path = *fn.kids[0];
  if ((path.kind != NodeKind::Field && path.kind != NodeKind::Name) ||
      !names.count(path.text))
    return;
  const Node &id = *n.kids[2];
  const Node &next = *n.kids[3];
  syntax::Lint l;
  l.name = rule.id;
  l.loc = id.loc;
  uint32_t from = argStart(src, id), to = argStart(src, next);
  l.end = to;
  l.message = cat("Pia.Mem.Heap's 'make' takes no owner since ", rule.adr,
                  ", step 9: each heap picks one no other allocator has, so "
                  "that holding one of its leases proves the block live");
  l.preferred = true;
  l.fixTitle = "Drop the owner argument";
  l.edits.push_back({from, to, ""});
  out.push_back(std::move(l));
}

void find(const Rule &rule, const Node &program, std::string_view src,
          std::vector<syntax::Lint> &out) {
  std::set<std::string> names = heapNames(program);
  syntax::preorder(program, [&](const Node &n) {
    visit(rule, names, src, n, out);
    return true;
  });
}

} // namespace

Rule heapMakesOwner() {
  return {"heap-makes-owner",
          "0.1.0+1146",
          "Pia.Mem.Heap's `make` picks the heap's owner itself, so it takes "
          "no id argument",
          "ADR 0120",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
