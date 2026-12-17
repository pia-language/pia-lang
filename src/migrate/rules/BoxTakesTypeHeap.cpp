// ADR 0120, step 8: `box t` takes its slot from its type's object cache,
// the static `Pia.Mem.Cache.objects.cache t`, so it has no region and no
// allocator to name. `Pia.Mem.Box.box t r` is now `Pia.Mem.Box.box t`, and
// `Pia.Mem.Box.make m v` is now `Pia.Mem.Box.make v`.
//
// The rule reads the syntax alone: a type `box` applied to two arguments
// through a path that names `Box`, or a name the file imports
// Pia.Mem.Box's interface as, loses its region; a call of `make` through
// one of them with two arguments loses its first, the allocator.

#include <algorithm>
#include <set>
#include <string>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;

// The paths Pia.Mem.Box is named through: `Pia.Mem.Box`, `Box`, and each
// `as` name of an import of its interface.
std::set<std::string> boxNames(const Node &program) {
  std::set<std::string> out{"Pia.Mem.Box", "Box"};
  for (const syntax::NodePtr &k : program.kids) {
    if (k->kind != NodeKind::Import || k->text.rfind("Pia.Mem.Box.", 0) != 0)
      continue;
    for (const syntax::NodePtr &a : k->kids)
      if (a->flags == "as")
        out.insert(a->text);
  }
  return out;
}

// Where an argument starts in the source: its leftmost node, then any
// parentheses around it.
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

// `Box.box t r`: drop ` r`, the region, with the space before it.
void visitType(const Rule &rule, const std::set<std::string> &names,
               std::string_view src, const Node &n,
               std::vector<syntax::Lint> &out) {
  if (n.kind != NodeKind::TypeApp || n.kids.size() != 3)
    return;
  const Node &head = *n.kids[0];
  size_t dot = head.text.rfind('.');
  if (head.kind != NodeKind::TypeName || dot == std::string::npos ||
      head.text.substr(dot + 1) != "box" ||
      !names.count(head.text.substr(0, dot)))
    return;
  const Node &region = *n.kids[2];
  if (region.kind != NodeKind::TypeName)
    return;
  uint32_t to = region.loc.offset + region.text.size();
  uint32_t from = region.loc.offset;
  while (from > 0 && from <= src.size() &&
         (src[from - 1] == ' ' || src[from - 1] == '\t'))
    --from;
  syntax::Lint l;
  l.name = rule.id;
  l.loc = region.loc;
  l.end = to;
  l.message = cat("a box takes its slot from its type's object cache since ",
                  rule.adr, ", step 8, so 'box' takes no region");
  l.preferred = true;
  l.fixTitle = "Drop the region argument";
  l.edits.push_back({from, to, ""});
  out.push_back(std::move(l));
}

// `Box.make m v` (or `Box.make<t> m v`): drop `m `, the allocator.
void visitMake(const Rule &rule, const std::set<std::string> &names,
               std::string_view src, const Node &n,
               std::vector<syntax::Lint> &out) {
  if (n.kind != NodeKind::Apply || n.kids.size() != 3)
    return;
  const Node *fn = n.kids[0].get();
  if (fn->kind == NodeKind::Instantiate && !fn->kids.empty())
    fn = fn->kids[0].get();
  if (fn->kind != NodeKind::Field || fn->text != "make" || fn->kids.empty())
    return;
  const Node &path = *fn->kids[0];
  if ((path.kind != NodeKind::Field && path.kind != NodeKind::Name) ||
      !names.count(path.text))
    return;
  const Node &alloc = *n.kids[1];
  const Node &value = *n.kids[2];
  syntax::Lint l;
  l.name = rule.id;
  l.loc = alloc.loc;
  uint32_t from = argStart(src, alloc), to = argStart(src, value);
  l.end = to;
  l.message = cat("Pia.Mem.Box's 'make' takes no allocator since ", rule.adr,
                  ", step 8: the slot comes from the type's object cache");
  l.preferred = true;
  l.fixTitle = "Drop the allocator argument";
  l.edits.push_back({from, to, ""});
  out.push_back(std::move(l));
}

void find(const Rule &rule, const Node &program, std::string_view src,
          std::vector<syntax::Lint> &out) {
  std::set<std::string> names = boxNames(program);
  syntax::preorder(program, [&](const Node &n) {
    visitType(rule, names, src, n, out);
    visitMake(rule, names, src, n, out);
    return true;
  });
}

} // namespace

Rule boxTakesTypeHeap() {
  return {"box-takes-type-heap",
          "0.1.0+1189",
          "Pia.Mem.Box's `box t` takes its slot from its type's object cache, "
          "so `box` takes no region and `make` no allocator",
          "ADR 0120",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
