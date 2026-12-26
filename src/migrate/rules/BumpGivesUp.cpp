// #1967: what a function returns as `borrowed(r) out` is proved apart from what
// its parameters still hold, so Pia.Mem.Alloc's bump allocator gives up what
// it lends: `mem` is the memory it has left, and there is no `used` to count
// what it lent. `{ mem = b; used = 0 }` is now `{ mem = b }`.
//
// The rule reads the syntax alone: in a file that imports Pia.Mem.Alloc's
// interface and declares no `used` field of its own, a record of just those
// two fields, with `used` 0, is the old bump, and `used` is dropped. A bump
// made with some of its memory lent already is reported, since only a person
// can say which part that was.

#include <string>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;

bool importsAlloc(const Node &program) {
  for (const syntax::NodePtr &k : program.kids)
    if (k->kind == NodeKind::Import && k->text.starts_with("Pia.Mem.Alloc."))
      return true;
  return false;
}

void visit(const Rule &rule, std::string_view src, const Node &n,
           std::vector<syntax::Lint> &out) {
  if (n.kind != NodeKind::RecordLit || n.kids.size() != 2 ||
      n.kids[0]->text != "mem" || n.kids[1]->text != "used" ||
      n.kids[1]->kids.empty())
    return;
  const Node &used = *n.kids[1];
  const Node &count = *used.kids[0];
  syntax::Lint l;
  l.name = rule.id;
  l.loc = used.loc;
  l.message = cat("Pia.Mem.Alloc's 'bump' has no 'used' since ", rule.adr,
                  ": it gives up what it lends, so 'mem' is the memory it has "
                  "left");
  uint32_t from = used.loc.offset;
  uint32_t to = count.loc.offset + uint32_t(count.text.size());
  while (from > 0 && src[from - 1] != ';')
    --from;
  if (count.kind != NodeKind::IntLit || count.text != "0" || from == 0) {
    l.end = used.loc.offset + 4;
    l.message += "; make it over the part that is not lent yet, as in "
                 "'{ mem = b.[used .. len b] }'";
    out.push_back(std::move(l));
    return;
  }
  l.end = to;
  l.preferred = true;
  l.fixTitle = "Drop 'used'";
  l.edits.push_back({from - 1, to, ""});
  out.push_back(std::move(l));
}

void find(const Rule &rule, const Node &program, std::string_view src,
          std::vector<syntax::Lint> &out) {
  if (!importsAlloc(program))
    return;
  bool own = false;
  syntax::preorder(program, [&](const Node &n) {
    own |= n.kind == NodeKind::FieldDecl && n.text == "used";
    return !own;
  });
  if (own)
    return;
  syntax::preorder(program, [&](const Node &n) {
    visit(rule, src, n, out);
    return true;
  });
}

} // namespace

Rule bumpGivesUp() {
  return {"bump-gives-up",
          "0.2.0+1475",
          "Pia.Mem.Alloc's `bump` gives up what it lends, so it has no `used` "
          "field",
          "#1967",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
