// ADR 0103 (Dean, 2026-12-01): a write to a lender ends its loans. Before,
// a lent value could be passed `inout` and nothing checked that the callee
// kept the loans valid; since, only a `@keeps` parameter may take it, and
// the callee is checked to replace none of the buffers it holds. The usual
// callee that is passed its own lender while a loan is live is one that
// lends from that parameter, as `alloc (m : inout mutable bump) :
// borrowed(m) [u8]` does, or whose other parameter holds its loans, as
// `push (v : borrowed(m) inout mutable vec) (m : inout mutable bump)`
// does, so the rule adds `@keeps` there. That keeps the
// old meaning where the callee only writes in place, and piac then rejects
// the callee that does not, which is where the old program was unsound.
// A function whose every call must end the loans of the one before, as a
// coroutine's `next` must, says so with `@allow(keeps_loans)`.

#include <set>
#include <string>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

bool hasWord(const std::string &mods, const std::string &word) {
  size_t at = 0;
  while ((at = mods.find(word, at)) != std::string::npos) {
    bool start = at == 0 || mods[at - 1] == ' ';
    bool end = at + word.size() == mods.size() || mods[at + word.size()] == ' ';
    if (start && end)
      return true;
    at += word.size();
  }
  return false;
}

// The names a type lends from: `m` in `borrowed(m) [u8]`, at any depth.
// A parameter's own `borrowed` with no name adds an empty one, which no
// parameter has.
void lenders(const Node &n, std::set<std::string> &out) {
  if (n.kind == NodeKind::Annot && !n.kids.empty() &&
      n.kids[0]->kind == NodeKind::Modifiers)
    for (const NodePtr &k : n.kids[0]->kids)
      out.insert(k->text);
  for (const NodePtr &k : n.kids)
    lenders(*k, out);
}

// Whether the definition `item` says `@allow(keeps_loans)`.
bool endsLoans(const Node &item) {
  if (item.kind != NodeKind::LetItem || item.kids.size() < 2 ||
      item.kids[1]->kind != NodeKind::RetAnnot || item.kids[1]->kids.size() < 2)
    return false;
  for (const NodePtr &a : item.kids[1]->kids[1]->kids)
    if (a->text == "allow")
      for (const NodePtr &k : a->kids)
        if (k->text == "keeps_loans")
          return true;
  return false;
}

// The offset of the parameter's name in `source`, searching forward from
// its node, which starts at the `(` or the name.
size_t nameAt(std::string_view source, size_t from, const std::string &name) {
  size_t at = source.find(name, from);
  return at == std::string_view::npos ? 0 : at;
}

void report(const Rule &rule, const std::string &fn, const std::string &param,
            syntax::SourceLoc loc, size_t at, std::vector<syntax::Lint> &out) {
  syntax::Lint l;
  l.name = rule.id;
  l.loc = loc;
  l.end = loc.offset;
  l.message = cat("'", fn, "' lends from its 'inout' parameter '", param,
                  "', so callers pass it while a loan from it is live; since ",
                  rule.adr, ", that needs '@keeps ", param,
                  "', which piac checks the body keeps");
  l.fixTitle = cat("Mark '", param, "' '@keeps'");
  l.edits.push_back(
      {static_cast<uint32_t>(at), static_cast<uint32_t>(at), "@keeps "});
  l.preferred = true;
  out.push_back(std::move(l));
}

void find(const Rule &rule, const Node &program, std::string_view source,
          std::vector<syntax::Lint> &out) {
  // The interface's declaration takes no attribute, so the definition's
  // speaks for both.
  std::set<std::string> ends;
  for (const NodePtr &item : program.kids)
    if (endsLoans(*item))
      ends.insert(item->text);
  for (const NodePtr &item : program.kids) {
    // `let alloc : (m : inout mutable bump) -> borrowed(m) [u8]` in an
    // interface.
    if (item->kind == NodeKind::Interface) {
      for (const NodePtr &k : item->kids) {
        if (k->kind != NodeKind::SigVal || k->kids.empty() ||
            k->kids[0]->kids.size() < 2 || ends.count(k->text))
          continue;
        const Node *cur = k->kids[0]->kids[1].get();
        std::vector<const Node *> doms;
        for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get())
          doms.push_back(cur->kids[0].get());
        std::set<std::string> lent;
        lenders(*cur, lent);
        for (const Node *d : doms)
          lenders(*d, lent);
        for (const Node *d : doms)
          if (d->kind == NodeKind::Domain && lent.count(d->text) &&
              d->flags.rfind("keeps", 0) != 0 && !d->kids.empty() &&
              hasWord(d->kids[0]->text, "inout"))
            report(rule, k->text, d->text, d->loc,
                   nameAt(source, d->loc.offset, d->text), out);
      }
      continue;
    }
    if (item->kind != NodeKind::LetItem || item->kids.size() < 2 ||
        item->kids[0]->kind != NodeKind::Params ||
        item->kids[1]->kind != NodeKind::RetAnnot || endsLoans(*item))
      continue;
    // The result, or another parameter, as `(v : borrowed(m) inout mutable
    // vec)`, may borrow from it.
    std::set<std::string> lent;
    lenders(*item->kids[1], lent);
    for (const NodePtr &p : item->kids[0]->kids)
      if (p->kind == NodeKind::Param && !p->kids.empty())
        lenders(*p->kids[0], lent);
    for (const NodePtr &p : item->kids[0]->kids)
      if (p->kind == NodeKind::Param && lent.count(p->text) &&
          p->flags.rfind("keeps", 0) != 0 && !p->kids.empty() &&
          !p->kids[0]->kids.empty() &&
          hasWord(p->kids[0]->kids[0]->text, "inout"))
        report(rule, item->text, p->text, p->loc,
               nameAt(source, p->loc.offset, p->text), out);
  }
}

} // namespace

Rule keepsLoans() {
  return {"keeps-loans",
          "0.0.0+883",
          "a write to a lender ends its loans; a lent value may be passed "
          "`inout` only to a `@keeps` parameter",
          "ADR 0103",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
