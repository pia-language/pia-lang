// ADR 0103, section 4, and ADR 0112, section 8 (Dean, 2026-12-03): a map's
// `insert m k v` gave `result bool oom`, true when it added k; it now gives
// k's spot and that bool as a tuple, `result (spot, bool) oom`, so that
// `let e, inserted = insert m k v ? in e <- y` writes again with no second
// search.
//
// A map's insert takes three arguments and a set's two, so the rule looks
// at the syntax alone; a sparse map's, reached through
// Pia.Mem.SparseHash, takes four and its set's three, since both take the
// slab. Where the old result was read as a bool, it reads
// the bool out of the tuple, which keeps the old meaning, so `piac migrate`
// applies it: `let b = insert m k v ? in` becomes `let _, b = ...`, a
// `match insert m k v with | Ok b ->` arm becomes `| Ok (_, b) ->`, and
// `insert m k v ?` anywhere else becomes `(insert m k v ?).1`. A result that
// was dropped, as in `let _ = insert m k v ? in` or `insert m k v ?; ...`,
// or a binding already read as a tuple or a spot, through a field or by
// `e <- y`, is left alone.

#include <string>

#include "migrate/rules/Rules.h"
#include "support/Cat.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

// Whether a path to `insert` goes through Pia.Mem.SparseHash, whose map
// insert also takes the slab, as `insert m sp k v`, and whose set insert
// is `insert s sp x`, which still gives a bool.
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

// Whether `n` is `insert m k v`, or `M.insert m k v` through a path, or
// `Pia.Mem.SparseHash.insert m sp k v`.
bool oldInsert(const Node &n) {
  if (n.kind != NodeKind::Apply)
    return false;
  const Node &fn = *n.kids[0];
  if (fn.kind == NodeKind::Name)
    return fn.text == "insert" && n.kids.size() == 4;
  if (fn.kind != NodeKind::Field || fn.text != "insert")
    return false;
  return n.kids.size() == (sparsePath(fn) ? 5u : 4u);
}

// Where the call starts: the head of its function's path.
uint32_t startOf(const Node &call) {
  const Node *fn = call.kids[0].get();
  while (fn->kind == NodeKind::Field && !fn->kids.empty())
    fn = fn->kids[0].get();
  return fn->loc.offset;
}

// Whether `body` reads `name` as the new result already: through a field,
// as in `name.1`, or by `name <- y`.
bool usedAsSpot(const Node &body, const std::string &name) {
  bool spot = false;
  syntax::preorder(body, [&](const Node &n) {
    if (n.kind == NodeKind::Field && !n.kids.empty() &&
        n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == name)
      spot = true;
    if (n.kind == NodeKind::Assign && !n.kids.empty() &&
        n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == name)
      spot = true;
    return !spot;
  });
  return spot;
}

// Whether `body` names `name` at all.
bool uses(const Node &body, const std::string &name) {
  bool seen = false;
  syntax::preorder(body, [&](const Node &n) {
    if (n.kind == NodeKind::Name && n.text == name)
      seen = true;
    return !seen;
  });
  return seen;
}

syntax::Lint lint(const Rule &rule, syntax::SourceLoc at, uint32_t end) {
  syntax::Lint l;
  l.name = rule.id;
  l.loc = at;
  l.end = end;
  l.message =
      cat("a map's 'insert m k v' gives k's spot and whether it added k, "
          "'(e, inserted)', since ",
          rule.adr, ", not that bool alone");
  l.preferred = true;
  return l;
}

// `insert m k v ?` read as a bool: `(insert m k v ?).1`.
void wrap(const Rule &rule, const Node &tryNode,
          std::vector<syntax::Lint> &out) {
  const Node &call = *tryNode.kids[0];
  uint32_t start = startOf(call);
  uint32_t end = tryNode.loc.offset + 1; // just past the `?`
  syntax::SourceLoc at = call.kids[0]->loc;
  at.offset = start;
  syntax::Lint l = lint(rule, at, end);
  l.fixTitle = "Read the bool out of the tuple: '.1'";
  l.edits.push_back({start, start, "("});
  l.edits.push_back({end, end, ").1"});
  out.push_back(std::move(l));
}

// Looks at n's own children, so a preorder walk, which needs no recursion
// for a long chain of operators (#642), sees each call with its parent.
void visit(const Rule &rule, const Node &n, std::string_view source,
           std::vector<syntax::Lint> &out) {
  // `match insert m k v with | Ok b -> ... b ...`.
  if (n.kind == NodeKind::Match && !n.kids.empty() && oldInsert(*n.kids[0])) {
    for (size_t i = 1; i < n.kids.size(); ++i) {
      const Node &arm = *n.kids[i];
      if (arm.kind != NodeKind::Arm || arm.kids.size() < 2)
        continue;
      const Node &p = *arm.kids[0];
      if (p.kind != NodeKind::PCtor || p.text != "Ok" || p.kids.empty() ||
          p.kids[0]->kind != NodeKind::PVar)
        continue;
      const std::string &b = p.kids[0]->text;
      if (b == "_" || !uses(*arm.kids[1], b) || usedAsSpot(*arm.kids[1], b))
        continue;
      uint32_t at = p.kids[0]->loc.offset;
      uint32_t end = at + static_cast<uint32_t>(b.size());
      syntax::Lint l = lint(rule, p.kids[0]->loc, end);
      l.fixTitle = cat("Take the bool out of the tuple: 'Ok (_, ", b, ")'");
      l.edits.push_back({at, end, cat("(_, ", b, ")")});
      out.push_back(std::move(l));
    }
  }
  for (size_t i = 0; i < n.kids.size(); ++i) {
    const Node &k = *n.kids[i];
    if (k.kind != NodeKind::Try || k.kids.empty() || !oldInsert(*k.kids[0]))
      continue;
    // `let b = insert m k v ? in body`: LetIn's value is kids[3].
    if (n.kind == NodeKind::LetIn && i == 3) {
      bool dropped = n.text == "_" || n.kids.size() < 5 ||
                     !uses(*n.kids[4], n.text) ||
                     usedAsSpot(*n.kids[4], n.text);
      if (dropped)
        continue;
      // The binder follows `let`: `let b` becomes `let _, b`.
      size_t at = source.find(n.text, n.loc.offset + 3);
      if (at == std::string_view::npos)
        continue;
      syntax::Lint l = lint(rule, n.loc, static_cast<uint32_t>(at));
      l.fixTitle = cat("Bind the bool out of the tuple: 'let _, ", n.text, "'");
      l.edits.push_back(
          {static_cast<uint32_t>(at), static_cast<uint32_t>(at), "_, "});
      out.push_back(std::move(l));
    } else if (!(n.kind == NodeKind::Sequence && i == 0) &&
               n.kind != NodeKind::Field && n.kind != NodeKind::Match) {
      // Not a statement, which drops the result, nor the object of a field,
      // as in `(insert m k v ?).1`, nor what a pattern takes apart, as in
      // `let e, inserted = insert m k v ? in`: each reads the tuple already.
      wrap(rule, k, out);
    }
  }
}

void find(const Rule &rule, const Node &program, std::string_view source,
          std::vector<syntax::Lint> &out) {
  syntax::preorder(program, [&](const Node &n) {
    visit(rule, n, source, out);
    return true;
  });
}

} // namespace

Rule insertGivesSpot() {
  return {"insert-gives-spot",
          "0.0.0+940",
          "a map's `insert m k v` gives `result (spot, bool) oom`, k's spot "
          "and whether it added k, not `result bool oom`",
          "ADR 0112",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
