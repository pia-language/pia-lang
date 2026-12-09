// #1166 (Dean, 2026-12-09): a local is written only when it is declared
// `mutable`. Before, a slice local bound to a writable buffer, `let a = m`,
// could be written, `a.[i] <- v`, and passed to an `inout` or `out` buffer
// parameter, without `mutable`; since, both need `let a : mutable = m`.
//
// The rule runs before types are known, so it finds each local `let` that
// is not `mutable` and whose body writes an element through its name,
// `a.[i] <- v` or `a.[i].f <- v`, and adds `mutable`: `let a = e` becomes
// `let a : mutable = e`, and `let a : [u8] = e` becomes `let a : mutable
// [u8] = e`. `mutable` lets a local be rebound and written; a local that is
// never rebound means what it did, so `piac migrate` applies it. So is a
// local passed by name to an `inout` or `out` buffer parameter of a
// function the same file defines; one passed to an imported function is
// left to the build's error, which says to declare it `mutable`.

#include <cctype>
#include <map>
#include <string>
#include <vector>

#include "migrate/rules/Rules.h"

namespace pia::migrate {

namespace {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

// Whether `place`, the left of an assignment, writes an element reached
// through the name `x`: `x.[i]`, `x.[i].f`, `x.[i].[j]`.
bool writesThrough(const Node &place, const std::string &x) {
  const Node *p = &place;
  bool indexed = false;
  while ((p->kind == NodeKind::Index || p->kind == NodeKind::Field) &&
         !p->kids.empty()) {
    indexed |= p->kind == NodeKind::Index;
    p = p->kids[0].get();
  }
  return indexed && p->kind == NodeKind::Name && p->flags.empty() &&
         p->text == x;
}

// For each function the file defines, whether each argument a call passes
// is an `inout` or `out` buffer: deduced `type` parameters take none.
using Writers = std::map<std::string, std::vector<bool>>;

void writers(const Node &n, Writers &out) {
  if (n.kind == NodeKind::LetItem && !n.kids.empty() &&
      n.kids[0]->kind == NodeKind::Params && !n.kids[0]->kids.empty()) {
    std::vector<bool> args;
    for (const NodePtr &p : n.kids[0]->kids) {
      const Node *a = p->kids.empty() ? nullptr : p->kids[0].get();
      if (!a || a->kind != NodeKind::Annot || a->kids.size() < 2) {
        args.push_back(false);
        continue;
      }
      if (a->kids[1]->kind == NodeKind::TypeKind)
        continue;
      const std::string &mods = a->kids[0]->text;
      bool buffer = a->kids[1]->kind == NodeKind::SliceType ||
                    a->kids[1]->kind == NodeKind::ArrayType;
      bool written = mods.find("inout") != std::string::npos ||
                     (" " + mods + " ").find(" out ") != std::string::npos;
      args.push_back(buffer && written);
    }
    out[n.text] = std::move(args);
  }
  for (const NodePtr &k : n.kids)
    writers(*k, out);
}

bool writes(const Node &n, const std::string &x, const Writers &ws) {
  if (n.kind == NodeKind::Assign && !n.kids.empty() &&
      writesThrough(*n.kids[0], x))
    return true;
  if (n.kind == NodeKind::Apply && !n.kids.empty() &&
      n.kids[0]->kind == NodeKind::Name)
    if (auto w = ws.find(n.kids[0]->text); w != ws.end())
      for (size_t i = 1; i < n.kids.size() && i - 1 < w->second.size(); ++i)
        if (w->second[i - 1] && n.kids[i]->kind == NodeKind::Name &&
            n.kids[i]->flags.empty() && n.kids[i]->text == x)
          return true;
  for (const NodePtr &k : n.kids)
    if (writes(*k, x, ws))
      return true;
  return false;
}

// The offset one past the name of the `let` at `n`, or npos.
size_t afterName(const Node &n, std::string_view source) {
  size_t at = n.loc.offset;
  if (source.compare(at, 3, "let") != 0)
    return std::string_view::npos;
  for (size_t i = at + 3; i + n.text.size() <= source.size(); ++i) {
    if (source.compare(i, n.text.size(), n.text) != 0)
      continue;
    char before = source[i - 1];
    size_t end = i + n.text.size();
    char after = end < source.size() ? source[end] : ' ';
    auto word = [](char c) {
      return std::isalnum(static_cast<unsigned char>(c)) || c == '_' ||
             c == '\'';
    };
    if (!word(before) && !word(after))
      return end;
    if (source[i] == '=' || source[i] == ':')
      break;
  }
  return std::string_view::npos;
}

void lets(const Rule &rule, const Node &n, std::string_view source,
          const Writers &ws, std::vector<syntax::Lint> &out) {
  for (const NodePtr &k : n.kids)
    lets(rule, *k, source, ws, out);
  if (n.kind != NodeKind::LetIn || n.kids.size() < 5 || !n.flags.empty() ||
      !n.kids[0]->kids.empty())
    return;
  const Node &ret = *n.kids[1];
  const Node *annot = ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
                              ret.kids[0]->kind == NodeKind::Annot
                          ? ret.kids[0].get()
                          : nullptr;
  if (annot && annot->kids.size() > 1 &&
      annot->kids[0]->text.find("mutable") != std::string::npos)
    return;
  if (!writes(*n.kids[4], n.text, ws))
    return;
  syntax::TextEdit edit;
  if (annot && annot->kids.size() > 1 &&
      annot->kids[1]->kind != NodeKind::None) {
    auto at = static_cast<uint32_t>(annot->kids[1]->loc.offset);
    edit = {at, at, "mutable "};
  } else if (ret.kind == NodeKind::None) {
    size_t end = afterName(n, source);
    if (end == std::string_view::npos)
      return;
    auto at = static_cast<uint32_t>(end);
    edit = {at, at, " : mutable"};
  } else {
    return;
  }
  syntax::Lint l;
  l.name = rule.id;
  l.loc = n.loc;
  l.end = static_cast<uint32_t>(n.loc.offset + 3);
  l.message = "'" + n.text +
              "' is written, so it is declared 'mutable', since " + rule.adr;
  l.fixTitle = "Declare '" + n.text + "' mutable";
  l.edits.push_back(std::move(edit));
  l.preferred = true;
  out.push_back(std::move(l));
}

void find(const Rule &rule, const Node &program, std::string_view source,
          std::vector<syntax::Lint> &out) {
  Writers ws;
  writers(program, ws);
  lets(rule, program, source, ws, out);
}

} // namespace

Rule sliceLocalsMutable() {
  return {"slice-locals-mutable",
          "0.1.0+1123",
          "a local slice is written only when it is declared `mutable`",
          "#1166",
          /*inBuilds=*/false,
          find};
}

} // namespace pia::migrate
