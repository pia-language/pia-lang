// Case files for `piac --test --cases=DIR`. See CaseFile.h.

#include "CaseFile.h"

#include <functional>
#include <map>
#include <sstream>
#include <utility>

#include "support/Cat.h"
#include "syntax/Parser.h"

namespace pia::testmode {
namespace {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

std::optional<unsigned long long> numberOf(const Node &n) {
  if (n.kind != NodeKind::IntLit || n.text.empty() || n.text.size() > 20 ||
      n.text.find_first_not_of("0123456789") != std::string::npos)
    return std::nullopt;
  unsigned long long v = 0;
  for (char c : n.text) {
    unsigned long long d = c - '0';
    if (v > (~0ull - d) / 10)
      return std::nullopt;
    v = v * 10 + d;
  }
  return v;
}

bool names(const Node &n, const std::string &f) {
  if (n.kind == NodeKind::Name && n.text == f)
    return true;
  for (const NodePtr &k : n.kids)
    if (names(*k, f))
      return true;
  return false;
}

// `Pia.Core.Bit.bit_floor` as written, which no import has resolved yet, as
// one name.
void joinPath(NodePtr &n) {
  if (n->kind != NodeKind::Field || n->kids.size() != 1)
    return;
  joinPath(n->kids[0]);
  if (n->kids[0]->kind == NodeKind::Name)
    n = syntax::makeNode(NodeKind::Name, n->loc,
                         cat(n->kids[0]->text, ".", n->text));
}

// The `name = value` pairs of the row that broke the case.
std::vector<std::pair<std::string, std::string>> values(const RunCase &c) {
  std::vector<std::pair<std::string, std::string>> out;
  std::string fields = c.observed;
  if (!c.isProperty()) {
    // A run case's inputs are C literals, which describe() reads.
    fields = describe(c);
    for (size_t at; (at = fields.find(", ")) != std::string::npos;)
      fields.replace(at, 2, "\t");
  }
  std::istringstream in(fields);
  for (std::string field; std::getline(in, field, '\t');)
    if (size_t eq = field.find(" = "); eq != std::string::npos)
      out.emplace_back(field.substr(0, eq), field.substr(eq + 3));
  return out;
}

// Whether the harness wrote the value whole, as Pia writes it. A box is
// shown as `box (v)`, which is no literal: making one can fail.
bool writable(const std::string &v) {
  return v.find("...") == std::string::npos &&
         v.find("box (") == std::string::npos;
}

const char *const kReplay = "Pia.Test.Gen.replay";

// The choices of a row, `[1; 0; 5]`, or false when `n` is no such list.
bool choicesOf(const Node &n, std::vector<unsigned long long> &out) {
  if (n.kind != NodeKind::ListLit)
    return false;
  for (const NodePtr &k : n.kids) {
    std::optional<unsigned long long> v = numberOf(*k);
    if (!v)
      return false;
    out.push_back(*v);
  }
  return true;
}

// The value as an argument.
std::string argument(const std::string &v) {
  bool whole = v.find(' ') == std::string::npos || v[0] == '[' || v[0] == '{' ||
               v[0] == '(';
  return whole && v[0] != '-' ? v : cat("(", v, ")");
}

std::vector<Property::Arg> parameters(const RunCase &c) {
  if (c.isProperty())
    return c.property.args;
  std::vector<Property::Arg> out;
  out.reserve(c.params.size());
  for (size_t i = 0; i < c.params.size(); ++i)
    out.push_back({c.params[i], c.paramTypes[i].pia, c.paramTypes[i].written});
  return out;
}

// How many elements the array `v` has as written, `[1; [2; 3]]`.
size_t elements(const std::string &v) {
  size_t depth = 0, count = 1;
  for (char c : v) {
    depth += c == '[' || c == '{' || c == '(';
    depth -= c == ']' || c == '}' || c == ')';
    count += c == ';' && depth == 1;
  }
  return count;
}

std::optional<std::string> callOf(const RunCase &c, bool bindWritten) {
  std::map<std::string, std::string> row;
  for (auto &[name, v] : values(c))
    row.emplace(name, v);
  std::string lets, call = c.function;
  std::vector<Property::Arg> args = parameters(c);
  if (args.empty())
    return std::nullopt;
  for (const Property::Arg &a : args) {
    auto v = row.find(a.name);
    if (v == row.end() || !writable(v->second))
      return std::nullopt;
    // An array literal is not a slice, so the array has a name too.
    bool slice = a.type.size() > 2 && a.type.front() == '[' &&
                 a.type.back() == ']' && elements(a.type) == 1 &&
                 v->second != "[]";
    if (bindWritten && (a.written || slice)) {
      std::string type = a.type == "?" ? "" : cat(a.type, " ");
      if (slice)
        type = cat(a.type.substr(0, a.type.size() - 1), "; ",
                   elements(v->second), "] ");
      lets += cat("let ", a.name, " : ", a.written ? "mutable " : "", type,
                  "= ", v->second, " in ");
      call += cat(" ", a.name);
    } else {
      call += cat(" ", argument(v->second));
    }
  }
  return lets + call;
}

} // namespace

std::string caseFilePath(const std::string &dir, const std::string &file) {
  std::string stem = file.substr(file.find_last_of('/') + 1);
  for (const char *end : {".md", ".pia"}) {
    std::string e = end;
    if (stem.size() > e.size() &&
        stem.compare(stem.size() - e.size(), e.size(), e) == 0)
      stem.resize(stem.size() - e.size());
  }
  return cat(dir, "/", stem, ".cases.pia");
}

std::vector<Replay> addRows(Node &program, const std::string &text,
                            const std::string &path,
                            syntax::Diagnostics &diags) {
  NodePtr rows = syntax::parseProgram(text, diags);
  if (!rows || diags.hasErrors())
    return {};
  std::map<std::string, int> count;
  std::vector<Replay> replays;
  std::vector<NodePtr> added;
  for (NodePtr &item : rows->kids) {
    Node *call = item->kind == NodeKind::ExprItem && !item->kids.empty()
                     ? item->kids[0].get()
                     : nullptr;
    if (call && call->kind == NodeKind::Apply && !call->kids.empty())
      joinPath(call->kids[0]);
    if (!call || call->kind != NodeKind::Apply || call->kids.size() < 2 ||
        call->kids[0]->kind != NodeKind::Name) {
      diags.error(item->loc, "a case file holds one call to a line, with a "
                             "value for each parameter, as in 'clamp 3 0 9'");
      continue;
    }
    std::string f = call->kids[0]->text;
    std::optional<Replay> replay;
    if (f == kReplay) {
      replay.emplace();
      std::optional<unsigned long long> size;
      if (call->kids.size() == 4 && call->kids[1]->kind == NodeKind::Name)
        size = numberOf(*call->kids[2]);
      if (!size || !choicesOf(*call->kids[3], replay->choices)) {
        diags.error(item->loc,
                    cat("a row kept as its choices names the function, the "
                        "size and the choices, as in '",
                        kReplay, " clamp 3 [1; 0; 5]'"));
        continue;
      }
      replay->size = *size;
      f = call->kids[1]->text;
    }
    // An import's definitions sit at the import, with their own place as
    // their origin, and a row does the same.
    syntax::SourceLoc at;
    for (const NodePtr &k : program.kids)
      if (k->kind == NodeKind::ExprItem && names(*k, f)) {
        at = k->loc;
        break;
      }
    if (!at.line && !program.kids.empty())
      at = program.kids.front()->loc;
    at.origin =
        syntax::addSourceOrigin({path, item->loc.line, item->loc.column});
    if (replay) {
      replay->function = f;
      replay->number = ++count[f];
      replay->loc = at;
      replays.push_back(std::move(*replay));
      continue;
    }
    auto quote = syntax::makeNode(NodeKind::Quote, at);
    quote->add(std::move(item->kids[0]));
    auto row = syntax::makeNode(NodeKind::Apply, at);
    row->add(syntax::makeNode(NodeKind::Name, at, "Pia.Test.Gen.check_row"));
    row->add(syntax::makeNode(NodeKind::Name, at, f));
    row->add(
        syntax::makeNode(NodeKind::IntLit, at, std::to_string(++count[f])));
    row->add(std::move(quote));
    std::function<void(Node &)> place = [&](Node &n) {
      n.loc = at;
      for (NodePtr &k : n.kids)
        place(*k);
    };
    place(*row);
    auto made = syntax::makeNode(NodeKind::ExprItem, at);
    made->add(std::move(row));
    added.push_back(std::move(made));
  }
  if (diags.hasErrors())
    return {};
  for (NodePtr &row : added)
    program.kids.push_back(std::move(row));
  return replays;
}

void printErrors(std::ostream &os, const syntax::Diagnostics &diags,
                 const std::string &file, const std::string &source,
                 const std::string &path, const std::string &text) {
  for (syntax::Diagnostic d : diags.errors()) {
    const syntax::SourceOrigin *o =
        d.loc.origin ? syntax::sourceOrigin(d.loc.origin) : nullptr;
    if (path.empty() || !o || o->file != path) {
      syntax::printDiagnostic(os, d, "error", file, source);
      continue;
    }
    d.loc.line = o->line;
    d.loc.column = o->column;
    size_t at = 0;
    for (uint32_t line = 1; line < o->line; ++line)
      at = text.find('\n', at) + 1;
    d.loc.offset = static_cast<uint32_t>(at) + o->column - 1;
    syntax::printDiagnostic(os, d, "error", path, text);
  }
}

std::optional<std::string> failingCall(const RunCase &c) {
  if (c.property.built < 2)
    if (std::optional<std::string> call = callOf(c, /*bindWritten=*/false))
      return call;
  if (!c.isProperty() || c.property.args.empty())
    return std::nullopt;
  std::string row = cat(kReplay, " ", c.function, " ", c.property.size, " [");
  const char *sep = "";
  for (unsigned long long v : c.property.choices) {
    row += cat(sep, v);
    sep = "; ";
  }
  return row + "]";
}

std::optional<std::string> callToPaste(const RunCase &c) {
  if (c.property.built > 0)
    return std::nullopt;
  return callOf(c, /*bindWritten=*/true);
}

size_t appendRows(std::string &text, const std::string &file,
                  const std::vector<std::string> &calls) {
  if (text.empty())
    text = cat("(* Rows that broke a property of ",
               file.substr(file.find_last_of('/') + 1),
               ", one call to a line. `piac --test\n   --cases=DIR` wrote "
               "them and checks each one on every build; add your own the\n"
               "   same way. *)\n");
  if (text.back() != '\n')
    text += '\n';
  size_t added = 0;
  for (const std::string &call : calls)
    if (cat("\n", text).find(cat("\n", call, "\n")) == std::string::npos) {
      text += cat(call, "\n");
      ++added;
    }
  return added;
}

} // namespace pia::testmode
