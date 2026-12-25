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

bool names(const Node &n, const std::string &f) {
  if (n.kind == NodeKind::Name && n.text == f)
    return true;
  for (const NodePtr &k : n.kids)
    if (names(*k, f))
      return true;
  return false;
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

// Whether the harness wrote the value whole, as Pia writes it.
bool writable(const std::string &v) {
  return v.find("...") == std::string::npos &&
         v.find("inf") == std::string::npos &&
         v.find("nan") == std::string::npos;
}

// The value as an argument.
std::string argument(const std::string &v) {
  bool whole = v.find(' ') == std::string::npos || v[0] == '[' || v[0] == '{';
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
    if (bindWritten && a.written) {
      lets += cat("let ", a.name, " : mutable ", a.type == "?" ? "" : a.type,
                  a.type == "?" ? "= " : " = ", v->second, " in ");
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

void addRows(Node &program, const std::string &text, const std::string &path,
             syntax::Diagnostics &diags) {
  NodePtr rows = syntax::parseProgram(text, diags);
  if (!rows || diags.hasErrors())
    return;
  std::map<std::string, int> count;
  std::vector<NodePtr> added;
  for (NodePtr &item : rows->kids) {
    const Node *call = item->kind == NodeKind::ExprItem && !item->kids.empty()
                           ? item->kids[0].get()
                           : nullptr;
    if (!call || call->kind != NodeKind::Apply || call->kids.size() < 2 ||
        call->kids[0]->kind != NodeKind::Name) {
      diags.error(item->loc, "a case file holds one call to a line, with a "
                             "value for each parameter, as in 'clamp 3 0 9'");
      continue;
    }
    const std::string f = call->kids[0]->text;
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
  if (!diags.hasErrors())
    for (NodePtr &row : added)
      program.kids.push_back(std::move(row));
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
  return callOf(c, /*bindWritten=*/false);
}

std::optional<std::string> callToPaste(const RunCase &c) {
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
