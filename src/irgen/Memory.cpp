#include "irgen/Memory.h"

#include <functional>
#include <vector>

#include "meta/Expand.h"
#include "support/Cat.h"
#include "syntax/Parser.h"

namespace pia::irgen {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

std::string_view memoryTheorySource() {
  static const char kSource[] =
#include "irgen/MemorySource.inc"
      ;
  return {kSource, sizeof(kSource) - 1};
}

// The theories Memory.pia defines: RC11 and the hardware models.
static bool isMemoryTheory(const std::string &name) {
  return name == "Memory" || name == "Tso" || name == "Armv8";
}

bool usesMemoryTheory(const Node &program) {
  for (const NodePtr &item : program.kids)
    if (isMemoryTheory(item->text) && item->kind != NodeKind::Import)
      return false;
  return syntax::containsNode(program, [](const Node &n) {
    if (n.kind == NodeKind::Field && n.kids.size() == 1 &&
        n.kids[0]->kind == NodeKind::Name && n.kids[0]->flags.empty() &&
        isMemoryTheory(n.kids[0]->text))
      return true;
    if (n.kind != NodeKind::TypeName)
      return false;
    size_t dot = n.text.find('.');
    return dot != std::string::npos && isMemoryTheory(n.text.substr(0, dot));
  });
}

bool addMemoryTheory(Node &program, syntax::Diagnostics &diags) {
  // Parsed and expanded on its own, as Target is, so its operators are the
  // prelude's whatever the program declares.
  syntax::Diagnostics own;
  NodePtr theory = syntax::parseProgram(memoryTheorySource(), own);
  if (!own.hasErrors())
    meta::expand(*theory, own);
  if (own.hasErrors()) {
    for (const syntax::Diagnostic &d : own.errors())
      diags.error(program.loc, cat("internal error in the built-in theory "
                                   "'Memory', at line ",
                                   d.loc.line, ": ", d.message));
    return false;
  }
  std::vector<NodePtr> items;
  for (NodePtr &item : theory->kids) {
    if (item->kind == NodeKind::Theory || item->kind == NodeKind::Model)
      item->flags = "builtin";
    items.push_back(std::move(item));
  }
  for (NodePtr &item : program.kids)
    items.push_back(std::move(item));
  program.kids = std::move(items);
  return true;
}

} // namespace pia::irgen
