#include "Needless.h"

#include <algorithm>
#include <iostream>
#include <map>
#include <set>
#include <vector>

#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/BuiltinOps.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringRef.h"

#include "dialect/PiaDialect.h"
#include "support/Cat.h"
#include "syntax/Diagnostics.h"
#include "syntax/Interfaces.h"
#include "syntax/Lint.h"

namespace pia::piac {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

const Node *functionAt(const Node &tree, uint32_t at) {
  const Node *in = nullptr;
  for (const NodePtr &item : tree.kids)
    if (item->kind == NodeKind::LetItem &&
        item->flags.find("import") == std::string::npos &&
        item->loc.offset <= at && (!in || in->loc.offset <= item->loc.offset))
      in = item.get();
  return in;
}

void warnNeedlessAsserts(const Asserted &asserted, const Node &tree,
                         const std::string &file, std::string_view source) {
  for (const auto &[at, a] : asserted) {
    const Node *in = functionAt(tree, at);
    if (!a.needless || !in || syntax::allowsLint(*in, "needless_assert"))
      continue;
    syntax::Lint l;
    l.name = "needless_assert";
    l.loc = a.at;
    l.message = cat("nothing in '", in->text, "' may have given ",
                    a.name.empty() ? "this" : cat("'", a.name, "'"),
                    " to another holder", a.readable ? " to write" : "",
                    ", which piac sees without this assertion; leave it out");
    syntax::printLint(std::cerr, l, file, source);
  }
}

namespace {

bool isLoan(const Node &n) {
  return n.kind == NodeKind::Apply && n.kids.size() == 3 &&
         n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == "unsafe" &&
         n.kids[1]->kind == NodeKind::Name && n.kids[1]->text == "loan";
}

// Puts `assert writable b; b` for each `unsafe loan b` under `n`, and lists
// where they stood.
void replaceLoans(NodePtr &n, std::vector<syntax::SourceLoc> &loans) {
  for (NodePtr &k : n->kids)
    if (k)
      replaceLoans(k, loans);
  if (!isLoan(*n))
    return;
  syntax::SourceLoc at = n->loc;
  loans.push_back(at);
  NodePtr b = std::move(n->kids[2]);
  NodePtr asked = syntax::makeNode(NodeKind::Apply, at);
  asked->add(syntax::makeNode(NodeKind::Name, at, "writable"));
  asked->add(syntax::clone(*b));
  NodePtr seq = syntax::makeNode(NodeKind::Sequence, at);
  seq->add(syntax::makeNode(NodeKind::Assert, at))->add(std::move(asked));
  seq->add(std::move(b));
  n = std::move(seq);
}

} // namespace

void warnNeedlessLoans(const Node &tree, const std::string &file,
                       std::string_view source, mlir::MLIRContext &ctx,
                       const irgen::Options &irgenOptions,
                       const verify::Options &verifyOptions) {
  // The functions that may do without theirs, by where they start.
  std::set<uint32_t> left;
  for (const NodePtr &item : tree.kids)
    if (functionAt(tree, item->loc.offset) == item.get() &&
        !syntax::allowsLint(*item, "needless_loan"))
      syntax::preorder(*item, [&](const Node &n) {
        if (isLoan(n))
          left.insert(item->loc.offset);
        return true;
      });
  auto startOf = [&](uint32_t at) {
    const Node *in = functionAt(tree, at);
    return in ? in->loc.offset : 0;
  };
  // Each round leaves out the functions that need theirs.
  mlir::OwningOpRef<mlir::ModuleOp> module;
  std::vector<syntax::SourceLoc> loans;
  Asserted asserted;
  while (!left.empty() && !module) {
    NodePtr without = syntax::clone(tree);
    loans.clear();
    asserted.clear();
    for (size_t i = 0; i < tree.kids.size(); ++i)
      if (functionAt(tree, tree.kids[i]->loc.offset) == tree.kids[i].get() &&
          left.contains(tree.kids[i]->loc.offset))
        replaceLoans(without->kids[i], loans);
    irgen::Options options = irgenOptions;
    options.explainLine = 0;
    options.explanations = nullptr;
    options.resolvedEmbeds = nullptr;
    options.relied = nullptr;
    options.asserted = &asserted;
    syntax::Diagnostics diags;
    module = irgen::generate(*without, file, ctx, diags, options);
    size_t before = left.size();
    if (diags.hasErrors()) {
      module = nullptr;
      for (const syntax::Diagnostic &d : diags.errors())
        left.erase(startOf(d.loc.offset));
    } else {
      // What a loan is of may be someone else's.
      for (const syntax::SourceLoc &at : loans)
        if (auto a = asserted.find(at.offset);
            a == asserted.end() || !a->second.fresh)
          left.erase(startOf(at.offset));
      if (left.size() != before)
        module = nullptr;
    }
    if (!module && left.size() == before)
      return;
  }
  if (left.empty())
    return;

  verify::Options options = verifyOptions;
  options.only.clear();
  options.coreFile.clear();
  options.goalsDir.clear();
  options.manifestsDir.clear();
  options.checkVacuity = false;
  for (uint32_t at : left)
    options.only.push_back(functionAt(tree, at)->text);
  if (mlir::failed(verify::resolveOverloads(*module, options)))
    return;
  // A goal that is not proved keeps the loans of the function it is in.
  verify::Stats stats;
  for (const verify::Outcome &o :
       verify::verifyModule(*module, options, &stats)) {
    if (o.status == verify::Status::Proved)
      continue;
    // file:line:col
    unsigned line = 0;
    llvm::StringRef(o.where).rsplit(':').first.rsplit(':').second.getAsInteger(
        10, line);
    const Node *in = nullptr;
    for (const NodePtr &item : tree.kids)
      if (functionAt(tree, item->loc.offset) == item.get() &&
          item->loc.line <= line && (!in || in->loc.offset <= item->loc.offset))
        in = item.get();
    if (in)
      left.erase(in->loc.offset);
  }
  std::sort(loans.begin(), loans.end(),
            [](const auto &a, const auto &b) { return a.offset < b.offset; });
  for (const syntax::SourceLoc &at : loans) {
    if (!left.contains(startOf(at.offset)))
      continue;
    const irgen::Options::Asserted &a = asserted.at(at.offset);
    std::string b = a.name.empty() ? "the buffer" : cat("'", a.name, "'");
    syntax::Lint l;
    l.name = "needless_loan";
    l.loc = at;
    l.message = cat("'", functionAt(tree, at.offset)->text,
                    "' proves without this 'unsafe loan', since nothing else "
                    "may hold ",
                    b, " here; use ", b, " itself");
    if (!a.needless)
      l.message +=
          cat(", after 'assert writable ", a.name.empty() ? "b" : a.name, "'");
    syntax::printLint(std::cerr, l, file, source);
  }
}

void warnHazards(mlir::ModuleOp module, const std::string &file,
                 std::string_view source) {
  // One view may stand in several instances of a generic function.
  std::map<std::pair<unsigned, unsigned>, bool> found;
  module.walk([&](ViewOp v) {
    auto asks = v->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.asks");
    if (!asks || v->hasAttr("pia.accepted"))
      return;
    auto at = v.getLoc()->findInstanceOf<mlir::FileLineColLoc>();
    if (at && at.getFilename().getValue() == file)
      found[{at.getLine(), at.getColumn()}] |= asks[1] > 1;
  });
  for (const auto &[at, aligned] : found) {
    syntax::Lint l;
    l.name = "unsafe_hazard";
    l.loc.line = at.first;
    l.loc.column = at.second;
    size_t offset = 0;
    for (unsigned line = 1; line < at.first; ++line)
      offset = source.find('\n', offset) + 1;
    l.loc.offset = static_cast<uint32_t>(offset + at.second - 1);
    l.message = cat(
        "nothing says that this memory is there",
        aligned ? ", that its address is aligned" : "",
        " or that it is lent to this function; say so with 'unsafe lent at n' "
        "in a 'requires', or in an 'assume' before the view, or accept it with "
        "'@allow(unsafe_hazard)' in front of the view");
    syntax::printLint(std::cerr, l, file, source);
  }
}

} // namespace pia::piac
