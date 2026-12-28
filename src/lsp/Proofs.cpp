#include "lsp/Proofs.h"

#include <algorithm>
#include <cstdlib>
#include <set>

#include "irgen/IRGen.h"
#include "irgen/Suspends.h"
#include "meta/Expand.h"
#include "mlir/IR/MLIRContext.h"
#include "sema/State.h"
#include "syntax/Init.h"
#include "syntax/Interfaces.h"
#include "syntax/Lexer.h"
#include "syntax/Parser.h"
#include "verify/Verifier.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/Path.h"

namespace pia::lsp {

namespace {

// Line and column from the end of "file:line:col".
void parseWhere(const std::string &where, uint32_t &line, uint32_t &column) {
  size_t c = where.rfind(':');
  if (c == std::string::npos || c == 0)
    return;
  size_t l = where.rfind(':', c - 1);
  if (l == std::string::npos)
    return;
  line =
      static_cast<uint32_t>(std::strtoul(where.c_str() + l + 1, nullptr, 10));
  column =
      static_cast<uint32_t>(std::strtoul(where.c_str() + c + 1, nullptr, 10));
}

} // namespace

ProofReport checkProofs(std::string_view source, const std::string &path,
                        unsigned timeoutMs,
                        const std::vector<std::string> &ifacePaths) {
  ProofReport report;
  syntax::Diagnostics diags;
  syntax::NodePtr tree =
      syntax::parseProgram(source, diags, syntax::isLiterateFileName(path));
  if (diags.hasErrors())
    return report; // the front end reports these

  auto failed = [&] {
    for (const syntax::Diagnostic &d : diags.errors())
      report.errors.push_back({d.loc.line, d.loc.column, d.message});
    return diags.hasErrors();
  };

  // From here on the steps are piac's, in its order. An ordinary build has no
  // `@test` items (ADR 0056).
  std::erase_if(tree->kids, [](const syntax::NodePtr &item) {
    return item->kind == syntax::NodeKind::FileAttr && item->text == "test";
  });
  // The program's own statics (ADR 0120), before its imports add names with
  // dots, and its module's init, from a copy with its imports.
  std::set<std::string> statics;
  for (const syntax::NodePtr &k : tree->kids)
    if (k->kind == syntax::NodeKind::LetItem && k->flags.empty() &&
        k->text.find('.') != std::string::npos)
      statics.insert(k->text);
  std::vector<syntax::InterfaceArtifact> imported;
  syntax::NodePtr copy = syntax::clone(*tree);
  syntax::resolveImports(*copy, ifacePaths, diags, &imported);
  if (failed())
    return report;
  syntax::ModuleInit init = syntax::moduleInit(*copy, imported, diags);
  if (!diags.hasErrors())
    syntax::resolveImports(*tree, ifacePaths, diags);

  // Proofs are about the code after its metaprograms run (docs/meta.md).
  if (!diags.hasErrors())
    meta::expand(*tree, diags);
  if (!diags.hasErrors())
    syntax::inheritInterfaceContracts(*tree, diags);
  if (failed())
    return report;
  irgen::runMain(*tree);
  irgen::reportMain(*tree);

  sema::ModuleState state;
  if (!statics.empty() || init.has || !init.imported.empty() ||
      std::any_of(tree->kids.begin(), tree->kids.end(),
                  [](const syntax::NodePtr &k) {
                    return sema::isStateItem(*k) || sema::isImportedStatic(*k);
                  })) {
    std::vector<std::pair<syntax::SourceLoc, std::string>> errors;
    state = sema::moduleState(*tree, statics, &init, errors);
    for (auto &[at, message] : errors)
      diags.error(at, message);
    if (failed())
      return report;
  }

  mlir::MLIRContext ctx;
  ctx.disableMultithreading();
  irgen::Options toIr;
  toIr.source = source;
  toIr.moduleState = &state;
  irgen::Options::StaticFootprints footprints;
  if (!state.families.empty()) {
    irgen::findFootprints(*tree, path, ctx, toIr, state, footprints);
    toIr.footprints = &footprints;
  }
  mlir::OwningOpRef<mlir::ModuleOp> module =
      irgen::generate(*tree, path, ctx, diags, toIr);
  failed();
  if (!module) {
    if (report.errors.empty())
      report.errors.push_back(
          {1, 1, "internal error: the generated IR does not verify"});
    return report;
  }

  verify::Options options;
  options.timeoutMs = timeoutMs;
  for (const verify::Outcome &o : verify::verifyModule(*module, options)) {
    Goal g;
    switch (o.status) {
    case verify::Status::Proved:
      g.status = Goal::Status::Proved;
      break;
    case verify::Status::Failed:
      g.status = Goal::Status::Failed;
      break;
    case verify::Status::Skipped:
      g.status = Goal::Status::Skipped;
      break;
    }
    parseWhere(o.where, g.line, g.column);
    g.kind = contract::stringifyObligationKind(o.kind).str();
    g.claim = o.claim;
    g.method = o.method;
    for (const verify::ModelValue &v : o.counterexample)
      g.counterexample.emplace_back(v.name, v.value);
    g.folded = o.folded;
    report.goals.push_back(std::move(g));
  }
  return report;
}

std::vector<std::string> installedLibrary() {
  static int marker;
  llvm::SmallString<256> dir(
      llvm::sys::fs::getMainExecutable(nullptr, &marker));
  std::vector<std::string> found;
  for (int up = 0; up < 2; ++up) {
    llvm::sys::path::remove_filename(dir);
    llvm::SmallString<256> library = dir;
    llvm::sys::path::append(library, "lib", "pia");
    if (!dir.empty() && llvm::sys::fs::is_directory(library))
      found.push_back(library.str().str());
  }
  return found;
}

} // namespace pia::lsp
