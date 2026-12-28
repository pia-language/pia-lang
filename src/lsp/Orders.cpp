// The search of every order for pia-lsp (#81), by running piac: it compiles
// the document for the search, and searches. A program of its own can be
// stopped when the document changes, and cannot take the server down.

#include <chrono>
#include <csignal>
#include <cstdlib>
#include <optional>
#include <sstream>
#include <thread>

#include "lsp/Proofs.h"
#include "support/Cat.h"
#include "syntax/Interfaces.h"
#include "syntax/Lexer.h"
#include "syntax/Parser.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/Program.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::lsp {

namespace {

bool isAnyOrder(const syntax::Node &item) {
  if (item.kind != syntax::NodeKind::LetItem || item.kids.size() < 2)
    return false;
  for (const syntax::NodePtr &attrs : item.kids[1]->kids)
    if (attrs->kind == syntax::NodeKind::Attrs)
      return llvm::any_of(attrs->kids, [](const syntax::NodePtr &a) {
        return a->kind == syntax::NodeKind::Attribute && a->text == "anyorder";
      });
  return false;
}

// Each `@anyorder` function of `source`, in its order, placed at its name.
std::vector<std::pair<std::string, Order>> anyOrder(std::string_view source,
                                                    bool literate) {
  std::vector<std::pair<std::string, Order>> found;
  syntax::Diagnostics diags;
  syntax::NodePtr tree = syntax::parseProgram(source, diags, literate);
  if (diags.hasErrors())
    return found;
  llvm::SmallVector<llvm::StringRef> lines;
  llvm::StringRef(source.data(), source.size()).split(lines, '\n');
  for (const syntax::NodePtr &item : tree->kids) {
    if (!isAnyOrder(*item))
      continue;
    Order o;
    o.line = item->loc.line;
    o.column = item->loc.column;
    if (o.line >= 1 && o.line <= lines.size())
      if (size_t at = lines[o.line - 1].find(item->text, o.column);
          at != llvm::StringRef::npos)
        o.column = static_cast<uint32_t>(at) + 1;
    found.emplace_back(item->text, std::move(o));
  }
  return found;
}

// Runs `args` with its output in `printed`. Returns its exit status, or
// nothing once `stopped` says so.
std::optional<int> run(const std::vector<std::string> &args,
                       const std::string &printed,
                       const std::function<bool()> &stopped) {
  std::vector<llvm::StringRef> refs(args.begin(), args.end());
  std::optional<llvm::StringRef> redirects[] = {
      llvm::StringRef(""), llvm::StringRef(printed), llvm::StringRef(printed)};
  bool failed = false;
  llvm::sys::ProcessInfo child = llvm::sys::ExecuteNoWait(
      args[0], refs, std::nullopt, redirects, 0, nullptr, &failed);
  if (failed || child.Pid == llvm::sys::ProcessInfo::InvalidPid)
    return -1;
  for (;;) {
    llvm::sys::ProcessInfo now =
        llvm::sys::Wait(child, 0, nullptr, nullptr, /*Polling=*/true);
    if (now.Pid == child.Pid)
      return now.ReturnCode;
    if (stopped()) {
      ::kill(child.Pid, SIGKILL);
      llvm::sys::Wait(child, std::nullopt);
      return std::nullopt;
    }
    std::this_thread::sleep_for(std::chrono::milliseconds(20));
  }
}

std::string contents(const std::string &file) {
  auto buffer = llvm::MemoryBuffer::getFile(file);
  return buffer ? (*buffer)->getBuffer().str() : std::string();
}

} // namespace

std::vector<Order> readOrders(const std::string &printed,
                              std::string_view source,
                              const std::string &file) {
  std::vector<std::pair<std::string, Order>> all =
      anyOrder(source, syntax::isLiterateFileName(file));
  Order *last = nullptr;
  std::istringstream lines(printed);
  for (std::string line; std::getline(lines, line);) {
    llvm::StringRef rest = line;
    for (auto &[name, o] : all) {
      if (!rest.consume_front(cat("'", name, "' ")))
        continue;
      last = &o;
      o.status = rest.starts_with("failed: ")   ? Order::Status::Failed
                 : rest.starts_with("is true ") ? Order::Status::Holds
                                                : Order::Status::Unknown;
      break;
    }
    if (!last)
      continue;
    // `  thread 1  dir/f.pia:9  reads 0`, whose place is empty for code with
    // no line.
    std::string text = rest.str();
    llvm::StringRef step = rest;
    if (step.consume_front("  thread ")) {
      auto [thread, more] = step.split("  ");
      if (llvm::StringRef here = more; here.consume_front(cat(file, ":"))) {
        auto [number, what] = here.split("  ");
        Order::Step s;
        if (!number.getAsInteger(10, s.line)) {
          s.what = cat("thread ", thread.str(), " ", what.str());
          text = cat("  thread ", thread.str(), "  line ", number.str(), "  ",
                     what.str());
          last->steps.push_back(std::move(s));
        }
      }
    }
    last->message += cat(last->message.empty() ? "" : "\n", text);
  }
  std::vector<Order> found;
  for (auto &[name, o] : all)
    if (!o.message.empty())
      found.push_back(std::move(o));
  return found;
}

std::vector<Order> checkOrders(std::string_view source, const std::string &path,
                               const std::string &piac,
                               const std::vector<std::string> &ifacePaths,
                               const std::function<bool()> &stopped) {
  std::vector<std::pair<std::string, Order>> all =
      anyOrder(source, syntax::isLiterateFileName(path));
  if (all.empty())
    return {};
  llvm::SmallString<128> dir;
  if (llvm::sys::fs::createUniqueDirectory("pia-lsp", dir))
    return {};
  auto in = [&](llvm::StringRef name) {
    llvm::SmallString<128> p = dir;
    llvm::sys::path::append(p, name);
    return p.str().str();
  };
  // The document as it is on disk is compiled there, so that it finds what
  // it embeds; one that is not saved is compiled as a copy.
  std::string file = path;
  if (contents(path) != source) {
    file = in(llvm::sys::path::filename(path));
    std::error_code error;
    llvm::raw_fd_ostream(file, error)
        << llvm::StringRef(source.data(), source.size());
  }
  const std::string bitcode = in("orders.bc");
  // One for each program, since a second one would write over the first's.
  std::string printed = in("compiled");

  std::vector<std::string> args{piac, "--test", "--anyorder=" + bitcode};
  for (const std::string &p : ifacePaths)
    args.push_back("--iface-path=" + p);
  args.push_back(file);
  std::string missing; // the modules whose code is not there
  std::optional<int> status = run(args, printed, stopped);
  if (status == 0) {
    syntax::Diagnostics diags;
    syntax::NodePtr tree =
        syntax::parseProgram(source, diags, syntax::isLiterateFileName(path));
    std::vector<syntax::InterfaceArtifact> imported;
    syntax::resolveImports(*tree, ifacePaths, diags, &imported);
    args = {piac, "--every-order", bitcode};
    for (const syntax::InterfaceArtifact &a : imported)
      if (syntax::importedBitcode({a}, ifacePaths).empty())
        missing += cat(missing.empty() ? "" : ", ", a.module);
    for (std::string &m : syntax::importedBitcode(imported, ifacePaths))
      args.push_back(std::move(m));
    printed = in("searched");
    status = run(args, printed, stopped);
  }
  std::vector<Order> found;
  if (status) {
    std::string said = contents(printed);
    found = readOrders(said, source, file);
    // Then piac could not compile or link it, and says why at the end.
    if (found.empty()) {
      llvm::StringRef why = llvm::StringRef(said).rtrim();
      for (auto &[name, o] : all) {
        o.message =
            cat("not run in every order: ",
                missing.empty()
                    ? why.substr(why.rfind('\n') + 1).str()
                    : cat("no bitcode lies beside the interface of ", missing));
        found.push_back(std::move(o));
      }
    }
  }
  llvm::sys::fs::remove_directories(dir);
  return found;
}

std::string installedPiac() {
  static int marker;
  llvm::SmallString<256> piac(
      llvm::sys::fs::getMainExecutable(nullptr, &marker));
  llvm::sys::path::remove_filename(piac);
  llvm::sys::path::append(piac, "piac");
  return llvm::sys::fs::can_execute(piac) ? piac.str().str() : std::string();
}

} // namespace pia::lsp
