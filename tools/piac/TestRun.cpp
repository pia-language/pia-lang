// The run stage of `piac --test` (ADR 0093). See TestRun.h.

#include "TestRun.h"

#include <optional>

#include "support/Cat.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/FormatVariadic.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/Process.h"
#include "llvm/Support/Program.h"

namespace pia::testmode {
namespace {

// A flag's effect on the options, given the text after its `=` if any.
using Setter = void (*)(RunOptions &, llvm::StringRef);

// The test flags: a bare flag by its name, and a flag with a value by its
// prefix up to the `=`.
const llvm::StringMap<Setter> &flags() {
  static const llvm::StringMap<Setter> table = {
      {"--test", [](RunOptions &o, llvm::StringRef) { o.enabled = true; }},
      {"--run-proved",
       [](RunOptions &o, llvm::StringRef) { o.runProved = true; }},
      {"--dump-cases",
       [](RunOptions &o, llvm::StringRef) { o.dumpCases = true; }},
      {"--harness=",
       [](RunOptions &o, llvm::StringRef v) { o.harnessPath = v.str(); }},
      {"--test-object=",
       [](RunOptions &o, llvm::StringRef v) { o.objectPath = v.str(); }},
      {"--test-link=",
       [](RunOptions &o, llvm::StringRef v) { o.links.push_back(v.str()); }},
  };
  return table;
}

// Removes the directory it holds when it goes out of scope.
class ScratchDir {
public:
  ~ScratchDir() {
    if (!path.empty())
      llvm::sys::fs::remove_directories(path);
  }
  llvm::SmallString<128> path;
};

bool writeFile(llvm::StringRef path, llvm::StringRef text,
               llvm::raw_ostream &err) {
  std::error_code ec;
  llvm::raw_fd_ostream os(path, ec, llvm::sys::fs::OF_None);
  if (!ec)
    os << text;
  if (ec || os.has_error()) {
    err << "piac: cannot write " << path << "\n";
    return false;
  }
  return true;
}

std::string where(llvm::StringRef file, const RunCase &c) {
  return llvm::formatv("{0}:{1}:{2}: ", file, c.loc.line, c.loc.column);
}

// `case 3: 'f' (u16)`: the case, and its overload when f has several.
std::string named(const RunCase &c) {
  std::string s =
      llvm::formatv("{0} {1}: '{2}'", c.label(), c.number, c.function);
  if (!c.overload.empty())
    s += llvm::formatv(" ({0})", c.overload).str();
  // A sampled row says how to draw it again (ADR 0093, section 4).
  if (!c.seed.empty())
    s += llvm::formatv(" (sampled, seed {0})", c.seed).str();
  return s;
}

// Builds the harness from `source`, the test object and the links with
// $CC, runs it and returns what it printed, or nothing when it did not
// build.
std::optional<std::string> buildAndRun(llvm::StringRef dir,
                                       llvm::StringRef source,
                                       const RunOptions &options,
                                       llvm::StringRef object,
                                       llvm::raw_ostream &err) {
  llvm::SmallString<128> src(dir), exe(dir), log(dir);
  llvm::sys::path::append(src, "harness.c");
  llvm::sys::path::append(exe, "harness");
  llvm::sys::path::append(log, "harness.out");
  if (!writeFile(src, source, err))
    return std::nullopt;
  std::string ccName = "cc";
  if (std::optional<std::string> env = llvm::sys::Process::GetEnv("CC"))
    if (!env->empty())
      ccName = *env;
  llvm::ErrorOr<std::string> cc = llvm::sys::findProgramByName(ccName);
  if (!cc) {
    err << "piac: error: cannot find the C compiler '" << ccName
        << "' to build the test harness; set $CC\n";
    return std::nullopt;
  }
  std::vector<llvm::StringRef> args = {*cc, "-o", exe, src, object};
  for (const std::string &l : options.links)
    args.push_back(l);
  if (llvm::sys::ExecuteAndWait(*cc, args) != 0) {
    err << "piac: error: the test harness did not build:";
    for (llvm::StringRef a : args)
      err << " " << a;
    err << "\n";
    return std::nullopt;
  }
  // Its exit status says whether a case failed, which the report says
  // case by case, so only its output matters here.
  std::optional<llvm::StringRef> redirects[] = {std::nullopt, log.str(),
                                                std::nullopt};
  llvm::sys::ExecuteAndWait(exe.str(), {exe.str()}, std::nullopt, redirects);
  llvm::ErrorOr<std::unique_ptr<llvm::MemoryBuffer>> printed =
      llvm::MemoryBuffer::getFile(log);
  return printed ? (*printed)->getBuffer().str() : std::string();
}

// What a law_run's probes returned: `Stack.depth Stack.empty returned 0,
// ...`, with a bool probe's 0 or 1 as false or true.
std::string returned(const RunCase &c) {
  llvm::SmallVector<llvm::StringRef> parts;
  llvm::StringRef(c.observed).split(parts, ',');
  std::string out;
  for (size_t j = 0; j < c.probes.size(); ++j) {
    std::string v = j < parts.size() ? parts[j].str() : "?";
    if (c.probes[j].type.isBool)
      v = v == "0" ? "false" : "true";
    out += (j ? ", " : "") + c.probes[j].text +
           (c.probes[j].type.isBool ? " is " : " returned ") + v;
  }
  return out;
}

// What a check that decided nothing ran into, `what` being checked.
std::string undecidedBecause(llvm::StringRef verdict, llvm::StringRef what) {
  if (verdict.ends_with("overflow"))
    return cat("checking ", what.str(), " overflowed 128 bits");
  if (verdict.ends_with("undefined"))
    return cat("checking ", what.str(),
               " divided by zero, read out of bounds or called a function "
               "outside its requires");
  if (verdict.ends_with("unfinished"))
    return cat("checking ", what.str(), " took too many steps");
  return cat("no clause of ", what.str(), " was checked");
}

bool passed(const RunCase &c) {
  return llvm::StringRef(c.verdict).starts_with("pass");
}

// One law_run's line: whether the instance held of the foreign model.
void reportLaw(const RunCase &c, const std::string &here, const std::string &at,
               llvm::raw_ostream &out) {
  std::string model = cat("the foreign model '", c.model, "'");
  if (passed(c)) {
    out << here << "passed: " << named(c) << " holds of " << model
        << " at run time [";
    if (!c.params.empty())
      out << at << (c.probes.empty() ? "" : ": ");
    out << returned(c);
    if (!c.partial.empty())
      out << "; a clause of the law is not checked: " << c.partial;
    out << "]\n";
    return;
  }
  if (c.verdict != "fail") {
    out << here << "skipped: " << named(c)
        << (c.params.empty() ? "" : cat(" at ", at)) << ": " << returned(c)
        << ", and " << undecidedBecause(c.verdict, "the law")
        << ", so it decides nothing\n";
    return;
  }
  out << here << "failed: " << named(c) << " does not hold of " << model;
  if (!c.params.empty())
    out << " at " << at;
  out << ": " << returned(c) << "\n";
}

// Prints one line per case and the summary. Returns whether a case failed.
bool report(const std::vector<RunCase> &cases, llvm::StringRef file,
            llvm::raw_ostream &out) {
  size_t held = 0, failed = 0, undecided = 0;
  for (const RunCase &c : cases) {
    std::string at = describe(c);
    std::string here = where(file, c);
    if (!c.unrunnable.empty()) {
      ++undecided;
      out << here << "skipped: " << named(c)
          << " cannot be checked at run time: " << c.unrunnable << "\n";
      continue;
    }
    if (c.verdict.empty()) {
      ++failed;
      out << here << "failed: " << named(c) << " did not return at " << at
          << ": the run stopped before it\n";
      continue;
    }
    if (c.law()) {
      if (passed(c))
        ++held;
      else if (c.verdict != "fail")
        ++undecided;
      else
        ++failed;
      reportLaw(c, here, at, out);
      continue;
    }
    if (passed(c)) {
      ++held;
      out << here << "passed: " << named(c)
          << (c.kind == "example" ? " returns what it expects"
                                  : " meets its ensures")
          << " at run time [returned " << c.observed << " at " << at;
      if (!c.partial.empty())
        out << "; a clause of its ensures is not checked: " << c.partial;
      if (c.verdict != "pass")
        out << "; " << undecidedBecause(c.verdict, "a clause of its ensures")
            << ", so it is not checked";
      out << "]\n";
      continue;
    }
    if (c.verdict != "fail") {
      ++undecided;
      out << here << "skipped: " << named(c) << " returned " << c.observed
          << " at " << at << ", and "
          << undecidedBecause(c.verdict, "its ensures")
          << ", so it decides nothing\n";
      continue;
    }
    ++failed;
    out << here << "failed: " << named(c) << " returned " << c.observed
        << " at " << at;
    if (c.kind == "example")
      out << ", where it expects " << c.expected << "\n";
    else
      out << ", which breaks its ensures\n";
  }
  out << llvm::formatv("{0} run cases: {1} passed, {2} failed, {3} not "
                       "decided\n",
                       cases.size(), held, failed, undecided);
  return failed > 0;
}

} // namespace

bool parseFlag(llvm::StringRef arg, RunOptions &options) {
  auto [name, value] = arg.split('=');
  bool hasValue = name.size() < arg.size();
  auto setter = flags().find(hasValue ? arg.take_front(name.size() + 1) : arg);
  if (setter == flags().end())
    return false;
  setter->second(options, value);
  return true;
}

int run(std::vector<RunCase> &cases, const RunOptions &options,
        llvm::StringRef file, const CompileObject &compile,
        llvm::raw_ostream &out, llvm::raw_ostream &err) {
  if (options.dumpCases)
    for (const RunCase &c : cases) {
      out << where(file, c) << c.label() << " " << c.number << " of '"
          << c.function << "'";
      if (!c.overload.empty())
        out << " (" << c.overload << ")";
      out << ": run at " << describe(c);
      if (c.law())
        out << ": " << c.instance;
      out << "\n";
    }
  bool runnable = false;
  for (const RunCase &c : cases)
    runnable |= c.unrunnable.empty();

  // With --harness, the harness and the object are only written, for a
  // build system to link and run (the pia_test rule).
  if (!options.harnessPath.empty()) {
    if (runnable && options.objectPath.empty()) {
      err << "piac: error: --harness needs --test-object=<out.o>, the "
             "file's object that the harness calls\n";
      return 2;
    }
    if (!options.objectPath.empty())
      if (int rc = compile(options.objectPath))
        return rc;
    // Written after the object: codegen says which cases it cannot check.
    // The harness has no word for those, so the build's log does.
    for (const RunCase &c : cases)
      if (!c.unrunnable.empty())
        out << where(file, c) << "skipped: " << named(c)
            << " cannot be checked at run time: " << c.unrunnable << "\n";
      else if (!c.partial.empty())
        out << where(file, c) << "note: a clause of " << named(c)
            << " is not checked at run time: " << c.partial << "\n";
    return writeFile(options.harnessPath, harness(cases), err) ? 0 : 2;
  }

  std::string printed;
  if (runnable) {
    ScratchDir dir;
    if (llvm::sys::fs::createUniqueDirectory("piac-test", dir.path)) {
      err << "piac: cannot make a directory for the test harness\n";
      return 2;
    }
    llvm::SmallString<128> object(dir.path);
    llvm::sys::path::append(object, "test.o");
    if (int rc = compile(object.str().str()))
      return rc;
    std::optional<std::string> output =
        buildAndRun(dir.path, harness(cases), options, object, err);
    if (!output)
      return 1;
    printed = std::move(*output);
  }
  readVerdicts(cases, printed);
  return report(cases, file, out) ? 1 : 0;
}

} // namespace pia::testmode
