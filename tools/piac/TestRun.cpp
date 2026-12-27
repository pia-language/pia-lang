// The run stage of `piac --test` (ADR 0093). See TestRun.h.

#include "TestRun.h"

#include <optional>

#include "CaseFile.h"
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
      {"--runs=",
       [](RunOptions &o, llvm::StringRef v) {
         if (v.getAsInteger(10, o.runs) || o.runs == 0)
           o.badFlag = "--runs needs a number of runs, at least 1";
       }},
      {"--shrink-budget=",
       [](RunOptions &o, llvm::StringRef v) {
         if (v.getAsInteger(10, o.shrinkBudget))
           o.badFlag = "--shrink-budget needs a number of replays, or 0 to "
                       "report the first failing row as it was drawn";
       }},
      {"--cases=",
       [](RunOptions &o, llvm::StringRef v) {
         o.casesDir = v.rtrim('/').str();
         if (o.casesDir.empty())
           o.badFlag = "--cases needs the directory of the case files";
       }},
      {"--harness=",
       [](RunOptions &o, llvm::StringRef v) { o.harnessPath = v.str(); }},
      {"--test-object=",
       [](RunOptions &o, llvm::StringRef v) { o.objectPath = v.str(); }},
      {"--evidence=",
       [](RunOptions &o, llvm::StringRef v) {
         o.evidencePath = v.str();
         if (v.empty())
           o.badFlag = "--evidence needs a file";
       }},
      {"--test-link=",
       [](RunOptions &o, llvm::StringRef v) { o.links.push_back(v.str()); }},
      {"--anyorder=",
       [](RunOptions &o, llvm::StringRef v) {
         o.anyOrderPath = v.str();
         if (v.empty())
           o.badFlag = "--anyorder needs a file to write the bitcode to";
       }},
      {"--max-orders=",
       [](RunOptions &o, llvm::StringRef v) {
         if (v.getAsInteger(10, o.maxOrders) || o.maxOrders == 0)
           o.badFlag = "--max-orders needs a number of orders, at least 1";
       }},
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
  // A row's place is its line of the case file.
  if (c.loc.origin)
    if (const syntax::SourceOrigin *o = syntax::sourceOrigin(c.loc.origin))
      return cat(o->file, ":", o->line, ":", o->column, ": ");
  return llvm::formatv("{0}:{1}:{2}: ", file, c.loc.line, c.loc.column);
}

// `case 3: 'f' (u16)`: the case, and its overload when f has several.
std::string named(const RunCase &c) {
  std::string what = c.property.walk ? "the walk '" : "the property '";
  if (c.isRow())
    return cat(c.label(), " ", c.number, " of ", what, c.function, "'");
  if (c.isProperty())
    return cat(what, c.function, "'");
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

std::string count(unsigned long long n, const char *what) {
  return cat(n, " ", what, n == 1 ? "" : "s");
}

// `lo = 3, hi = 5`, from the harness's tab-separated values.
std::string row(const RunCase &c) {
  std::string s;
  for (char ch : c.observed)
    s += ch == '\t' ? std::string(", ") : std::string(1, ch);
  return s.empty() ? "no inputs" : s;
}

// What a report counts a line as.
enum class Tally { Held, Failed, Undecided, Unproved };

// One property's line, and the lint on a requires that refuses most rows.
Tally reportProperty(const RunCase &c, const std::string &here,
                     llvm::raw_ostream &out) {
  const Property &p = c.property;
  if (!p.run) {
    out << here << "proved: " << named(c)
        << (c.isRow() ? " holds, so it is not run\n"
                      : " holds for every input, so it is not run\n");
    return Tally::Held;
  }
  bool unproved = p.proof == Proof::Unproved;
  unsigned long long ran = p.held + p.undecided;
  std::string counts =
      cat(count(p.discarded, "row"), " discarded, seed ", p.seed);
  if (p.seeded)
    counts += cat(", ", count(p.seeded, "row"), " made from the solver's");
  if (p.fellBack)
    counts += cat(", a type's witness used in ", count(p.fellBack, "run"));
  if (c.verdict == "fail" || c.verdict == "stopped") {
    out << here << "failed: " << named(c)
        << (c.verdict == "fail" ? " does not hold at "
                                : " stopped the program at ")
        << row(c);
    if (!c.isRow()) {
      out << " [run " << ran + 1 << "; " << counts;
      if (p.replays)
        out << "; made smaller in " << count(p.replays, "replay");
      out << "]";
    }
    out << "\n";
    // One line to paste into the REPL.
    if (std::optional<std::string> call = callToPaste(c))
      out << "  call: " << *call << "\n";
    return Tally::Failed;
  }
  if (c.isRow()) {
    if (p.held)
      out << here << (unproved ? "unproved" : "passed") << ": " << named(c)
          << " held\n";
    else if (p.undecided)
      out << here << "skipped: " << named(c) << " was not decided, since "
          << undecidedBecause(c.verdict, "its ensures") << "\n";
    else
      out << here << "skipped: " << named(c)
          << " does not meet its requires, so it checks nothing\n";
    return !p.held    ? Tally::Undecided
           : unproved ? Tally::Unproved
                      : Tally::Held;
  }
  bool some = p.held > 0;
  out << here
      << (unproved ? "unproved"
          : some   ? "passed"
                   : "skipped")
      << ": " << named(c);
  if (some)
    out << " held in " << count(p.held, "run");
  else if (p.undecided)
    out << " was not decided in " << count(p.undecided, "run") << ", since "
        << undecidedBecause(c.verdict, "its ensures");
  else
    out << " was not run: no row met its requires";
  out << " [" << counts;
  if (some && p.undecided)
    out << "; " << count(p.undecided, "run") << " decided nothing";
  if (!c.partial.empty())
    out << "; a clause of its ensures is not checked: " << c.partial;
  if (unproved)
    out << "; the runs are evidence, and it is still not proved";
  else if (!p.restsOn.empty())
    out << "; its proof rests on " << p.restsOn;
  out << "]\n";
  // An operation no walk called was not checked at all.
  if (p.walk)
    for (size_t i = 0; i < p.operations.size(); ++i)
      if (!(p.called >> i & 1))
        out << here << "warning: " << named(c) << " never made the call '"
            << p.operations[i]
            << "': its requires never held, or it always returned Err "
               "[walk_misses]\n";
  // More than nine in ten rows refused.
  if (p.discarded > 9 * ran)
    out << here << "warning: the requires of '" << c.function << "' refuses "
        << p.discarded << " of the " << p.discarded + ran
        << " rows drawn; say the bound in a parameter's type, or give the "
           "parameter a generator that meets it with 'G.using' "
           "[discarding_property]\n";
  return unproved ? Tally::Unproved : some ? Tally::Held : Tally::Undecided;
}

// Prints one line per case and the summary. Returns whether a case failed.
bool report(const std::vector<RunCase> &cases, llvm::StringRef file,
            llvm::raw_ostream &out) {
  size_t held = 0, failed = 0, undecided = 0, unproved = 0;
  for (const RunCase &c : cases) {
    std::string at = describe(c);
    std::string here = where(file, c);
    if (!c.unrunnable.empty()) {
      ++undecided;
      out << here << "skipped: " << named(c)
          << " cannot be checked at run time: " << c.unrunnable << "\n";
      continue;
    }
    if (c.isProperty() && (!c.property.run || !c.verdict.empty())) {
      switch (reportProperty(c, here, out)) {
      case Tally::Held:
        ++held;
        break;
      case Tally::Failed:
        ++failed;
        break;
      case Tally::Undecided:
        ++undecided;
        break;
      case Tally::Unproved:
        ++unproved;
        break;
      }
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
                       "decided",
                       cases.size(), held, failed, undecided);
  if (unproved)
    out << ", " << unproved << " unproved";
  out << "\n";
  return failed > 0;
}

// Adds each failing row that is new to the file's case file, so that every
// later build checks it.
bool keepRows(const std::vector<RunCase> &cases, llvm::StringRef file,
              const RunOptions &options, llvm::raw_ostream &out,
              llvm::raw_ostream &err) {
  std::vector<std::string> calls;
  for (const RunCase &c : cases) {
    bool drawn = c.isProperty() ? !c.isRow() : !c.seed.empty() && !c.law();
    if (drawn && (c.verdict == "fail" || c.verdict == "stopped"))
      if (std::optional<std::string> call = failingCall(c))
        calls.push_back(std::move(*call));
  }
  if (calls.empty())
    return true;
  std::string path = caseFilePath(options.casesDir, file.str());
  std::string text;
  if (llvm::sys::fs::exists(path)) {
    llvm::ErrorOr<std::unique_ptr<llvm::MemoryBuffer>> had =
        llvm::MemoryBuffer::getFile(path);
    // Never written over when it cannot be read.
    if (!had) {
      err << "piac: cannot read " << path << "\n";
      return false;
    }
    text = (*had)->getBuffer().str();
  }
  size_t added = appendRows(text, file.str(), calls);
  if (!added)
    return true;
  if (llvm::sys::fs::create_directories(options.casesDir)) {
    err << "piac: cannot make the directory " << options.casesDir << "\n";
    return false;
  }
  if (!writeFile(path, text, err))
    return false;
  out << "wrote " << count(added, "row") << " to " << path << "\n";
  return true;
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
      out << where(file, c) << c.label();
      if (!c.isProperty())
        out << " " << c.number << " of";
      out << " '" << c.function << "'";
      if (c.isProperty()) {
        out << ": " << (c.property.runs ? c.property.runs : options.runs)
            << " runs, sizes 0 to " << c.property.maxSize << ", seed "
            << c.property.seed << "\n";
        continue;
      }
      if (!c.overload.empty())
        out << " (" << c.overload << ")";
      out << ": run at " << describe(c);
      if (c.law())
        out << ": " << c.instance;
      out << "\n";
    }
  bool runnable = false;
  for (const RunCase &c : cases)
    runnable |= c.unrunnable.empty() && (!c.isProperty() || c.property.run);

  // With --harness, the harness and the object are only written, for a
  // build system to link and run (the pia_test rule).
  if (!options.harnessPath.empty()) {
    if (runnable && options.objectPath.empty()) {
      err << "piac: error: --harness needs --test-object=<out.o>, the "
             "file's object that the harness calls\n";
      return 2;
    }
    if (!options.evidencePath.empty()) {
      err << "piac: error: --evidence is what a run finds, and --harness "
             "runs nothing\n";
      return 2;
    }
    if (!options.objectPath.empty())
      if (int rc = compile(options.objectPath))
        return rc;
    // Written after the object: codegen says which cases it cannot check.
    // The harness has no word for those, so the build's log does.
    for (const RunCase &c : cases)
      if (c.isProperty() && !c.property.run)
        reportProperty(c, where(file, c), out);
      else if (!c.unrunnable.empty())
        out << where(file, c) << "skipped: " << named(c)
            << " cannot be checked at run time: " << c.unrunnable << "\n";
      else if (!c.partial.empty())
        out << where(file, c) << "note: a clause of " << named(c)
            << " is not checked at run time: " << c.partial << "\n";
    return writeFile(options.harnessPath,
                     harness(cases, options.runs, options.shrinkBudget), err)
               ? 0
               : 2;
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
    std::optional<std::string> output = buildAndRun(
        dir.path, harness(cases, options.runs, options.shrinkBudget), options,
        object, err);
    if (!output)
      return 1;
    printed = std::move(*output);
  }
  readVerdicts(cases, printed);
  bool bad = report(cases, file, out);
  if (!options.casesDir.empty() && !keepRows(cases, file, options, out, err))
    return 2;
  return bad ? 1 : 0;
}

} // namespace pia::testmode
