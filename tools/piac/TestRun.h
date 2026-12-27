// The run stage of `piac --test` (ADR 0093): its flags, and building,
// running and reporting the C harness that checks each run case. TestMode
// finds the cases and writes the harness; this compiles it with $CC, the
// test file's object and the --test-link files, runs it and reports each
// case. It needs LLVM's Support library, so it is apart from TestMode,
// which builds without LLVM.

#ifndef PIA_TOOLS_PIAC_TESTRUN_H
#define PIA_TOOLS_PIAC_TESTRUN_H

#include <functional>
#include <string>
#include <vector>

#include "TestMode.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::testmode {

struct RunOptions {
  bool enabled = false;           // --test
  bool runProved = false;         // --run-proved
  bool dumpCases = false;         // --dump-cases
  unsigned long long runs = 100;  // --runs=N, for each property
  unsigned long long shrinkBudget = 500; // --shrink-budget=N, replays
  std::string casesDir;                  // --cases=DIR, the case files
  std::string harnessPath;        // --harness=FILE
  std::string objectPath;         // --test-object=FILE
  std::vector<std::string> links; // --test-link=FILE...
  std::string evidencePath;       // --evidence=FILE, written by a run
  std::string anyOrderPath;       // --anyorder=FILE, the bitcode for the search
  unsigned long long maxOrders = 1'000'000; // --max-orders=N
  std::string badFlag;            // what is wrong with a flag's value
};

// Reads `arg` into `options` when it is one of the test flags. Returns
// whether it was.
bool parseFlag(llvm::StringRef arg, RunOptions &options);

// Compiles the test file, with its callers, to the object at the path.
// Returns piac's exit status.
using CompileObject = std::function<int(const std::string &path)>;

// Compiles the file through `compile`, then writes the harness or builds,
// runs and reports it on `out`. Returns piac's exit status: 1 when a case
// failed.
int run(std::vector<RunCase> &cases, const RunOptions &options,
        llvm::StringRef file, const CompileObject &compile,
        llvm::raw_ostream &out, llvm::raw_ostream &err);

} // namespace pia::testmode

#endif // PIA_TOOLS_PIAC_TESTRUN_H
