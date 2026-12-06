// Goal files and verdict files (ADR 0115).
//
// A goal file holds exactly what deciding one goal reads: its query, the
// fallback and witness queries the encoder made for it, what solving reads
// of each (axioms, assumptions, tracked assertions, the Presburger stage's
// translation), the strategy, the rlimit and the options that change a
// verdict. `piac --emit=goals` writes one per SMT goal, named by the
// SHA-256 of its bytes; `pia-solve` and `piac --solve` decide them and write
// a verdict file for each. What only a report needs (source locations,
// counterexamples' source names, hints) is not in it, so a compiler change
// that leaves the queries alone leaves the goal files byte-identical.
//
// Both formats are text: a header line, then `key value` lines, and
// `key <length>` lines followed by that many bytes and a newline for
// queries and other text that may hold anything. Every list is written in
// a fixed order, so the bytes depend only on the goal.

#ifndef PIA_VERIFY_GOALFILE_H
#define PIA_VERIFY_GOALFILE_H

#include <optional>
#include <string>
#include <vector>

#include "verify/Solve.h"
#include "llvm/ADT/StringRef.h"

namespace pia::verify::solve {

// A goal read back from its file: it owns its queries, and view() is the
// Goal that solve() and solveStaged() take.
struct GoalFile {
  struct Part {
    Query query;
    std::string script;
  };
  Options options; // the verdict-changing ones: rlimit, slicing, tracking
  bool encoded = false;
  unsigned width = 0;
  bool autoSlice = false;
  std::string strategy;
  Part main;
  std::optional<Part> fallback, witness;
  unsigned witnessWidth = 0;

  Goal view() const;
};

// The goal file for `goal`, solved under `options`. Only the options that
// change a verdict are written; the cache, the wall-clock timeout and the
// signature are the solver's own.
std::string writeGoal(const Goal &goal, const Options &options);
// Null for text writeGoal() did not write.
std::optional<GoalFile> readGoal(llvm::StringRef text);

// A verdict file: the verdict, and the solver signature of the code that
// made it.
std::string writeVerdict(const Verdict &verdict, llvm::StringRef signature);

// `pia-solve` and `piac --solve` (`tool`, which starts its messages):
// decides each goal file named in `inputs`
// (a `.goal` file, or a directory of them) on `jobs` threads and writes
// `<name>.verdict` beside its name in `outDir`, recording `signature`. A
// goal stopped by the wall-clock timeout has no deterministic verdict, so
// it gets none and the run fails (ADR 0115, decision 3). Returns 0, 1 when
// some goal has no verdict, or 2 for a file that cannot be read or written.
int solveGoalFiles(llvm::StringRef tool, const std::vector<std::string> &inputs,
                   const std::string &outDir, unsigned jobs, unsigned timeoutMs,
                   llvm::StringRef signature);

// Their command line, after the command and its mode: `[--jobs=N]
// [--solver-timeout=MS] -o <dir> <goal file or directory>...`. The
// timeout defaults to piac's, 600000 ms, a safety net only. Returns
// solveGoalFiles()'s result, or 2 for a command line it cannot read.
int solveCommand(llvm::StringRef tool, const std::vector<std::string> &args,
                 llvm::StringRef signature);

// The SHA-256 of `bytes`, in lowercase hex: a goal file's name.
std::string sha256(llvm::StringRef bytes);

} // namespace pia::verify::solve

#endif // PIA_VERIFY_GOALFILE_H
