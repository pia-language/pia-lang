// Goal files and verdict files (ADR 0115).
//
// A goal file holds exactly what deciding one goal reads: its query, the
// fallback and witness queries the encoder made for it, what solving reads
// of each (axioms, assumptions, tracked assertions, the Presburger stage's
// translation), the strategy, the rlimit and the options that change a
// verdict. `piac --emit=goals` writes one per SMT goal, packed
// (packGoal()) and named by the SHA-256 of its bytes; `pia-solve` and
// `piac --solve` decide them and write a verdict file for each. What only a
// report needs (source locations, counterexamples' source names, hints) is not
// in it, so a compiler change that leaves the queries alone leaves the goal
// files byte-identical.
//
// Both formats are text, before packing: a header line, then `key value` lines,
// and `key <length>` lines followed by that many bytes and a newline for
// queries and other text that may hold anything. Every list is written in
// a fixed order, so the bytes depend only on the goal.

#ifndef PIA_VERIFY_GOALFILE_H
#define PIA_VERIFY_GOALFILE_H

#include <map>
#include <optional>
#include <string>
#include <vector>

#include "verify/Solve.h"
#include "llvm/ADT/StringRef.h"

namespace pia::sign {
class SecretKey;
struct PublicKey;
} // namespace pia::sign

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
// Null for bytes that are not writeGoal()'s text, packed or not.
std::optional<GoalFile> readGoal(llvm::StringRef bytes);

// A goal file as stored: writeGoal()'s text compressed with zstd, behind a
// header line that gives the text's length (#1318). The text repeats one
// assertion hundreds of times, and the plain query repeats the script, so
// a 6 to 36 MB goal packs about 20 times smaller. zstd on one thread is
// deterministic, so the packed bytes, and the name, depend only on the
// goal. The solver reads the same query either way: dropping the repeats
// from the query instead changes Z3's search (#1320).
std::string packGoal(llvm::StringRef text);
// The text of a goal file, packed or not; null for a damaged packed file.
std::optional<std::string> unpackGoal(llvm::StringRef bytes);

// A verdict file: the SHA-256 of the goal file it decides (so it binds the
// whole goal, ADR 0115 decision 8's C2), the solver signature of the code
// that made it, and the verdict.
std::string writeVerdict(const Verdict &verdict, llvm::StringRef signature,
                         llvm::StringRef goalHash);

// A verdict file read back.
struct VerdictFile {
  std::string goal, solver; // the goal file's SHA-256, the solver signature
  Verdict verdict;
};
// Null for text writeVerdict() did not write.
std::optional<VerdictFile> readVerdict(llvm::StringRef text);

// The verdict in `dir` for the goal file whose SHA-256 is `goalHash`, if
// one of `keys` sealed it, it names that goal and `solverSignature`, and it
// reads back (ADR 0115, decision 8: C2, C3 and C4; the caller computed the
// goal from the source, C1). Null for anything else, unsealed included.
std::optional<Verdict> trustedVerdict(llvm::StringRef dir,
                                      llvm::StringRef goalHash,
                                      llvm::StringRef solverSignature,
                                      const std::vector<sign::PublicKey> &keys);

// A module's manifest (ADR 0115, decision 8), which `piac --emit=goals`
// writes beside the goal files as `<module>.manifest`, named by the SHA-256
// of the module piac proves (moduleHash in Verifier.h), so a manifest is
// found only by the module it lists. For each SMT goal it gives its goal
// file and what the report reads from its queries, so that `piac --goals=`
// takes a goal's proof from a signed verdict without encoding the goal.
struct Manifest {
  struct Entry {
    std::string goal; // the goal file's SHA-256
    std::vector<std::string> axioms, premises;
    // The axioms of the query with every axiom (ADR 0036), if it has one.
    std::optional<std::vector<std::string>> fallbackAxioms;
  };
  std::string compiler; // the SHA-256 of the piac that encoded the goals
  std::string solver;   // the solver signature that piac carries
  std::string options;  // the goal files' options (optionsText)
  std::map<std::string, Entry> goals; // by the goal's key in the module
};
std::string writeManifest(const Manifest &manifest);
// Null for text writeManifest() did not write.
std::optional<Manifest> readManifest(llvm::StringRef text);
// The verdict-changing options as writeGoal() writes them.
std::string optionsText(const Options &options);

// What a manifest and a verdict are sealed as (ADR 0111, section 10.2), so
// that neither's signature passes for the other's.
inline constexpr const char *kManifestKind = "pia-manifest";

// The environment variable that holds a builder's secret key (the file
// `pia-cert keygen` writes) for `--signer` (ADR 0115, decision 8).
inline constexpr const char *kBuilderKeyVariable = "PIA_BUILDER_KEY";

// The builder key named `signer` (its key id), read from
// kBuilderKeyVariable. Null, after saying why on stderr as `tool`, if the
// variable is unset, holds no key, or holds another key.
std::optional<sign::SecretKey> builderKey(llvm::StringRef tool,
                                          llvm::StringRef signer);

// `pia-solve` and `piac --solve` (`tool`, which starts its messages):
// decides each goal file named in `inputs`
// (a `.goal` file, or a directory of them) on `jobs` threads and writes
// `<name>.verdict` beside its name in `outDir`, recording `signature`. A
// goal stopped by the wall-clock timeout has no deterministic verdict, so
// it gets none and the run fails (ADR 0115, decision 3). Returns 0, 1 when
// some goal has no verdict, or 2 for a file that cannot be read or written.
// With `key`, each verdict is sealed (sign::seal) as a "pia-verdict".
int solveGoalFiles(llvm::StringRef tool, const std::vector<std::string> &inputs,
                   const std::string &outDir, unsigned jobs, unsigned timeoutMs,
                   llvm::StringRef signature,
                   const sign::SecretKey *key = nullptr);

// `--show`: writes the text of each goal file named in `inputs` to
// standard output, unpacked. Returns 0, or 2 for a file it cannot read.
int showGoalFiles(llvm::StringRef tool, const std::vector<std::string> &inputs);

// Their command line, after the command and its mode: `[--jobs=N]
// [--solver-timeout=MS] [--signer=<key id>] -o <dir> <goal file or
// directory>...`, with --signer's key in kBuilderKeyVariable, or
// `--show <goal file>...`. The
// timeout defaults to piac's, 600000 ms, a safety net only. Returns
// solveGoalFiles()'s result, or 2 for a command line it cannot read.
int solveCommand(llvm::StringRef tool, const std::vector<std::string> &args,
                 llvm::StringRef signature);

// The SHA-256 of `bytes`, in lowercase hex: a goal file's name.
std::string sha256(llvm::StringRef bytes);

} // namespace pia::verify::solve

#endif // PIA_VERIFY_GOALFILE_H
