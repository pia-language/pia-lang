// A goal as a job: encoded on one pool of threads (encodeJobs) and solved on
// another (solveAll), a batch at a time.

#ifndef PIA_VERIFY_JOBS_H
#define PIA_VERIFY_JOBS_H

#include <chrono>
#include <cstddef>
#include <optional>
#include <string>
#include <vector>

#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/BuiltinOps.h"
#include "verify/Queries.h"
#include "verify/Solve.h"
#include "verify/Verifier.h"

namespace pia::verify {

// One SMT goal, encoded and waiting for a solver thread.
struct Job {
  size_t outcome; // its index in the outcomes
  Query query;
  unsigned width;
  std::string script; // the query's declarations and assertions
  // Whether the goal was encoded: set with the script, since the query's
  // text is released once the script is made from it (#907).
  bool encoded = false;
  bool autoSlice = false; // in a function with a buffer of records
  // A goal under a guard of a spec function asked without the guards
  // (PendingJob::guardedSpec): its failure is not the goal's, so it stops at a
  // budget of its own (kUnguardedRlimit).
  bool unguarded = false;
  // Whether the cells of a task are apart from others (checkTaskCells): a
  // claim about numbers, asked with the facts about numbers alone. A false
  // one beside the heap's quantified facts ran for minutes (#1398).
  bool cells = false;
  // With theories: the query with every axiom of the theories it uses,
  // solved when the relevance closure's query is not proved (ADR 0036).
  std::optional<Query> fallback = std::nullopt;
  std::string fallbackScript = {};
  // The goal in the model's witness copy of its function: a counterexample
  // there is a real one, since the model meets the axioms.
  std::optional<Query> witness = std::nullopt;
  std::string witnessScript = {};
  std::string witnessModel = {};
  unsigned witnessWidth = 0;
  // `@solver(...)`: the Z3 strategy every query of the goal is solved
  // with, or empty for Z3's default (ADR 0036).
  std::string strategy = {};
  // With a proof cache: the goal's key (GoalKey.h), under which its proof is
  // kept, and with --check-goal-keys the hash of the queries the proof found
  // there was of, which this job's must match. Without an initializer the
  // jobs made before their key is known would leave a field out, an error.
  std::string key = {};         // NOLINT(readability-redundant-member-init)
  std::string provedQuery = {}; // NOLINT(readability-redundant-member-init)
};

// An SMT goal listed by verifyModule whose queries are not encoded yet.
struct PendingJob {
  size_t job; // its index in the jobs
  mlir::func::FuncOp fn;
  size_t goal;
  unsigned width;
  // The same goal in the function's witness copy in a model, if any.
  mlir::func::FuncOp witnessFn = nullptr;
  int witnessGoal = -1;
  unsigned witnessWidth = 0;
  // Label its premises for narrowing the trusted class (#758).
  bool trackPremises = false;
  // A goal under a guard in a spec function: asked first without its
  // guards, and again with them if that fails (askGuarded, #973). The
  // first query gets no fallback with every axiom: its failure is never
  // reported, and a fallback that finds no model of the axioms waits out
  // the whole solver timeout before the guards are asked for (#1198).
  bool guardedSpec = false;
  // With --emit=goals, nothing is solved before the goal files are
  // written, so askGuarded has no failure to retry: the goals of a spec
  // function with a guarded goal are encoded with their guards at once,
  // the query askGuarded would end on (#973).
  bool guards = false;
};

// The strategy a function's goals are solved with: `@solver(...)` on it,
// or on its theory (ADR 0036).
std::string strategyOf(mlir::func::FuncOp fn);

// The query as --dump-smt prints it: with `(check-sat-using ...)` when
// the goal has a strategy.
std::string withStrategy(const std::string &smtlib,
                         const std::string &strategy);

// What solving reads of the verifier's options.
solve::Options solveOptions(const Options &options);

// A counterexample's value as the report prints it: a float from its bits.
std::string displayValue(const Decl &d, const std::string &value);

// Decides a job with the solving library and writes its outcome: the
// verdict, and what the report adds from the query that answered, such
// as the counterexample's source names and a hint.
void solveJob(const Job &job, const solve::Options &options, Outcome &out,
              solve::Stats &stats, bool staged,
              const solve::Verdict *given = nullptr);

// Encodes each pending goal's queries into its job: the goal's own, the
// one in the model's witness copy and the fallback with every axiom, which
// also shows the goal's specs by their bodies (Encoder::showByBody).
// Each query is a pure function of the module, the function and the goal,
// built in a scratch module of its own, so goals are encoded on --jobs
// threads and the queries are the same as on one. The module is only
// read; the one thing reading it may write, a block's cached order of its
// ops (Operation::isBeforeInBlock), is computed for every block first.
void encodeJobs(mlir::ModuleOp module, const ModuleScan &scan,
                const std::vector<PendingJob> &pending, std::vector<Job> &jobs,
                const Options &options, CoreTerms *coreFile);

// Frees the text of a job's queries, which solving does not read: it
// reads the scripts made from them. A query's text and its script are
// each as large as the query, and a batch holds hundreds (#907).
void releaseText(Job &job);

// How many goals are encoded before they are solved and their queries
// freed (verifyModule), and how many are encoded at once, so that a run
// of large queries, such as a map's functions over its allocators, is
// solved once its scripts pass kBatchBytes rather than held until 256
// goals are encoded (#907).
constexpr size_t kGoalBatch = 256;
constexpr size_t kEncodeChunk = 32;
constexpr size_t kBatchBytes = size_t(256) << 20;

// The bytes of the scripts a batch holds.
size_t scriptBytes(const std::vector<Job> &jobs);

double msSince(std::chrono::steady_clock::time_point t);

// Solves every job on a pool of threads. Each job writes only its own
// outcome, so the outcomes keep the walk order whatever the schedule.
unsigned solveAll(std::vector<Job> &jobs, std::vector<Outcome> &outcomes,
                  const Options &options, Stats &st);

} // namespace pia::verify

#endif // PIA_VERIFY_JOBS_H
