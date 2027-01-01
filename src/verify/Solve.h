// The solving half of the verifier (ADR 0115): given a goal's queries as
// SMT-LIB text, decide it with the Presburger stage and Z3, and say how.
//
// This library reads no MLIR the front end makes and depends on no part of
// it (//src/verify:solve_deps_test checks that), so the same code can run
// in piac, which encodes and solves in one process, and in pia-solve, which
// decides goal files that piac encoded (ADR 0115, decision 2). Everything a
// verdict depends on is in a Goal or in Options.

#ifndef PIA_VERIFY_SOLVE_H
#define PIA_VERIFY_SOLVE_H

#include <map>
#include <memory>
#include <string>
#include <vector>

#include "verify/Budget.h"
#include "verify/Presburger.h"
#include "verify/ProofMemory.h"
#include "z3++.h"
#include "llvm/ADT/StringRef.h"

namespace pia::verify::solve {

// What the encoder prefixes the names of recursive values' datatypes and
// buffers with (ADR 0047); a counterexample prints them by constructor.
constexpr llvm::StringLiteral kRecPrefix = "rec.";

// The wall-clock budget of the tracked solve that finds which axioms a
// proof used (ADR 0036). See Solve.cpp. Since only this clock stops it, what
// it spends is counted in Stats::trackCost, never in the goal's cost.
constexpr unsigned kTrackedTimeoutMs = 10000;
// The resource limit of a trusted theory's consistency check when piac is
// given none (#1027): a few seconds of Z3's work, where a consistent
// theory's witness takes a fraction of it.
constexpr unsigned kTheoryCheckRlimit = 5000000;

// Where proved goals are kept (ADR 0032): a directory of files, for piac's
// `--proof-cache`, or a ProofMemory, for a REPL session, or neither.
struct ProofCache {
  std::string dir;
  ProofMemory *memory = nullptr; // read and written instead of `dir`
  explicit operator bool() const { return memory || !dir.empty(); }
};

struct Options {
  unsigned timeoutMs = 10000; // per query, wall clock
  unsigned rlimit = 0;
  bool reportCost = false;
  enum class Slice { Auto, On, Off };
  Slice slice = Slice::Auto;
  ProofCache cache;
  // Whether what is proved is written to the cache. A question that is not
  // a goal, such as overload resolution's probe (ADR 0034), only reads it:
  // its query can be a goal's, and an entry it wrote would decide that
  // goal by its own route, Z3 where the goal takes the Presburger stage,
  // and change the goal's report (#1144).
  bool cacheWrites = true;
  bool trackAxioms = true;
  bool intBlast = true;
  bool presburgerCheck = false;
  // The solver signature of the code deciding the goals (ADR 0115,
  // //tools/pia-solve:signature), which keys the proof cache.
  std::string signature;
  // What this goal shares with others, or null (Budget.h). It bounds the
  // time as well, so the queries get no timer of their own.
  Budget *budget = nullptr;
};

// The sort of a symbol a counterexample reports.
enum class Sort { BitVector, Bool, Int, Real, Uninterpreted, F32, F64 };

// A symbol of a query whose value a counterexample reports, by the name
// the query declares it with.
struct Symbol {
  std::string exported;
  Sort sort;
};

// One query of a goal: everything solving reads besides its text.
struct Query {
  // The query with no assertion names, for tracking unsat cores; empty
  // when nothing is tracked.
  std::string plain;
  // The symbols a counterexample reports, in the order it reports them.
  std::vector<Symbol> symbols;
  bool truncated = false;           // an unfolding stopped at the fuel
  bool lostSpecCall = false;        // a spec function's call has any value
  // The assertions left out as unrelated to the goal (#2112): when it is
  // not proved without them, it is asked again with them.
  size_t unrelated = 0;
  std::vector<std::string> axioms;  // the axioms it was given
  std::vector<std::string> assumes; // the `assume`s it asserts
  // A generic's proof over sorts (ADR 0043): which axioms it used is not
  // reported, and the query is solved once.
  bool genericProof = false;
  // An axiom binds a buffer: model-based instantiation, which looks for a
  // model of a quantifier over arrays, is off, so a goal that does not
  // follow from the axioms' instances fails within its time.
  bool quantifiesBuffers = false;
  // The axiom and premise assertions, by their index among the query's
  // assertions, and how many assertions there are: for unsat cores.
  std::map<unsigned, std::string> axiomAsserts;
  std::map<unsigned, std::string> premiseAsserts;
  unsigned asserts = 0;
  // The Presburger stage (ADR 0020): its translation of the query, or,
  // when the translation already decided it, the verdict.
  std::shared_ptr<const presburger::Problem> fplProblem;
  presburger::Result fpl;
  // Whether the goal is offered to the Presburger stage, whether or not it
  // was translated: the proof cache keys on it (#1189).
  bool presburgerStage = false;
  // The query with each spec called in a quantifier also defined over its
  // own parameters, for a first attempt (#618); empty when there is none.
  std::string defined;
};

// A goal to decide: its query, and the fallback and witness queries the
// encoder made for it, with the declarations and assertions of each.
// Nothing here is owned: the encoder (or a goal file's reader) keeps the
// queries alive while the goal is solved.
struct Goal {
  bool encoded = false; // false: the goal could not be encoded
  const Query *query = nullptr;
  const std::string *script = nullptr;
  unsigned width = 0;
  bool autoSlice = false; // in a function with a buffer of records
  // With theories: the query with every axiom of the theories it uses,
  // solved when the relevance closure's query is not proved (ADR 0036).
  const Query *fallback = nullptr;
  const std::string *fallbackScript = nullptr;
  // The goal in a model's witness copy of its function: a counterexample
  // there is a real one, since the model meets the axioms.
  const Query *witness = nullptr;
  const std::string *witnessScript = nullptr;
  unsigned witnessWidth = 0;
  // `@solver(...)`: the Z3 strategy, or empty for Z3's default.
  std::string strategy;
};

// Which query a failed goal's counterexample comes from.
// A verdict file holds these numbers (GoalFile.h).
enum class Answer { Goal = 0, Fallback = 1, Witness = 2 };

struct Verdict {
  bool proved = false;
  // "presburger" or "smt" when proved, else why not: "counterexample",
  // "the solver gave up: ...", "the solver failed: ...".
  std::string method;
  unsigned long long cost = 0, clauses = 0; // with Options::reportCost
  std::vector<std::string> axiomsUsed;
  bool fallback = false; // solved again with every axiom
  Answer answer = Answer::Goal;
  // Every query was tried and none proved the goal: it has a
  // counterexample, or the solver gave up.
  bool undecided = false;
  // The counterexample meets the axioms the goal uses, but the query with
  // every axiom was neither proved nor given a model (#1120).
  bool ownAxioms = false;
  // The counterexample comes from the query without its theory axioms,
  // since the solver gave up with them (#1539).
  bool withoutAxioms = false;
  // A counterexample's values, one for each of the answer's symbols. A
  // float is its bits, as a decimal number, when the model gives them, and
  // empty when no float fits what the model says of it (#2548).
  std::vector<std::string> values;
};

// What deciding one goal did, summed over the goals by the caller.
struct Stats {
  bool solved = false, cached = false, sliced = false, unsliced = false;
  bool intBlasted = false;
  bool opaque = false;     // arrays were made opaque values (Opaque.h)
  bool presburger = false; // FPL proved it (ADR 0020)
  unsigned long long cost = 0;
  unsigned long long clauses = 0; // ADR 0113
  // The tracked solve for a proof's unsat core (ADR 0036): whether it ran,
  // what it spent if it finished, and whether it gave up, which only the
  // wall clock makes it do. Kept out of `cost`, which must not depend on
  // the machine (ADR 0032, #716).
  bool tracked = false, trackStopped = false;
  unsigned long long trackCost = 0, trackClauses = 0;
  // What the proof cache's answer cost when it was solved, less what this
  // run spent on the goal before the cache answered: with `cost`, the
  // goal's cost as a fresh solve would count it (#867).
  unsigned long long cachedCost = 0, cachedClauses = 0;
};

// Decides a goal with Z3 (and the proof cache).
void solve(const Goal &goal, const Options &options, Verdict &out,
           Stats &stats);
// A failed goal's lead query (#1264): its script and the symbols its
// counterexample reads. Gives their values in its model, or false when
// the solver finds none within its budget.
bool leadCounterexample(const std::string &script,
                        const std::vector<Symbol> &symbols, unsigned width,
                        bool quantifiesBuffers, bool opaqueOk,
                        const Options &options,
                        std::vector<std::string> &values, Stats &stats);
// A bit-vector's unsigned value, in decimal, read as signed.
std::string signedDecimal(const std::string &unsignedDecimal, unsigned width);

// The theory axiom that an assertion's label names, whichever trigger's copy
// the assertion is.
std::string axiomOf(llvm::StringRef label);
// The values a model gives the symbols a counterexample reports, with
// bit-vectors of `width` bits read as signed.
std::vector<std::string> modelValues(z3::context &ctx, z3::model &m,
                                     const std::vector<Symbol> &symbols,
                                     unsigned width);
// The Presburger stage, then solve().
void solveStaged(const Goal &goal, const Options &options, Verdict &out,
                 Stats &stats);

// Z3's two deterministic counts of a solve (ADR 0113).
struct SolverCost {
  unsigned long long rlimit = 0, clauses = 0;
  SolverCost operator-(const SolverCost &o) const {
    return {rlimit - o.rlimit, clauses - o.clauses};
  }
};
// modelValues of the model `solver` has just found, with each float the bits
// of the real value the model gives it. One with no such bits found is empty.
// Adds what it asks Z3 to `spent`.
std::vector<std::string>
counterexampleValues(z3::solver &solver, const std::vector<Symbol> &symbols,
                     unsigned width, const Options &options, SolverCost &spent);
SolverCost solverCost(z3::solver &solver);
unsigned long long rlimitCount(z3::solver &solver);

// `script` with only what it says of numbers (Solve.cpp).
std::string numbersOnly(const std::string &script);

// The declarations and assertions of a query, without `(check-sat)`.
std::string scriptOf(const std::string &smtlib);
// What is hashed for the proof cache: the script, its strategy, and whether
// the Presburger stage is offered the goal.
std::string keyed(const std::string &script, const std::string &strategy,
                  bool presburgerStage);

// The proof cache (ADR 0032). The key holds the solver signature (ADR
// 0115), so an entry made by other solving code is never read as this
// code's.
std::string goalHash(const std::string &query, unsigned long long rlimit,
                     const std::string &signature);
// The rlimit a cache's keys hold. A goal proved within one limit is proved
// under any other, so a session that changes its limit keeps its proofs. A
// directory's entries are piac's, whose report must be the one a run without
// the cache would give, so there the limit is part of the key.
unsigned long long keyedRlimit(const ProofCache &cache,
                               unsigned long long rlimit);
bool cacheHolds(const ProofCache &cache, const std::string &key);
// An entry records the proving query's cost and, as `total`, what the whole
// goal cost to decide, every query it took included; an entry without a
// total reads its proving query's cost as the total.
bool cacheLookup(const ProofCache &cache, const std::string &key,
                 SolverCost &cost, std::vector<std::string> *core = nullptr,
                 bool *presburger = nullptr, SolverCost *total = nullptr);
void cacheStore(const ProofCache &cache, const std::string &key,
                SolverCost cost, const std::vector<std::string> *core = nullptr,
                bool presburger = false, const SolverCost *total = nullptr);

// The solver for `q` with each axiom (and, with `premises`, each premise)
// tracked, for an unsat core; null when it cannot be built.
std::unique_ptr<z3::solver> tracked(z3::context &ctx, z3::solver &parsed,
                                    const Query &q, const z3::params &p,
                                    bool premises = false);
// The distinct axioms an unsat core names, in a stable order.
std::vector<std::string> coreAxioms(z3::solver &s);

// Whether `script` is eligible for Z3's int-blasting solver (ADR 0066).
bool canIntBlast(const std::string &script);

// `script` with each shift by a literal written as a product, for the
// int-blasting solver (#1005).
std::string shiftsAsProducts(const std::string &script);

} // namespace pia::verify::solve

#endif // PIA_VERIFY_SOLVE_H
