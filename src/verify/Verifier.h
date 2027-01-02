// Verifier v0 (milestone M5): proves the obligations of a lowered module.
// docs/verifier.md describes the obligations, the encoding and its limits.

#ifndef PIA_VERIFY_VERIFIER_H
#define PIA_VERIFY_VERIFIER_H

#include <array>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "dialect/ContractDialect.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/BuiltinOps.h"
#include "mlir/IR/Location.h"
#include "sign/Sign.h"
#include "verify/Budget.h"
#include "verify/ProofMemory.h"
#include "llvm/ADT/DenseSet.h"

namespace pia::verify {

enum class Status { Proved, Failed, Skipped };

struct ModelValue {
  std::string name;   // a parameter name, or a label such as "result"
  std::string value;  // decimal, or true/false
};

// What a goal's query holds, counted on the terms the encoder made for it
// (#1142): how much of each goal is quantifiers and from where, and how
// much is data flattened into arrays. It says what a stage ahead of Z3
// would have to take, before that stage is written.
struct QueryShape {
  // False for a goal no query was built for: one intervals, a signed
  // verdict or the proof cache's keys decided.
  bool counted = false;
  unsigned asserts = 0; // the query's assertions
  unsigned terms = 0;   // every term in them, quantifier bodies included
  // Quantifiers by where they come from. `laws`: a theory's axioms.
  // `specs`: a spec function's definition, over its parameters or unfolded
  // in the goal. `contracts`: a `forall` or `exists` written in a contract,
  // invariant or assertion, the function's or a callee's. `data`: the
  // encoder's own, which state a buffer's elements or a function's range.
  unsigned laws = 0, specs = 0, contracts = 0, data = 0;
  unsigned selects = 0, stores = 0; // array reads and writes
  unsigned applies = 0;             // uninterpreted functions applied
  unsigned nonlinear = 0; // products and quotients of two non-constants
  unsigned bitOps = 0;    // and, or, xor, not and shifts on bit-vectors
  unsigned quantifiers() const { return laws + specs + contracts + data; }
};

struct Outcome {
  Status status = Status::Skipped;
  contract::ObligationKind kind = contract::ObligationKind::assert_;
  std::string where;   // "file:line:col"
  std::string function;  // the enclosing function's symbol name
  std::string claim;   // what must hold, e.g. "'+' does not overflow u8"
  std::string method;  // "intervals", "presburger" or "smt" when proved,
                       // else the reason
  std::vector<ModelValue> counterexample;
  // How many fields the counterexample leaves out because only opaque
  // functions read them, such as a container's allocator fields (#1264).
  size_t folded = 0;
  unsigned long long cost = 0;  // Z3's resource count, with reportCost
  // The clauses Z3 made, with reportCost (ADR 0113). They count the
  // circuits it bit-blasts during the search, which `cost` does not.
  unsigned long long clauses = 0;
  // Wall-clock milliseconds spent solving it, 0 for a goal decided without
  // the solver. It depends on the machine; `cost` does not.
  double ms = 0;
  // Whether the proof cache answered it. `cost` is then what the goal cost
  // when it was solved.
  bool cached = false;
  // Theories (ADR 0036): the axioms the goal's query was given, and
  // whether it was solved again with every axiom of its theories, in which
  // case `axioms` lists those.
  std::vector<std::string> axioms;
  bool fallback = false;
  // When the counterexample was found in a model's witness copy of the
  // function: that model's name.
  std::string model;
  // For a goal proved with theory axioms: the ones the proof used, from
  // its unsat core (or every axiom it was given, if no core was found).
  std::vector<std::string> axiomsUsed;
  // For a failed goal: advice on what may be missing, such as fuel.
  std::string hint;
  // A goal of a generic's proof over sorts, which holds at every type that
  // meets its concepts (ADR 0043).
  bool generic = false;
  // What the goal's query was given besides the function's code, which a
  // proof may rest on (ADR 0098): `assume file:line:col` and
  // `contract <callee>`. Theory axioms are in `axioms`.
  std::vector<std::string> premises;
  // With Options::goalsDir: the SHA-256 that names the goal's goal file.
  std::string goalFile;
  // Whether `premises` were narrowed to the goal's unsat core (#758). Then
  // they also hold `axiom <name>` for each theory axiom the core names,
  // and `goal <id>` for each goal of the function whose proof it used (an
  // earlier goal, or a loop invariant's), and `axioms` is not read for
  // trust.
  bool narrowed = false;
  // The goal's id in its function (`pia.goal` on its op), or -1 for a
  // goal about the whole function.
  int64_t goal = -1;
  // What its query holds, for `piac --goal-stats`.
  QueryShape shape;
};

// The method of a goal assumed by Options::assumeEncoded, followed by its
// goal file's SHA-256; `piac --check-proofs` replaces it with the engine the
// goal's signed verdict names (#1522).
inline constexpr const char *kSignedMethod = "signed:";

struct Options {
  unsigned timeoutMs = 10000;  // per obligation, wall clock
  // Z3's deterministic resource limit per obligation; 0 for none. Unlike
  // the timeout, it does not depend on how busy the machine is.
  unsigned rlimit = 0;
  bool reportCost = false;     // record each query's resource use
  bool dumpSmt = false;        // print each query's SMT-LIB to stderr

  // Solver threads; 0 for one per core. Each SMT goal is solved in its own
  // Z3 context, and outcomes keep the walk order, so the report does not
  // depend on the number of threads (ADR 0032).
  unsigned jobs = 0;
  // With one solver thread, solve on the calling thread, which has a stack
  // of kWorkerStackBytes (verify/Workers.h).
  bool onCallingThread = false;
  // What the run may spend in all, and what stops it. Once stopped, the
  // outcomes are incomplete, so the caller asks the budget first.
  Budget *budget = nullptr;
  // Test only: megabytes of Z3 terms to hold before solving, so a test can
  // check that a goal costs the same in a large process as in a small one
  // (third_party/z3/qfbv_memory_independent.patch). 0 for none.
  unsigned memoryBallastMb = 0;
  // Goal slicing: drop the assertions that share no symbol with the goal,
  // directly or transitively, before solving. A sliced query that is not
  // unsat is solved again in full, so slicing changes only how fast a goal
  // is proved, never whether it is. Auto, the default, slices only in a
  // function with a buffer of records ({pia.record_buffers}), and only
  // when the slice drops a declaration the goal cannot reach, such as the
  // field buffers of fields the goal never mentions. Elsewhere slicing
  // costs more than it saves on the benchmark (ADR 0032), so Auto solves
  // the full query. On (--slice) slices whenever the slice is smaller;
  // Off (--no-slice) always solves the full query.
  enum class Slice { Auto, On, Off };
  Slice slice = Slice::Auto;
  // Proved goals are recorded here, one file per goal hash; empty for no
  // cache. The hash covers the whole query, the solver version and the
  // rlimit, so a hit is the proof the solver would find again.
  std::string cacheDir;
  // Test only (--check-goal-keys): a goal whose proof the cache holds under
  // its key (GoalKey.h) is encoded all the same, and fails if its queries
  // are not the ones that were proved.
  bool checkGoalKeys = false;
  // The same cache in memory, for a session that verifies one environment
  // again and again (the REPL). It is used instead of `cacheDir`, and
  // whoever made it keeps it alive.
  ProofMemory *proofMemory = nullptr;
  // Functions that need no proof here, since the caller has verified each
  // one, as it stands and with the marks of its proofs on it, against
  // definitions that all still hold. They have no outcomes.
  const std::set<std::string> *known = nullptr;
  // `piac --emit=goals` (ADR 0115): write each SMT goal's goal file here,
  // named by its SHA-256, instead of solving it. The goal's outcome is
  // skipped, with the name in `goalFile`.
  std::string goalsDir;
  // `piac --proofs=<dir>` (ADR 0115, decision 8): a goal whose verdict in
  // this directory is `proved`, names the goal file piac computes for it
  // and piac's solver signature, and is sealed by one of `trustedKeys` (the
  // builders' keys compiled into piac) is proved without solving it. Any
  // other goal is solved as usual.
  std::string proofsDir;
  std::vector<sign::PublicKey> trustedKeys;
  // With `goalsDir`, a manifest (solve::Manifest) is written beside the
  // goal files (or in `manifestsDir`, when set), recording `compilerHash`, the
  // SHA-256 of this piac, and sealed with `manifestKey` when there is one.
  std::string compilerHash;
  const sign::SecretKey *manifestKey = nullptr;
  // `piac --emit=goals --as-obj --obj=<file>` (ADR 0115, amendment 1): the
  // object is compiled in the same run, before the goals are solved, so each
  // goal written to its file and listed in the manifest counts as proved,
  // and the probes run. The object's certificate names the manifest
  // (Stats::manifestHash) as pending, and only `piac --check-proofs`, given
  // a signed proof of every goal it lists, makes the object linkable.
  bool assumeEncoded = false;
  // `piac --goals=<dir> --proofs=<dir>`: the module's manifest in this
  // directory, if one of `trustedKeys` sealed it, this piac (by
  // `compilerHash`) wrote it with these options, and it lists the module
  // piac is proving, gives each SMT goal's goal file, so a goal with a
  // trusted proved verdict is neither encoded nor solved (ADR 0115,
  // decision 8, C1). The vacuity check and trust narrowing still ask
  // what they ask of those goals, building the queries themselves.
  std::string manifestsDir;
  // `piac --core-file=<file>` (ADR 0122, amendment 1): write the module's
  // core file (CoreFile.h) here, once its goals are decided. Not with
  // `only`, which leaves goals out.
  std::string coreFile;
  // Prove only the goals these specs select: a function name, a module
  // (its file name, such as "edges.pia"), or a location "file:line" or
  // "file:line:col". Empty selects every goal. Unselected goals are left out
  // of the outcomes; earlier goals are still assumed, as in a full run.
  std::vector<std::string> only;
  // The lemmas proved in Lean (ADR 0061), by the Pia lemma's name: whether
  // a receipt proves the statement as it is now, and if not, why. A lemma
  // with no entry has no receipt, so its goal fails.
  struct LeanProof {
    bool proved = false;
    std::string why;  // "stale receipt", "no receipt" and so on
    std::string hint; // what to do about it
    // From the receipt, for the certificate and --trust-report.
    std::string theorem, statement, toolchain;
    std::vector<std::string> axioms;
    // Whether the proof trusts Lean's compiler, through `native_decide`,
    // which only a `@trusted` file may do.
    bool trustsCompiler = false;
    // For a model: its theory, and each sort or function of it that the
    // statement pins to a Lean term (ADR 0102, section 4).
    std::string theory;
    std::vector<std::pair<std::string, std::string>> pins;
  };
  std::map<std::string, LeanProof> leanProofs;
  // `--check-vacuity` (ADR 0036, step 7): solve each goal proved with a
  // trusted axiom or an `assume` again, without its negation, and fail it
  // if its hypotheses alone are unsatisfiable; and fail each extern whose
  // contract nothing can meet (#2531).
  bool checkVacuity = false;
  // Probe each match arm and error handler for whether it can run, and mark
  // those that cannot for codegen to drop (#685). Set when compiling.
  bool probeArms = false;
  // Narrow the trusted class (ADR 0098, #758): each trusted goal a fact
  // rests on by itself (a `nowrap`, a precondition at a call, a loop
  // invariant), and each trusted goal their proofs used, is solved again
  // with its premises tracked, the function's earlier goals, loop
  // invariants and callees' contracts among them, so that it is trusted
  // only if its unsat core names a trusted item or a trusted goal.
  // Set when compiling, and for --trust-report.
  bool narrowTrust = false;
  // With `narrowTrust`: every trusted goal, not only those that a fact the
  // optimiser may use rests on, for `--trust-report --why` (#2531).
  bool narrowAll = false;
  // Solve each proof over theory axioms again, tracked, to report which
  // axioms it used (ADR 0036): for --verify-stats, --trust-report,
  // --check-vacuity and the proof cache, which keeps each core. That
  // second solve can cost far more than the proof, so without it a proof
  // reports every axiom it was given, a superset.
  bool trackAxioms = true;
  // Int-blasting (ADR 0066): a goal that multiplies or divides two values
  // that are not constants is first given to Z3's int-blasting solver,
  // which decides products as integer arithmetic instead of bit-blasting a
  // multiplier. Off (--no-int-blast) solves every goal as before.
  bool intBlast = true;
  // The Presburger stage (ADR 0020): a goal whose query is affine is
  // decided by MLIR's Fast Presburger Library after interval analysis and
  // before Z3, exactly and with no solver. Off (--no-presburger) sends
  // every goal the intervals leave to Z3.
  bool presburger = true;
  // Test only (--presburger-check): solve every goal FPL proves with Z3
  // as well, and fail it if Z3 finds a counterexample, so the two
  // decision procedures are checked against each other (ADR 0020,
  // Consequences). The goal is still reported as proved by `presburger`.
  bool presburgerCheck = false;
};

// What one verifyModule call did, for --verify-stats and the build-time
// benchmark (tools/bench).
// A trusted theory's consistency check: "consistent" when Z3 found a
// model of its axioms (a witness), "inconsistent" with the axioms that
// contradict each other, or "unchecked" when the solver could not decide.
struct TheoryCheck {
  std::string theory, where, status, reason;
  std::vector<std::string> core;
};

// The values with which an axiom's `requires` holds, found by the check that
// the axiom can apply (ADR 0102, section 2). `model` is empty for a theory
// with no model in Pia.
struct AxiomInstance {
  std::string axiom, model;
  std::vector<ModelValue> values;
};

// A theory that is not known to tell its sorts' values apart (ADR 0102,
// section 3): it has a one-point model, which `@allow(trivial_model)`
// accepts, or the solver could not say.
struct OnePointModel {
  std::string theory, where;
  bool found = false;
  std::string shown, reason;
};

struct Stats {
  unsigned goals = 0;        // selected goals
  // The SHA-256 of the manifest file written, sealed if it was; empty when
  // none was written.
  std::string manifestHash;
  // With Options::coreFile: whether the file could not be written.
  bool coreUnwritten = false;
  // Goals --verify-only left out. A function none of whose goals it can
  // select counts once: its goals are never built (#1423).
  unsigned unselected = 0;
  unsigned intervals = 0;    // proved without the solver
  unsigned presburger = 0;   // proved by FPL, without Z3 (ADR 0020)
  unsigned skipped = 0;
  unsigned solved = 0;       // queries sent to Z3
  unsigned cached = 0;       // goals the proof cache answered
  // Of those, the goals found by their keys, before encoding them (#1086).
  unsigned keyed = 0;
  unsigned signedVerdicts = 0; // goals a signed verdict proved (--proofs)
  // --check-vacuity: the goals checked, those proved from a contradiction,
  // those the check's budget could not decide, and Z3's resource count.
  unsigned vacuityChecks = 0, vacuous = 0, vacuityUnknown = 0;
  unsigned long long vacuityCost = 0;
  // Reachability probes on match arms (#685): those solved, the arms they
  // showed cannot run, and Z3's resource count.
  unsigned probes = 0, deadArms = 0;
  unsigned long long probeCost = 0;
  // Access probes (#807): those asked, the pairs of accesses they showed
  // never meet, and Z3's resource count.
  unsigned accessProbes = 0, disjointPairs = 0;
  unsigned long long accessCost = 0;
  // Of those, the loops asked whether their iterations never touch one
  // element, and those shown so (#806).
  unsigned loopProbes = 0, independentLoops = 0;
  // Narrowing the trusted class (#758): the goals solved again, tracked,
  // those whose core was found, and Z3's resource count.
  unsigned trustCores = 0, trustNarrowed = 0;
  unsigned long long trustCoreCost = 0;
  // The tracked solves for which axioms a proof used (ADR 0036): those
  // solved, what the finished ones spent, and those the wall clock stopped,
  // here and in narrowing above. Not in `cost`, which must not depend on
  // the machine (#716).
  unsigned tracked = 0, trackStopped = 0;
  unsigned long long trackCost = 0, trackClauses = 0;
  unsigned sliced = 0;       // queries slicing made smaller
  unsigned unsliced = 0;     // sliced queries solved again in full
  unsigned intBlasted = 0;   // goals int-blasting proved (ADR 0066)
  unsigned opaque = 0;       // queries with arrays made opaque (#1006)
  unsigned threads = 0;
  unsigned long long cost = 0;  // Z3 resource count over every query
  unsigned long long clauses = 0; // the clauses Z3 made (ADR 0113)
  // What the goals the proof cache answered cost when they were solved
  // (#867): `cost` plus these is what a run without the cache would count.
  unsigned long long cachedCost = 0, cachedClauses = 0;
  double encodeMs = 0, solveMs = 0;
  // Where the selected goals came from (ADR 0037). Type goals are raised by
  // operations on typed values: overflow and narrowing into a range type,
  // bounds, divisors, shifts, match exhaustiveness and out parameters.
  // Contract goals are written ones: requires at calls, ensures, loop
  // invariants, decreases, assertions and concept laws. `*Smt` counts the
  // ones that needed the solver, and `*Cost` their resource count, when
  // Options::reportCost is set.
  unsigned typeGoals = 0, typeSmt = 0;
  unsigned contractGoals = 0, contractSmt = 0;
  unsigned long long typeCost = 0, contractCost = 0;
  // ADR 0043: goals of generics' proofs over sorts, and instances of the
  // generics proved that way (still proved too, in step 1).
  unsigned genericGoals = 0, instances = 0;
  // The generics proved only at their instances: "where", "generic", "why".
  std::vector<std::array<std::string, 3>> notParametric;
  // Each axiom's triggers, as written: `Lip.seq_lip` -> {"Lip.seq f g"}.
  std::vector<std::pair<std::string, std::vector<std::string>>> triggers;
  // The consistency check of each trusted theory (ADR 0036).
  std::vector<TheoryCheck> theories;
  // Where each axiom with a `requires` applies in its model (ADR 0102, section
  // 2).
  std::vector<AxiomInstance> axiomInstances;
  // The theories with a one-point model that `@allow(trivial_model)` accepts,
  // or that the solver could not decide (ADR 0102, section 3), and how many
  // theories were searched.
  std::vector<OnePointModel> onePoints;
  uint64_t theoriesAsked = 0;
};

// Whether a goal of this kind is written in a contract, rather than raised
// by the types of the values an operation uses.
bool isContractGoal(contract::ObligationKind kind);

// What a query calls a parameter: the constant with its value, or, for a
// buffer, the array of its elements and its length, and for a buffer of
// slices the array of their lengths. A name is empty when there is no such
// constant, such as the length of a fixed array.
struct ParamSymbols {
  std::string value, length, lengths;
};

// What is known where a function makes its call: SMT-LIB declarations and
// assertions whose models are the arguments that meet its requires (ADR
// 0101, section 2). Integers are bit vectors of `width` bits.
struct CallRequires {
  std::string script;
  unsigned width = 0;
  std::vector<ParamSymbols> params; // one for each argument of the function
};

// The requires of the call in `fn`, whose own requires it repeats, in a
// module that verifyModule has checked. None when the parameters' types
// already give it, or when it cannot be encoded.
std::optional<CallRequires> callRequires(mlir::ModuleOp module,
                                         mlir::func::FuncOp fn);

// Whether `--verify-only=spec` selects a goal at `where` in `function`.
bool selects(const std::string &spec, const std::string &where,
             const std::string &function);

// Checks every function in `module`, in order, and marks each op whose
// obligations all hold with `pia.proved = "intervals"`, `"presburger"` or
// `"smt"`. It first
// replaces record values with their fields (transforms/ScalarizeRecords.h),
// so the module afterwards has no records.
//
// Goals are encoded one at a time, then solved on `options.jobs` threads.
std::vector<Outcome> verifyModule(mlir::ModuleOp module,
                                  const Options &options = {},
                                  Stats *stats = nullptr);

// Marks each proved goal whose proof may rest on a trusted item (ADR 0098,
// section 2) with `pia.trusted`, the list of those items, on its op (by
// `pia.goal`), or on its function for a goal about the whole function. A
// trusted item is an `assume`, an axiom of a theory with no model, the
// contract of an extern, of a function in `trustedFunctions` (a lowering
// not proved to refine its body), or of any function one of whose goals
// is itself trusted, to a fixpoint; an instance discharged by a generic's
// proof is trusted if that proof is, or if a use check that proved one of
// its concepts' laws or requirement contracts is. Every premise a goal's query
// was given counts, unless the goal was narrowed to its unsat core
// (`Options::narrowTrust`, #758): then only the premises in the core
// count, and an earlier goal or loop invariant of the function in it
// counts if that goal is trusted.
void classifyTrust(mlir::ModuleOp module, const std::vector<Outcome> &outcomes,
                   const std::set<std::string> &trustedFunctions = {});

// What each proved outcome rests on that nothing proves, as classifyTrust
// names it, with each function of this module followed to what its own proofs
// rest on: so "the contract of the extern 'level'", never "the contract of
// 'f'" for an `f` that calls it. An outcome with none is fully proved.
std::vector<std::set<std::string>>
trustSources(mlir::ModuleOp module, const std::vector<Outcome> &outcomes);

// The trusted items that the contract of `function` rests on, as
// classifyTrust names them: its own when it is an extern or its interface
// marks it trusted, and those of its goals' proofs otherwise. Empty when it
// is proved outright.
std::set<std::string> trustBehind(mlir::ModuleOp module,
                                  const std::vector<Outcome> &outcomes,
                                  const std::string &function);

// Whether `fn` is a trusted axiom: one of a theory with no model. A law or
// requirement contract that a generic's proof takes as an axiom at its
// stand-ins is not: the use check proves it at every type that meets the
// concept (ADR 0043), and an instance rests on that proof (classifyTrust).
bool isTrustedAxiom(mlir::Operation *fn);

// Decides each call IRGen left open between overloads told apart by their
// preconditions, a `func.call` with `pia.overload_candidates` listing them
// most specific first (ADR 0034). The call goes to the first whose
// precondition is proved at the call, from everything known there, or else
// to the last, the least specific. This is part of compiling, not of
// optional verification: it runs with or without --verify, and
// `options.only` does not limit it.
//
// A box's direct overloads (ADR 0046, 2026-11-30: one per type, by its
// `holds_t`) are each tried with a small solver budget, since a call that
// cannot be proved direct is the common case in code that must be
// polymorphic at run time. Each call through a box left to its descriptor
// is added to `dispatch`, when given, for the box_dispatch lint, unless
// its function says `@allow(box_dispatch)`.
struct Dispatch {
  std::string where;    // the call, "file:line:col"
  std::string function; // the function that makes it
  std::string callee;   // the requirement, as "area"
};
mlir::LogicalResult resolveOverloads(mlir::ModuleOp module,
                                     const Options &options = {},
                                     std::vector<Dispatch> *dispatch = nullptr);

// "file:line:col" for the innermost file location in `loc`.
std::string formatLoc(mlir::Location loc);

// The version of Z3 that decides goals, `5.4.1`, as a certificate records
// it (ADR 0073).
std::string solverVersion();

}  // namespace pia::verify

#endif  // PIA_VERIFY_VERIFIER_H
