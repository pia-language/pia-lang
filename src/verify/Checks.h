// The questions the verifier asks beyond a module's own goals: which overload a
// box's call can take, which arms and accesses codegen may count on, what a
// trusted goal rests on, and whether hypotheses, models and axioms hold up.

#ifndef PIA_VERIFY_CHECKS_H
#define PIA_VERIFY_CHECKS_H

#include <cstddef>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <vector>

#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/BuiltinOps.h"
#include "verify/Queries.h"
#include "verify/Verifier.h"
#include "z3++.h"
#include "llvm/ADT/STLFunctionalExtras.h"

namespace pia::verify {

// A reachability probe (#685): the arm `arm` of the `scf.if` `op`, whose
// goal `false` is number `goal` of `fn`.
struct Probe {
  mlir::func::FuncOp fn;
  size_t goal;
  unsigned width;
  Operation *op;
  int arm;
};

// Solves each probe and marks each arm it shows cannot run on its `if`,
// as `pia.dead_arms`, for codegen to drop (#685). A probe asks only for
// the arm's path condition, under what its function's code, contracts and
// earlier goals give, so it rests on those goals as codegen's `ends` fact
// does; one whose query was given an `assume`, a theory axiom or a
// contract with no proof behind it marks nothing.
//
// Each probe's query is as costly to build as a goal's, so the probes are
// encoded and solved on --jobs threads, as the goals are (encodeJobs):
// one at a time they took most of a large module's build. Each writes only
// its own slot, so the arms marked are the same whatever the schedule.
void probeArms(mlir::ModuleOp module, const std::vector<Probe> &probes,
               const Options &options, Stats &st);

// Solves the questions about addresses that nothing vouches for (ADR 0148),
// and returns a failed goal for each view that can only be wrong: one that is
// reached as far as the solver can tell, and never at an address that its
// elements could be at. What is not known to be wrong is the unsafe_hazard
// lint's. Unlike an arm's probe, one may rest on an `assume` or a contract
// that is trusted, since it adds a goal and takes none away.
struct Wrong {
  Operation *op;
  Outcome outcome;
};
std::vector<Wrong> probeHazards(mlir::ModuleOp module,
                                const std::vector<Probe> &probes,
                                const Options &options, Stats &st);

// Runs `work(k)` for k below `n` on --jobs threads, as probeArms does.
void onThreads(mlir::ModuleOp module, const Options &options, size_t n,
               llvm::function_ref<void(size_t)> work);

void probeAccesses(mlir::ModuleOp module, const Options &options, Stats &st);

// The SMT goals, for the vacuity check: outcome, function, goal, width.
struct Proof {
  size_t outcome;
  mlir::func::FuncOp fn;
  size_t goal;
  unsigned width;
  // The goal's query with its premises labelled, kept for narrowing the
  // trusted class (#758), so that it is not encoded again.
  std::shared_ptr<const Query> tracked = nullptr;
};

// The trusted items each proved outcome may rest on (classifyTrust), and, in
// `values`, those behind the ranges of the values each function is given by
// what it calls. An item that only stands for the proofs of some functions of
// the module, such as "the contract of 'f'", is listed with them in `through`.
std::vector<std::set<std::string>>
trustItems(mlir::ModuleOp module, const std::vector<Outcome> &outcomes,
           const std::set<std::string> &trustedFunctions,
           std::map<std::string, std::set<std::string>> *values = nullptr,
           std::map<std::string, std::set<std::string>> *through = nullptr);

// The goals a fact rests on by itself (narrowTrust).
bool narrowsFact(contract::ObligationKind k);

void narrowTrust(mlir::ModuleOp module, const std::vector<Proof> &proofs,
                 const std::map<Operation *, std::vector<Operation *>> &goalOps,
                 std::vector<Outcome> &outcomes, const Options &options,
                 Stats &st);

// The externs whose contracts nothing can meet, such as `ensures result < 0 &&
// result > 0`, each as a failed outcome: a call of one proves anything (#2531).
std::vector<Wrong> checkExterns(mlir::ModuleOp module, const Options &options,
                                Stats &st);

void checkVacuity(mlir::ModuleOp module, const std::vector<Proof> &proofs,
                  std::vector<Outcome> &outcomes,
                  std::vector<Operation *> &opOf, const Options &options,
                  Stats &st);

// A model's carrier (ADR 0102, section 1): the lemma `m.carrier.s (x : t)`
// with `pia.carrier` holds when some x meets t's refinements and
// invariant, which is its goal's hypotheses being satisfiable. SMT sorts
// are never empty, so without this a model over a type with no values
// meets any axioms (#741). `unsat` and `unknown` both fail the model.
void checkCarrier(mlir::ModuleOp module, const ModuleScan &scan,
                  mlir::func::FuncOp fn, unsigned width, size_t goal,
                  const Options &options, Stats &st, Outcome &out);

// An axiom that can apply (ADR 0102, section 2): the lemma `m.applies.a`,
// the axiom's parameters and `requires`, holds when some values of the
// model's types meet them. An axiom whose `requires` never holds is met by
// every model and says nothing (#751). In a theory with no model in Pia the
// same is asked over the theory's other axioms, where only `unsat` is an
// answer: the solver often cannot build a model of quantified axioms, and
// the trust report lists them as trusted either way. Returns whether the
// outcome is one to report.
bool checkApplies(mlir::ModuleOp module, const ModuleScan &scan,
                  mlir::func::FuncOp fn, unsigned width, size_t goal,
                  const Options &options, Stats &st, Outcome &out);

// A `@refutable` lemma (ADR 0102, section 3): what the axioms must not
// imply. It holds when a model meets them, and its `requires`, and its
// claim is false there. The theory's own model is tried first, where
// everything is concrete, and then any model of every axiom.
void checkRefutable(mlir::ModuleOp module, const ModuleScan &scan,
                    mlir::func::FuncOp fn, mlir::func::FuncOp witness,
                    int witnessGoal, unsigned width, unsigned witnessWidth,
                    size_t goal, const Options &options, Stats &st,
                    Outcome &out);

// A theory's one-point model (ADR 0102, section 3): a model where each of
// its sorts has one value. When the axioms hold there, every value of a
// sort is equal as far as the theory can tell. The query is the consistency
// check's with each sort declared as a type of one constructor.
struct OnePoint {
  z3::check_result result = z3::unknown;
  std::string shown, reason;
};

OnePoint findOnePoint(mlir::ModuleOp module, const ModuleScan &scan,
                      mlir::func::FuncOp axiom, const std::string &theory,
                      const Options &options, Stats &st);

} // namespace pia::verify

#endif // PIA_VERIFY_CHECKS_H
