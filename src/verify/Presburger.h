// The Presburger stage of the verifier (ADR 0020): decides a goal's query
// with MLIR's Fast Presburger Library (FPL) when its arithmetic is affine,
// between interval analysis and Z3.

#ifndef PIA_VERIFY_PRESBURGER_H
#define PIA_VERIFY_PRESBURGER_H

#include <cstdint>
#include <memory>
#include <string>
#include <vector>

#include "mlir/Dialect/SMT/IR/SMTOps.h"
#include "mlir/IR/Block.h"

namespace pia::verify::presburger {

// How far the stage may go before it hands a goal on to Z3. FPL is exact
// and has no resource limit of its own, so these bound its work.
struct Limits {
  // Disjuncts a formula may have before it is weakened to `true`, and
  // disjuncts kept alive while the assertions are conjoined.
  unsigned disjuncts = 64;
  // Variables in the goal's cone of influence.
  unsigned variables = 160;
  // Variables in the cone of a goal that compares a clamped sum, as a cost
  // bound does. Its facts reach back through the calls and the merges of
  // the body, and the stage settles it where Z3 bit-blasts the sums: 1,000
  // made NodeHash's cost goals 58M -> 1.5M, where 160 cut the facts they
  // need. Other goals keep the smaller cone, whose searches stay short.
  unsigned clampedVariables = 1000;
  // Rational emptiness checks in the search over disjuncts. A check on a
  // tableau of 70 variables with 64-bit bounds takes about a millisecond,
  // so past this a goal is cheaper for Z3; the proofs FPL finds mostly
  // take a handful (the tests/verify corpus: 95% within 64).
  unsigned checks = 64;
  // Variables at most for an integer emptiness check, which a leaf of the
  // search needs only when its rational relaxation is not empty: it can
  // be slow on wide ranges. So it is asked only of small polyhedra whose
  // constants are all within `integerMagnitude`: generalised basis
  // reduction over 64-bit ranges takes far longer than Z3 does.
  unsigned integerVariables = 16;
  int64_t integerMagnitude = int64_t(1) << 20;
};

struct Result {
  enum class Kind {
    Proved,  // the query is unsatisfiable: the goal holds
    Open,    // FPL found an integer point; Z3 decides (and explains) it
    Outside, // the goal is outside the fragment, or a limit was hit
  };
  Kind kind = Kind::Outside;
  unsigned variables = 0; // in the cone, for --verify-stats and tests
  unsigned disjuncts = 0; // integer emptiness checks
  unsigned checks = 0;    // rational emptiness checks
  std::string why;        // for Outside: what stopped it
  // The search stopped at its limit of checks before it reached a leaf
  // whose rational relaxation holds a point: smtlib() hands the problem to
  // a solver without that limit (#1043). A leaf with a rational point,
  // whose integer emptiness was not asked, is not limited: Z3 would find
  // the same point nearly always, and the attempts cost more than they
  // proved.
  bool limited = false;
  // The search stopped at a leaf whose rational relaxation holds a point,
  // without asking whether it holds an integer one: the leaf was too large.
  bool unasked = false;
};

// Decides whether the assertions of `block`, the body of an smt.solver op
// that holds one goal's query, are unsatisfiable, starting from `goal`,
// the assertion of the goal's negation.
//
// Every term is read as the integer it stands for: a bit-vector as its
// signed value, with wrap-around encoded exactly (t = e - 2^w k), so FPL
// never proves what the bit-vector semantics does not. A term or atom
// outside the affine fragment (arrays, uninterpreted functions,
// quantifiers, products of variables) becomes a fresh variable within its
// sort's range: that only weakens the query, so an empty set still proves
// the goal. Only assertions that share a variable with the goal, directly
// or through others, are conjoined.
Result decide(mlir::Block &block, mlir::smt::AssertOp goal,
              const Limits &limits = {});

// decide() in two steps, so the search can run on a solver thread: the
// translation reads the smt dialect, which only the thread that built it
// may, and the search reads only the Problem. prepare() returns null when
// it has decided already, with the verdict in `early`.
struct Problem;
std::shared_ptr<const Problem> prepare(mlir::Block &block,
                                       mlir::smt::AssertOp goal, Result &early,
                                       const Limits &limits = {});
Result solve(const Problem &problem);

// Whether the problem's cone holds a clamp, a minimum or maximum the ranges
// did not decide, such as a saturating counter's sum: what a search on the
// rational relaxation branches on most, and what Z3's linear integer
// arithmetic decides well.
bool hasClamps(const Problem &problem);

// A declared constant of the query that a column of the problem stands
// for: its SMT-LIB name, and its width, or 0 for an Int. A model of the
// problem gives each a value to try in the query itself (#1120).
struct Named {
  unsigned column = 0;
  std::string name;
  unsigned width = 0;
};
const std::vector<Named> &named(const Problem &problem);

// A problem as text and back (ADR 0115), for goal files. deserialize()
// returns null for text serialize() did not write.
std::string serialize(const Problem &problem);
std::shared_ptr<const Problem> deserialize(llvm::StringRef text);

// The problem as an SMT-LIB script over integers, its atoms and its
// disjunctions as they are, for Z3's linear integer arithmetic when FPL's
// search stops at a limit (#1043). The problem only weakens the goal's
// query, so unsat there proves the goal too.
std::string smtlib(const Problem &problem);

} // namespace pia::verify::presburger

#endif // PIA_VERIFY_PRESBURGER_H
