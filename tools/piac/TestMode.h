// Test mode (ADR 0056, section 4; ADR 0093, section 1): `@test` items, and
// the run cases that `Pia.Test.Gen` writes.
//
// A run case is a lemma marked `@case(kind, f, k)`: its requires pins f's
// parameters to the case's inputs, it takes f's result as its last
// parameter, and its ensures is what that result must meet. The kinds:
//
//   run       a row of an extern's cases, whose oracle only a run decides
//   compiled  a row of a proved function's cases, run under --run-proved
//             to check its compiled code
//   example   a row of `G.examples`, the result expected at its inputs
//   law_run   an instance of a theory's axiom over a foreign model (#766):
//             its ensures is the whole instance, and each call of the
//             theory's spec functions in it is a probe, which calls the
//             model's C through a caller of its own
//
// piac --test adds a caller for each case to the program, a function that
// calls f at the case's parameters under its requires, compiled with a C
// entry point, so overloads, imported functions and externs are all
// called the way Pia calls them. The caller's ensures is the case's, which
// codegen compiles to code (ADR 0101, section 3;
// src/codegen/ExecutableContracts.h). The C harness calls each caller at
// its inputs, hears of each clause of the ensures through
// `pia_test_clause`, and prints one line per case:
//
//   i verdict value f case|example k
//
// The verdict is `pass`, `fail`, or why no clause was decided: `overflow`
// (a value left 128 bits), `undefined` (a division by zero, an index out
// of bounds, a spec function outside its requires) or `unfinished` (out of
// steps). When some clause held, it is `pass-overflow` and so on.
//
// A clause with no meaning in code (a real, an unbounded quantifier, an
// abstract function) is left out of the check, and the report says so; a
// case with no clause left is not run. Everything here is syntax: it runs
// before IRGen, and builds without MLIR.

#ifndef PIA_TOOLS_PIAC_TESTMODE_H
#define PIA_TOOLS_PIAC_TESTMODE_H

#include <string>
#include <vector>

#include "syntax/Diagnostics.h"
#include "syntax/Syntax.h"

namespace pia::testmode {

// Replaces each `@test item` with the item in test mode, and removes it
// otherwise, so an ordinary build never sees it (ADR 0056, section 4).
void applyTestItems(syntax::Node &program, bool testMode);

// A C scalar type that a run case can pass or print.
struct CType {
  std::string name; // "uint8_t", "int64_t", "bool"
  bool isSigned = false;
  bool isBool = false;
  std::string pia; // the type as written, "u8", for the report
  bool byAddress = false; // an inout parameter
};

// A call of a theory's spec function in a law's instance, evaluated by
// running the foreign model's C, whose result is a scalar.
struct Probe {
  std::string caller; // the C entry point that evaluates it
  std::string text;   // the call as written, for the report
  CType type;
  syntax::NodePtr typeNode; // its type, with the model's carriers
  syntax::NodePtr body;     // the call, with the model's externs in place
};

struct RunCase {
  std::string kind;     // "run", "compiled" or "example"
  std::string function; // f
  std::string caller;   // the C entry point that calls f
  std::string overload; // f's parameter types, when f is overloaded
  int number = 0;       // k
  std::string seed;     // a sampled row's seed, @case(..., k, seed)
  std::vector<std::string> params;
  std::vector<std::string> inputs; // C literals, in parameter order
  std::vector<CType> paramTypes;
  CType result;
  std::string unrunnable; // why the ensures has no C form, if it has none
  std::string partial;    // why some clause of the ensures is not checked
  size_t leftOut = 0;     // how many clauses are not
  std::string expected;   // an example's expected result
  std::vector<Probe> probes; // a law_run's calls of the model
  std::string model;         // a law_run's foreign model
  std::string instance;      // a law_run's instance, as Pia writes it
  syntax::NodePtr check;     // the instance over its probes' results
  const syntax::Node *lemma = nullptr;
  syntax::SourceLoc loc;
  // What the run printed: the verdict and the result.
  std::string verdict, observed;

  std::string label() const { return kind == "example" ? "example" : "case"; }
  bool law() const { return kind == "law_run"; }
};

// The run cases of the expanded program, without the `compiled` ones
// unless `runProved`. A case whose types have no C scalar, or whose inputs
// are not all pinned, is reported as an error.
std::vector<RunCase> runCases(const syntax::Node &program,
                              syntax::Diagnostics &diags, bool runProved);

// Adds each runnable case's caller to the program: `let pia_test_case_i
// (params) : result requires (the case's pins) ensures (its ensures) = f
// params`, and for a law_run, a caller per probe, a function of what they
// returned whose ensures is the instance, and a plain declaration of each
// extern of the foreign model, with `ensures true`, which the probes call. Call
// it before dropRunCases, since the cases point at their lemmas.
void addCallers(syntax::Node &program, const std::vector<RunCase> &cases);

// The callers' names, which IRGen gives C entry points.
std::vector<std::string> callers(const std::vector<RunCase> &cases);

// Records that codegen left a clause of `caller`'s ensures out of the
// check, and why.
void leaveOut(std::vector<RunCase> &cases, const std::string &caller,
              const std::string &why);

// Once every clause left out is recorded: a case with none of its `clauses`
// left cannot be run.
void settleClauses(std::vector<RunCase> &cases, const std::string &caller,
                   size_t clauses);

// Removes the run cases, which are checked by running and never proved.
// Returns how many it removed.
size_t dropRunCases(syntax::Node &program);

// The C program that calls each runnable case's caller, which checks its
// ensures, and prints `i verdict value f case|example k`, i counting the cases
// from 1. It exits 1 when a case failed.
std::string harness(const std::vector<RunCase> &cases);

// Reads the harness's output into the cases. Returns how many runnable
// cases printed no line, because the run stopped before them.
size_t readVerdicts(std::vector<RunCase> &cases, const std::string &output);

// The case's inputs, as `a = 255, b = 254`.
std::string describe(const RunCase &c);

} // namespace pia::testmode

#endif // PIA_TOOLS_PIAC_TESTMODE_H
