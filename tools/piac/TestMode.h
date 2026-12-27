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
//   check     a property of `G.check` (ADR 0101), below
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
// A property is two functions that `G.check` writes. `@case(prop, f, 1)`
// takes f's parameters, under its requires, and calls it; its ensures is
// f's, compiled as a caller's is. `@case(property, f, p, runs, max_size,
// seed, built, drawn)`, with p the first one's name, draws a row from a log of
// choices, tests the requires with `pia_test_holds`, and calls p on a row that
// meets it. The harness calls it once per run. A property that is proved
// and rests on nothing trusted has nothing to run for.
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

// A function marked `@anyorder`, which is right if it is true in every order
// its threads could take (#81).
struct AnyOrder {
  std::string name;
  syntax::SourceLoc loc;
};

// The `@anyorder` functions of the program. Like a `@test` item, one is in no
// ordinary build. In test mode the program gets a `main` for the search
// (src/orders/Program.h) that runs the one it is asked for, in place of its
// own, which an ordinary build proves.
std::vector<AnyOrder> applyAnyOrder(syntax::Node &program, bool testMode);

// A C scalar type that a run case can pass or print.
struct CType {
  std::string name; // "uint8_t", "int64_t", "bool"
  bool isSigned = false;
  bool isBool = false;
  std::string pia; // the type as written, "u8", for the report
  bool written = false; // an inout or out parameter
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

// What the proof made of a property, which decides whether it is run.
enum class Proof {
  Proved,   // nothing is left to run for
  Rests,    // proved, resting on trusted items: the run checks those
  Unproved, // the solver gave up: the run is evidence, and no proof
  Tested,   // a walk: what each step is checked against has no proof
};

// A property's run: what G.check asked for, and what the harness counted.
struct Property {
  std::string prop;            // the function whose ensures is checked
  unsigned long long runs = 0; // 0 for --runs
  unsigned long long maxSize = 100;
  unsigned long long seed = 0;
  Proof proof = Proof::Rests;
  std::string restsOn; // the trusted items, for the report
  bool run = true;     // false when it is proved outright
  // Whether it is a walk of G.walk's, calls checked against a theory's
  // reference model (ADR 0101, section 5), which only a run checks.
  bool walk = false;
  // A walk's operations, and which of them its runs called: bit i is the
  // i-th.
  std::vector<std::string> operations;
  unsigned long long called = 0;
  // The theory's function that each of a walk's operations stands for, and
  // the function called: `Stack.push` and `c_push`. `bit` is its place among
  // the operations, or -1 for the one that makes the state, which every
  // walk calls.
  struct Called {
    std::string operation, function;
    int bit = 0;
  };
  std::vector<Called> calls;
  // Counted by the harness: the runs whose clauses held, those that decided
  // nothing, the rows its requires refused, and the runs where a derived
  // generator fell back to a witness.
  unsigned long long held = 0, undecided = 0, discarded = 0, fellBack = 0;
  unsigned long long replays = 0; // of a failing row's choices, to shrink it
  // f's parameters, to write a failing row as a call.
  struct Arg {
    std::string name, type; // the type as written, or "?"
    bool written = false;   // inout or out
  };
  std::vector<Arg> args;
  // What a row's values are for a parameter the harness builds: 1 when the
  // values shown are the entries a container is built from, which a case
  // file's row can give but a call cannot, and 2 when a function of the
  // user's builds it from them, which only a run of the property does.
  int built = 0;
  // Which parameters are drawn as their types are, before any other: bit i is
  // the i-th. The solver's rows give those.
  unsigned long long drawn = 0;
  // The choices of rows the solver found that meet f's requires, and how many
  // runs took one of them or one changed from it.
  std::vector<std::vector<unsigned long long>> seeds;
  unsigned long long seeded = 0;
  // The size and the choices of the row that broke it, as the harness drew
  // it. A row kept as its choices is drawn again from them.
  unsigned long long size = 0;
  std::vector<unsigned long long> choices;
  bool replay = false;
};

// A row that a case file keeps as the choices a property of `function` drew
// it from.
struct Replay {
  std::string function;
  int number = 0; // its place among the function's rows
  unsigned long long size = 0;
  std::vector<unsigned long long> choices;
  syntax::SourceLoc loc;
};

struct RunCase {
  std::string kind;     // "run", "compiled", "example", "property"...
  std::string function; // f
  std::string caller;   // the C entry point that calls f
  // The function whose ensures the run checks, when it is not `caller`: a
  // function that writes a parameter is called through one more.
  std::string checkedBy;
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

  Property property; // a check's

  std::string label() const {
    return kind == "example" ? "example"
           : planned()       ? "planned row"
           : isRow()         ? "row"
           : isProperty()    ? "property"
                             : "case";
  }
  // A property, or one given row of one.
  bool isProperty() const { return kind == "property" || isRow(); }
  bool isRow() const { return kind == "prop_row" || planned(); }
  // A row that `G.walk` wrote, to cover a machine's transitions.
  bool planned() const { return kind == "prop_plan"; }
  bool law() const { return kind == "law_run"; }
};

// The run cases of the expanded program, without the `compiled` ones
// unless `runProved`. A case whose types have no C scalar, or whose inputs
// are not all pinned, is reported as an error. Each of `replays` is one more
// run of the property of its function.
std::vector<RunCase> runCases(const syntax::Node &program,
                              syntax::Diagnostics &diags, bool runProved,
                              const std::vector<Replay> &replays = {});

// Adds each runnable case's caller to the program: `let pia_test_case_i
// (params) : result requires (the case's pins) ensures (its ensures) = f
// params`, and for a law_run, a caller per probe, a function of what they
// returned whose ensures is the instance, and a plain declaration of each
// extern of the foreign model, with `ensures true`, which the probes call. Call
// it before dropRunCases, since the cases point at their lemmas.
void addCallers(syntax::Node &program, const std::vector<RunCase> &cases);

// The callers' names, which IRGen gives C entry points.
std::vector<std::string> callers(const std::vector<RunCase> &cases);

// The functions of properties whose ensures is checked by running, which C
// never calls.
std::vector<std::string> checkedProperties(const std::vector<RunCase> &cases);

// Records that codegen left a clause of `caller`'s ensures out of the
// check, and why.
void leaveOut(std::vector<RunCase> &cases, const std::string &caller,
              const std::string &why);

// Once every clause left out is recorded: a case with none of its `clauses`
// left cannot be run.
void settleClauses(std::vector<RunCase> &cases, const std::string &caller,
                   size_t clauses);

// Removes the run cases, which are checked by running and never proved,
// and the marks that say what a walk calls. Returns how many items it removed.
size_t dropRunCases(syntax::Node &program);

// The C program that calls each runnable case's caller, which checks its
// ensures, and prints `i verdict value f case|example k`, i counting the cases
// from 1. A property's line is `i verdict held undecided discarded fell-back
// replays f property`, the size and the choices of the row that broke it, and
// then a tab and that row's values. It exits 1
// when a case failed. `runs` is how many each property makes that does not
// say, and `shrinkBudget` how many times a failing one is replayed to make
// its row smaller.
std::string harness(const std::vector<RunCase> &cases, unsigned long long runs,
                    unsigned long long shrinkBudget);

// Reads the harness's output into the cases. Returns how many runnable
// cases printed no line, because the run stopped before them.
size_t readVerdicts(std::vector<RunCase> &cases, const std::string &output);

// The case's inputs, as `a = 255, b = 254`.
std::string describe(const RunCase &c);

} // namespace pia::testmode

#endif // PIA_TOOLS_PIAC_TESTMODE_H
