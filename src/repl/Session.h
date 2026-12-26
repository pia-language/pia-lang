// The REPL session: a persistent environment of verified definitions that
// grows one cell at a time, as in a Lisp REPL (ADR 0031, docs/repl.md).
//
// A cell is either Pia code or a `:command`. Code is parsed together with
// the environment, its metaprograms run, and what it can affect is lowered
// and verified: the definitions it uses for a cell that only adds functions
// or evaluates, and the whole environment for any other. It is committed only
// if every obligation is proved (or accepted with `:allow`), so the
// environment is always a program that verifies. Expressions in the cell are
// then compiled with the ORC JIT (through MLIR's ExecutionEngine) and run.
//
// The session is the core that every front end shares: `pia repl` in a
// terminal, `pia repl --json` for scripts and tools, the planned MCP server
// (`execute` and `poll`, through repl::Kernel) and the planned Jupyter
// kernel. Nothing in it prints: each cell returns a list of events, which
// the front end renders as text (render) or JSON (toJson).

#ifndef PIA_REPL_SESSION_H
#define PIA_REPL_SESSION_H

#include <memory>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "lsp/Json.h"
#include "meta/Expand.h"
#include "syntax/Embeds.h"
#include "llvm/ADT/STLFunctionalExtras.h"

namespace pia::repl {

// Where an event points: line and column inside a cell's own text. Cell 0
// means no location.
struct Where {
  unsigned cell = 0;
  unsigned line = 0;
  unsigned column = 0;
};

struct Event {
  enum class Kind {
    Defined,   // a definition joined the environment: name, type
    Redefined, // one replaced an older definition: name, type
    Removed,   // :forget took one out: name
    Value,     // an expression or a constant was evaluated: name?, type, value
    Type,      // :type: text (what was asked about), type
    Proof,     // an obligation: name (function), status, text (claim), method
    Error,     // text, where?
    Info,      // text: command output, notes, warnings
    Task,      // a background task: name (its number), text (the
               // expression), type, status ("running" or "done"), value
  };
  Kind kind = Kind::Info;
  std::string name;
  std::string type;
  std::string value;
  std::string text;
  std::string status; // Proof: "proved", "failed", "unproved" or "allowed";
                      // Task: "running" or "done"
  std::string method; // Proof: "intervals", "smt", "presburger", or a reason
  std::vector<std::pair<std::string, std::string>> counterexample;
  // Fields the counterexample counts but does not list (#1264).
  size_t folded = 0;
  Where where;
};

// One goal that took the solver a while, for ProofStats::costliest.
struct GoalCost {
  std::string function; // the definition it belongs to, if any
  std::string claim;
  std::string status;
  Where where;
  double ms = 0;
  unsigned long long cost = 0; // Z3's resource count
  bool mine = false; // the cell's own, not one the environment re-proved
};

// What proving a cell took. The counts cover the cell's own goals and those of
// the environment's definitions it was checked with. A goal an earlier cell
// proved is `kept`: the session remembers its proof and does not solve it
// again.
struct ProofStats {
  bool verified = false; // false for commands and cells that never got to
                         // the verifier
  double cellMs = 0;     // the whole cell, from parse to printed value
  size_t nodes = 0;      // syntax nodes after expansion, all of the program's
  double verifyMs = 0;   // encoding and solving
  double solveMs = 0;    // wall clock, with goals solved in parallel
  unsigned threads = 0;  // solver threads
  double runMs = 0;      // compiling and running expressions
  unsigned compiled = 0; // environment functions compiled for that
  unsigned goals = 0;    // every goal in the environment
  unsigned cellGoals = 0, cellIntervals = 0, cellSmt = 0;     // this cell's
  unsigned proved = 0, failed = 0, unproved = 0, allowed = 0; // every goal
  unsigned kept = 0;           // goals a kept proof answered, not solved
  unsigned smt = 0;            // goals this cell gave the solver
  unsigned long long cost = 0; // Z3's resource count over those
  unsigned long long work = 0; // and over every query of the cell, which is
                               // what Limits::work bounds
  // The slowest solver goals, slowest first: up to three of the cell's own,
  // then up to three the environment re-proved.
  std::vector<GoalCost> costliest;
};

// How a cell ended (ADR 0139, section 1). Only an installed cell changed the
// session.
enum class CellStatus {
  Installed, // everything in it is proved and in place, or it answered
  Refused,   // something in it is wrong or not proved
  OverLimit, // it reached a limit of Limits, which an event names
  Cancelled, // Session::cancel ended it
};

// What one cell may take; 0 for no limit.
struct Limits {
  unsigned long long work = 0;        // Z3's resource count, over its goals
  unsigned long long memoryBytes = 0; // what a solver thread's terms take
  size_t nodes = 0; // syntax nodes after expansion, the environment's too
  unsigned deadlineMs = 0; // wall clock, checked between passes and in Z3
};

struct CellResult {
  unsigned cell = 0; // the cell's number, counting from 1
  CellStatus status = CellStatus::Installed;
  bool ok = true;    // false when anything in the cell failed
  std::vector<Event> events;
  ProofStats stats;
};

struct Options {
  // Obligations accepted unproved, as `piac --allow-unproved`: a function
  // name, or a location "[cell]:line" or "[cell]:line:col".
  std::vector<std::string> allowUnproved;
  meta::Options meta;
  syntax::EmbedOptions embeds;
  // The solver's limits per obligation. The one that decides is Z3's
  // resource count, as in piac, so whether a goal is proved does not depend
  // on how busy the machine is; the wall clock is a safety net (#332). The
  // default lets a hard goal take a minute or so. `:limit` changes it.
  unsigned rlimit = 200000000; // 0 for none
  unsigned timeoutMs = 600000;
  // How long a swap waits for running tasks to leave the definitions it
  // changes together (ADR 0031, "Live redefinition").
  unsigned quiesceMs = 2000;
  bool run = true; // false: verify, but never compile or run
  // Where `import M.I` finds `M.I.piai`, as piac's --iface-path, and the
  // object files of the modules that cells import, whose code they call.
  std::vector<std::string> interfacePaths;
  std::vector<std::string> moduleObjects;
  Limits limits;
  // Solver threads; 0 for one per core. With one and `hostThread`, the
  // session starts no thread: it works on the one that called it, whose
  // stack must be large (verify/Workers.h).
  unsigned threads = 0;
  bool hostThread = false;
  // Whether a cell may run code: evaluate an expression or a constant, call
  // compiled code from a metaprogram, or start a task. No limit stops code
  // that runs. The initial value of a state is computed either way.
  bool evaluate = true;
};

class Session {
public:
  explicit Session(Options options = {});
  ~Session();
  // Whether a session ended while a task of it ran. The task runs on until
  // the process ends, which must then be without static destructors: a
  // `spread` in it uses the async runtime's threads.
  static bool leftTasks();
  Session(const Session &) = delete;
  Session &operator=(const Session &) = delete;

  // Runs one cell: code, or a command such as `:type e` (`:help` lists
  // them). Not thread safe: Kernel serialises calls from other threads.
  CellResult execute(std::string_view cell);

  // A new session that starts with this one's definitions, their proofs and
  // the values of their states. What compiled modules and statics keep starts
  // again. The two share nothing, so they may be used on different threads.
  // Null while a task is running, whose states are its own.
  std::unique_ptr<Session> fork();

  // Changes the limits of the cells that follow.
  void setLimits(const Limits &limits);
  const Limits &limits() const;

  // Exports a definition to the host (ADR 0139, section 4): `declaration` is
  // the definition up to its `=`, with the contract the host relies on, which
  // the definition must meet. `address` is then a C function with the
  // signature docs/codegen.md gives, for any thread to call until it is
  // released or the session ends. A call runs the newest definition, and one
  // that changes must still meet the contract.
  CellResult exportFunction(std::string_view declaration, void *&address);
  bool exported(void *address) const;
  // Ends an export. False, and nothing happens, while a call of it is in
  // progress or if `address` is not one.
  bool release(void *address);

  // Ends the cell in progress, if there is one, as soon as it can. Any
  // thread may call it.
  void cancel();

  // Empties the environment. Cell numbers keep counting.
  void reset();

  // The names the environment defines, in the order they were defined.
  std::vector<std::string> names() const;

  // Whether `text` is a complete cell, or needs more lines: it ends inside
  // a bracket, a comment, a string or a quote, or with a token that must be
  // followed by more (`=`, an operator, `then`, `in`, ...). Front ends use
  // it to read multi-line cells.
  static bool isComplete(std::string_view text);

private:
  CellResult run(llvm::function_ref<CellResult(unsigned)> work);

  struct Impl;
  std::unique_ptr<Impl> impl_;
};

// A cell's events as text, the way `pia repl` prints them.
std::string render(const CellResult &result);

// What a cell's proof took, in a few lines: time, goals by status and
// method, and the slowest goals. Empty when the cell proved nothing. The
// MCP server adds it to every result; `pia repl` does not print it, since
// times differ between runs and its output is checked by the docs' tests.
std::string renderStats(const ProofStats &stats);

// A cell's events as JSON, the way `pia repl --json` and the MCP server
// return them (docs/repl.md, "JSON output").
lsp::Json toJson(const CellResult &result);
lsp::Json toJson(const Event &event);

} // namespace pia::repl

#endif // PIA_REPL_SESSION_H
