// Module inits and their order (ADR 0033, ADR 0120 section 5; issues #101
// and #102).
//
// A module has an init when one of its states gets an initial value
// computed when the program starts, or when it defines an `@init`
// function, `let setup () : result unit e @init = ...`, which runs once
// after the initial values, may write the module's state and may fail.
//
// A function that reads such a module's state needs the module
// initialised. This file finds which modules each function needs, from
// the syntax tree after imports are resolved, the way trustedContracts
// finds trusted items: an imported function carries the modules it needs
// as `@initialised("Clock", "Log")` in its interface, and a local one
// needs what it reads and what it calls need. The init's own dependency
// set is what its initial values and its `@init` function need, and each
// module in it must be one the module imports, or the init could run
// before it.
//
// An artifact's header carries the init graph of the module and of every
// module below it, one `@init("Log", after = "Clock", error = "oom")` per
// module with an init, so the module that defines `main` knows every init
// in the program, from its imports alone, and runs them in a topological
// order whose ties go by module name.

#ifndef PIA_SYNTAX_INIT_H
#define PIA_SYNTAX_INIT_H

#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "syntax/Diagnostics.h"
#include "syntax/Interfaces.h"
#include "syntax/Syntax.h"

namespace pia::syntax {

// One module's init in the program's init graph.
struct InitEntry {
  std::string module;
  std::vector<std::string> after; // the modules it needs first, sorted
  std::string error;              // its `@init`'s error type, or empty
  bool drops = false;             // it has state to drop at exit, after `main`
  bool operator==(const InitEntry &o) const {
    return module == o.module && after == o.after && error == o.error &&
           drops == o.drops;
  }
};

struct ModuleInit {
  std::string module; // empty for a file without a header
  SourceLoc loc;      // where errors about the init point
  // Whether the module has an init: a state whose initial value is
  // computed when the program starts, or an `@init` function.
  bool has = false;
  std::string setup; // the `@init` function's name, or empty
  std::string error; // its error type as written, or empty
  // The states whose initial values are computed when the program starts,
  // in the order they are defined.
  std::vector<std::string> dynamic;
  // The states whose type has a drop, `drop (x : moved t)`, in the order
  // they are defined: at exit they are dropped in reverse (ADR 0033).
  std::vector<std::string> drops;
  std::map<std::string, std::string> dropFns; // state -> its drop's name
  // The modules the init needs initialised first.
  std::vector<std::string> after;
  // The modules each local function needs initialised, its own included,
  // for the ones that need any.
  std::map<std::string, std::vector<std::string>> needs;
  // Every init below the module, from its imports' artifacts, by name.
  std::vector<InitEntry> imported;

  InitEntry own() const { return {module, after, error, !drops.empty()}; }
  // The graph the module's artifact publishes: `imported` and, if it has
  // an init, its own entry.
  std::vector<InitEntry> graph() const;
};

// Whether `n`, a state's initial value, is a constant its global starts as,
// so no init computes it: a literal, or a constructor or a record of
// constants. A plain name may be a function of no parameters, so it is not.
bool constantState(const Node &n);

// Whether `item` is a state of atomic cells, `let hits : atomic u64 =
// atomic_new 0`, or a table of them, `let box.inbox (t : type) : [atomic u64;
// 16] = zeros` (ADR 0132, section 9). Every thread may use one at once.
bool cellsItem(const Node &item);

// The init entries an artifact's header lists.
std::vector<InitEntry> initEntries(const Node &header);

// The module's init, its dependency set and what each function needs.
// `resolved` is the program after resolveImports, before its states are
// rewritten, and `imported` the artifacts that resolved it. Reports an
// init that reaches a module it does not import, an `@init` that is not
// one function of no parameters returning `unit` or `result unit e`, a
// second `@init`, and a cycle in the graph.
ModuleInit moduleInit(const Node &resolved,
                      const std::vector<InterfaceArtifact> &imported,
                      Diagnostics &diags);

// The order the inits of `graph` run in: a topological order of its
// `after` edges, ties broken by module name. A module named in `after`
// that has no entry has no init, and is skipped. On a cycle, returns
// nothing and fills `cycle` with it, first module repeated at the end.
std::optional<std::vector<std::string>>
initOrder(const std::vector<InitEntry> &graph, std::vector<std::string> &cycle);

// The header attributes of an artifact: one `@init(...)` per entry.
std::string initHeaderText(const std::vector<InitEntry> &graph);

// The mark an exported function's entry gets, `@initialised("A", "B")`.
std::string initialisedMark(const std::vector<std::string> &modules);

// The names of the functions each module exports for the launch to call:
// its init, and its drop at exit when it has state to drop.
inline constexpr const char *kModuleInitName = "__pia_module_init";
inline constexpr const char *kModuleDropName = "__pia_module_drop";

} // namespace pia::syntax

#endif // PIA_SYNTAX_INIT_H
