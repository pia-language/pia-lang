// State in the REPL (ADR 0031, "State"): a top-level
//
//   let count : mutable u32 = 0
//     invariant count <= 100
//
// is a value that persists between cells. The session keeps its storage,
// and the verifier sees it as what it is: every definition that uses the
// state, directly or through a call, takes it as a `borrowed inout mutable`
// one-element buffer, so the existing proofs about buffers, calls and `old`
// apply unchanged. Each such definition also requires the invariant and
// ensures it, and one that never writes the state ensures it is unchanged.
// The item lists the states it takes (`statesTaken`), and IRGen adds their
// buffers after its written parameters and passes them at each call, as it
// does a static's, so neither overload resolution nor a concept counts them.
//
// The rewrite relies on the no-shadowing rule (ADR 0022): a name that is a
// state's name means the state wherever it appears.

#ifndef PIA_SEMA_STATE_H
#define PIA_SEMA_STATE_H

#include <cstdint>
#include <functional>
#include <map>
#include <set>
#include <string>
#include <vector>

#include "syntax/Init.h"
#include "syntax/Syntax.h"

namespace pia::sema {

// The hidden function whose body is a state's initial value, and which
// proves that value meets the invariant.
inline constexpr const char *kInitPrefix = "__pia_init_";
// The hidden function that proves that the initial values of a state and of
// the others its invariant names meet that invariant together.
inline constexpr const char *kMeetPrefix = "__pia_meet_";
// The hidden function that proves that the invariant an interface publishes of
// a state follows from those its module keeps.
inline constexpr const char *kShownPrefix = "__pia_shown_";
// The flag of an 'assume' that piac made and has a proof for.
inline constexpr const char *kDerivedFlag = "derived";

struct StateDecl {
  std::string name;
  syntax::NodePtr type;      // the element type, without `mutable`
  syntax::NodePtr invariant; // null for none
  // The other states of its module that its invariant names (ADR 0144, section
  // 2). A function that takes this one takes them too, and one that writes one
  // of them takes this one.
  std::vector<std::string> others;
  syntax::SourceLoc loc;
  // Its initial value names `old <name>`: the value of the definition it
  // replaces, which its `__pia_init_` function then takes as a buffer, under
  // the old invariant, and migrates to the new type and invariant.
  bool migrates = false;
  // In a module (ADR 0120): the initial value's scalars, when it is a
  // literal, and the invariant over `name.[0]`, for the entry wrappers.
  std::vector<int64_t> init;
  syntax::NodePtr entryInvariant;
  // Its initial value is computed when the program starts (ADR 0033): the
  // global starts as zero, and `main`'s entry wrapper stores the value of
  // its `__pia_init_` function before anything reads it.
  bool dynamic = false;
  // Each thread has its own (`@per_thread`, ADR 0132, section 7), whose
  // initial value is a constant: `init`, or `initExpr`'s fields.
  bool perThread = false;
  // Several threads may use it, one at a time (`@locked`, ADR 0132, section
  // 9): a function that names it has a wrapper that holds its lock.
  bool locked = false;
  syntax::NodePtr initExpr;
  // A state that another module's interface lists (ADR 0144, section 2). It
  // has no bytes here: it says what the other module's state holds, and only
  // calls into that module move it.
  bool foreign = false;
  // An interface of this module lists it.
  bool listed = false;
};

// Whether the state or static `item` carries `@<mark>` after its type.
bool stateMark(const syntax::Node &item, std::string_view mark);

struct StateUse {
  std::vector<StateDecl> states; // in the order they are defined
  // The states each rewritten definition takes, in that order; those of
  // every overload of the name.
  std::map<std::string, std::vector<std::string>> uses;
  // Definitions written with `()` that now take only states.
  std::set<std::string> unitFns;
  // This program's functions that an imported generic names, as it names
  // those that meet a requirement of a concept. Which of them it calls, only
  // the types say, so what they use is threaded (addThreadedStates).
  std::set<std::string> required;
};

// The states rewriteState found `item` to take, in the order of their
// buffers. They are kept in the flags of its parameter list, `count,last`, or
// of the type of a concept's requirement.
std::vector<std::string> statesTaken(const syntax::Node &item);
// The `@locked` states whose locks `item`, a wrapper, holds, in the order it
// takes them.
std::vector<std::string> statesLocked(const syntax::Node &item);

// Makes the state `name` in `n` the value in its buffer, `name.[0]`, as it is
// in the contract of a wrapper.
void stateToValue(syntax::NodePtr &n, const std::string &name);

// Whether `item` is a state: a `let` with no parameters whose annotation
// says `mutable`.
bool isStateItem(const syntax::Node &item);
// Whether an item is a static of a generic type that came with an imported
// interface (ADR 0120, section 2): `let M.box.cache (t : type) : mutable
// ...`, flagged `from:M`.
bool isImportedStatic(const syntax::Node &item);

// Replaces each state item in `program` by its `__pia_init_` function, and
// rewrites every definition that uses a state. `extra` are definitions kept
// outside the program (the old versions of replaced ones), rewritten the
// same way. Errors (an invariant on a definition that is not a state, a
// state's initial value that uses state) go to `errors` as (loc, message).
// Only a state for which `isNew` holds gets an `__pia_init_` function: the
// others keep the value they have.
StateUse
rewriteState(syntax::Node &program, const std::vector<syntax::Node *> &extra,
             const std::function<bool(const syntax::Node &)> &isNew,
             std::vector<std::pair<syntax::SourceLoc, std::string>> &errors);

// Module state in a compiled program (ADR 0120, step 1). After
// rewriteState, every function that takes states and is entered from
// outside the module (`main`, or one an interface lists) is renamed
// `__pia_stateful_<name>`, with its calls, and a wrapper under its old
// name, with its old parameters and contract, binds each state's global
// and calls it. The wrapper item carries the flag `state_entry:<a,b>`,
// naming the states IRGen binds before its body; IRGen assumes each
// state's invariant there, the module invariant every function keeps.
// A static of a generic type (ADR 0120, section 2), `let box.cache (t :
// type) : mutable T invariant P = e`: one state per instance. Each use,
// `box.cache X`, becomes `n.[0]` where `n` is a Name with the flag
// `static_ref`, the family's name as its text, and the type arguments as
// its kids. IRGen threads one buffer per instance (its key is
// `box.cache<X>`), since only it knows the type arguments of a call.
struct StaticFamily {
  std::string name;
  // The module that owns an imported family, whose functions alone name
  // it; "" for this module's own.
  std::string module;
  std::vector<std::string> params;
  syntax::NodePtr type;      // the element type, over `params`
  syntax::NodePtr invariant; // null for none; its uses are at `params`
  std::vector<int64_t> init;
  // A constant initial value that is not a literal, such as `None` or a
  // record of literals, laid out by IRGen at each instance; null for a
  // literal, whose scalar is `init`.
  syntax::NodePtr initExpr;
  syntax::SourceLoc loc;
  // A module state (addThreadedStates): a family of one instance, with no
  // type arguments, whose key is its name.
  bool isState = false;
  bool perThread = false; // as StateDecl's
};

inline constexpr const char *kStaticRefFlag = "static_ref";

// Module state made of atomic cells (ADR 0132, section 9): `let hits : atomic
// u64 = atomic_new 0`, or a table, `let box.inbox (t : type) : [atomic u64;
// 16] = zeros`, one for each instance. Any thread may use its cells at once,
// and what one holds is known only as an atomic operation reads it. So no
// function takes such a state: a use names the global where it stands, a Name
// with the flag `cells_ref` whose kids are the type arguments.
struct CellState {
  std::string name;
  std::string module; // the module that owns an imported one, else ""
  std::vector<std::string> params;
  syntax::NodePtr cell;  // the cells' type, `atomic u64`
  uint64_t count = 1;    // how many
  bool table = false;    // written `[atomic u64; n]`, and not one cell
  syntax::NodePtr first; // what a single cell holds at the start
  syntax::SourceLoc loc;
};

inline constexpr const char *kCellsRefFlag = "cells_ref";

// Takes the states of cells out of `program`, and flags their uses.
// `declared` are this module's own statics, as rewriteStatics takes them.
std::map<std::string, CellState>
takeCells(syntax::Node &program, const std::set<std::string> &declared,
          std::vector<std::pair<syntax::SourceLoc, std::string>> &errors);

// On an `ensures` that a function has for the state it takes, not as
// written: its proof keeps it, and a run of a test does not check it.
inline constexpr const char *kStateClauseFlag = "state_clause";

// On a `let` that piac makes to ask what a call changes (the lint
// redundant_call): it names what a state is before the call, of any type that
// has an equality, a theory's sort included. On an `assert`, that the state is
// the same after the call: what follows does not assume so.
inline constexpr const char *kStateBefore = "state_before";

struct ModuleState {
  StateUse use;
  std::map<std::string, const StateDecl *> states; // by name
  std::map<std::string, StaticFamily> families;    // by name
  std::map<std::string, CellState> cells;          // by name
  // The functions given a wrapper only because they may reach a family.
  std::set<std::string> maybeWrapped;
};

// Fills `ms.states` from `ms.use`, with each state's invariant over its
// buffer.
void indexStates(ModuleState &ms);
// Names do not always say which states a function uses: a drop is called
// where a value goes out of scope (#1792), only the types of a call's
// arguments say which overload it means (#1767), and only those of an
// operator's operands which type's function it calls. So each state that such
// a function of `program` uses is threaded as a static is,
// as a family of `ms`, for IRGen's first run to find what reaches it.
// So is one that a function of `reentering` (syntax::mayReenter) uses: the
// code it runs may come back and use the state, so IRGen lends it at each
// call that may, as it lends a static (#1892).
void addThreadedStates(const syntax::Node &program,
                       const std::set<std::string> &reentering,
                       ModuleState &ms);

// The program's statics (ADR 0120, section 2), `let type.name` items, of
// which `declared` names its own, read before imports add their `M.f`
// items. A static of a plain type becomes one name, which rewriteState then
// treats as a state. Each generic one is returned by name, its item replaced
// by the `__pia_init_` function that proves its initial value and its uses
// by `static_ref` names.
std::map<std::string, StaticFamily>
rewriteStatics(syntax::Node &program, const std::set<std::string> &declared,
               std::vector<std::pair<syntax::SourceLoc, std::string>> &errors);

// Adds `invariant pred` to every loop in `body`, or, given `calls`, to those
// that name something it picks. With `spreads`, to every such spread too, whose
// iterations take the steps of one state among them (ADR 0144, section 3).
void addLoopInvariant(
    syntax::Node &body, const syntax::Node &pred,
    const std::function<bool(const std::string &)> &calls = {},
    bool spreads = false);

// Flags an invariant that the compiler gave a spread, which takes none of the
// program's own.
inline constexpr const char *kSpreadKeeps = "spread_keeps";

// Takes out of the loops in `body` the invariants that rewriteState added to
// say that one of `states` is unchanged.
void eraseLoopFrames(syntax::Node &body, const std::set<std::string> &states);

inline constexpr const char *kStatefulPrefix = "__pia_stateful_";

// A function that names a `@locked` state (ADR 0132, section 9) is renamed so,
// `__pia_locked_2_take`, behind a wrapper of its old name that holds the
// state's lock around it. The number tells overloads apart, since each has
// locks of its own.
inline constexpr const char *kLockedPrefix = "__pia_locked_";

// The `@changes(...)` of a function, of its interface entry or of a concept's
// requirement, or null.
const syntax::Node *changesMark(const syntax::Node &item);

// Whether a concept's requirement says what a call does to states (ADR 0144,
// section 2): it has a `@changes`, or its contract names a state and it has
// none, so that a call changes no state that an interface lists.
bool speaksOfStates(const syntax::Node &requirement);

// What an assignment writes, or part of: the `s` of `s.f <- e`. Null for any
// other node.
const syntax::Node *assignedPlace(const syntax::Node &n);

// The name that the program gave what is `name` behind a wrapper.
std::string_view behindWrapper(std::string_view name);

// The flag of that wrapper, with the states whose locks it holds.
inline constexpr const char *kStateLocks = "state_locks:";

// `statics` names the program's own `let type.name` items (ADR 0120,
// section 2), read before imports add their `M.f` items.
// `init` is the module's init (syntax::moduleInit), or null: a module with
// one exports `__pia_module_init`, which stores the initial values computed
// at run time and runs its `@init`, and `main` gets the launch, which runs
// every init in order before it (ADR 0033). `entries` are more functions
// entered from outside, as `piac --test`'s harness enters a case's caller.
ModuleState
moduleState(syntax::Node &program, const std::set<std::string> &statics,
            const syntax::ModuleInit *init,
            std::vector<std::pair<syntax::SourceLoc, std::string>> &errors,
            const std::vector<std::string> &entries = {});

// Takes away the wrappers of `names`, of a module's `maybeWrapped`, which
// reach no state, and gives the functions behind them their names back.
void dropWrappers(syntax::Node &program, const std::set<std::string> &names);

// Takes away the wrappers of `names`, of a module's `maybeWrapped`, which
// reach no state, and gives the functions behind them their names back.
void dropWrappers(syntax::Node &program, const std::set<std::string> &names);

} // namespace pia::sema

#endif // PIA_SEMA_STATE_H
