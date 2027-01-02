// Interface artifacts and imports across files (ADR 0039, step 2).
//
// `piac --emit=interface` writes one `.piai` file per interface a module
// declares. An artifact is Pia source in a canonical form: the module's
// header and the interface, with comments dropped and whitespace
// normalised, so a change that does not change the interface (a comment, a
// private item, a body) leaves it byte-identical. Its SHA-256 is the
// interface hash.
//
// An importer finds `import M.I` as `M.I.piai` on its interface path. Each
// function the interface lists becomes a bodyless item named `M.f`, which
// callers reach as `M.f` and are checked against: its body is in M.

#ifndef PIA_SYNTAX_INTERFACES_H
#define PIA_SYNTAX_INTERFACES_H

#include <functional>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <vector>

#include "syntax/Diagnostics.h"
#include "syntax/Embeds.h"
#include "syntax/Syntax.h"

namespace pia::syntax {

struct ModuleInit; // syntax/Init.h

struct InterfaceArtifact {
  std::string module;  // `Image.Png`
  std::string name;    // `Codec`
  std::string text;    // the canonical source

  // The text that is the interface, which its hash and witness name: the
  // text without its `@source` lines, since where a definition was written
  // is not part of what it means (#928), nor its `@imports` line, which
  // only says where the names its definitions use come from (#1383). Nor are
  // the marks that piac worked out, `@derived(...)`, part of it: an object
  // records those it was proved with one by one (ADR 0141).
  std::string identity() const;

  // For each function with such a mark, whether a call may keep each argument
  // that is not a plain number.
  struct Derived {
    std::string function; // `Image.Png.decode`
    unsigned param = 0;   // its position, from 0
    std::string name;
    bool kept = false;
  };
  std::vector<Derived> derived() const;

  // `Image.Png.Codec.piai`
  std::string fileName() const { return module + "." + name + ".piai"; }
};

// What a call may do to statics its caller holds (staticEffects).
struct StaticEffects {
  // By their full names, `M.type.static`.
  std::set<std::string> changes;
  std::set<std::string> reads; // may be among `changes` too
  bool reenters = false;
  // It runs a `spread`, where a task may stop and another run on the thread
  // (Pia.Task.Crew). No code of the caller's module runs that way, so only
  // what belongs to the thread or a lock is touched.
  bool spreads = false;
  // Whether it may keep the argument for each parameter that borrows from
  // `program`, by position (storedArguments).
  std::map<size_t, bool> keeps;
};

// The artifacts of the interfaces `program` declares, from the tokens of
// `source`, which `program` was parsed from. A program with interfaces
// needs a module header, which names them. `embeds` is consulted only when an
// interface explicitly exports an `@embed` binding (ADR 0070, section 5).
// `file`, the path `source` was read from, places each exported definition's
// tokens in an `@source` line, for importers' debug info; none without it.
// `init`, the module's init (syntax/Init.h), puts the init graph on the
// artifact's header and `@initialised(...)` on each exported function that
// needs a module initialised.
// `generated`, the items the program's metaprograms wrote (meta::Options),
// has the exported definitions that needsGenerated finds missing from the
// source; each is printed (syntax/Print.h), or refused if it cannot be.
// `effects` (staticEffects) puts `@changes(...)`, `@reads(...)` or `@reenters`
// on each exported function that may touch its caller's statics.
std::vector<InterfaceArtifact> interfaceArtifacts(
    const Node &program, std::string_view source, bool literate,
    Diagnostics &diags, const EmbedOptions *embeds = nullptr,
    const std::map<std::string, std::string> *trusted = nullptr,
    std::string_view file = {}, const ModuleInit *init = nullptr,
    const std::map<std::string, std::string> *oneTask = nullptr,
    const std::map<std::string, std::string> *impure = nullptr,
    const std::vector<NodePtr> *generated = nullptr,
    const std::map<std::string, StaticEffects> *effects = nullptr,
    const std::map<std::string, std::string> *blocking = nullptr);

// Whether an interface of `program`, as parsed, lists a function exported
// with its definition, such as a spec function, that the source does not
// define: one of the module's metaprograms writes it, so its artifact needs
// them run (#1863).
bool needsGenerated(const Node &program);

// Whether a definition that an interface of `program`, as parsed, exports may
// use an item that one of the module's metaprograms writes: it has a name that
// nothing in the source gives. interfaceArtifacts refuses it if the interface
// does not list the item, and needs them run to know (#2607). `builtin` says
// which names are a metaprogram's own (meta::isBuiltinName).
bool exportsUnknownNames(
    const Node &program,
    const std::function<bool(const std::string &)> &builtin);

// What each function an interface of `resolved` lists may do to statics of
// generic types (ADR 0120, section 2) that its caller holds, itself or
// through what it calls or drops (#1840): those it may change, and whether
// it may run code nobody can name, through a function reference or a box,
// which may change any. A caller holds a static's value in its own proof,
// which is stale after such a call. interfaceArtifacts marks the function
// `@changes("...")` and `@reenters` with them, and `@reads("...")` with those
// it only reads, so a function with no mark touches none. Read from the syntax
// tree, so it may say more than the function does; piac reports a function that
// does more than this says when it proves or compiles the module.
std::map<std::string, StaticEffects> staticEffects(const Node &resolved);

// The names of the definitions of `resolved` that may run code nobody can
// name, themselves or through what they call or drop: more than do, never
// fewer. Such code may come back to the module and use its state (#1892).
std::set<std::string> mayReenter(const Node &resolved);

// Whether the function `item` says `@allow(name)`.
bool allowsLint(const Node &item, std::string_view name);

// Whether an operator on a type calls the function `item`: `eq_t` and the
// other names an operator gives, taking a `t` (ADR 0064).
bool isOperatorFunction(const Node &item);

// The functions of `resolved`, a program after resolveImports, whose
// contracts may rest on a trusted item, each with the first such item
// (ADR 0098, section 5): an `assume`, an extern, a lowering, a generic's proof,
// an axiom of a theory no model proved, or an imported function its interface
// marks `@trusted`, in the function or in anything it uses, to a fixpoint. It
// reads only the syntax tree, before proving, so it is conservative: the
// verifier's classification of the module (classifyTrust) never finds a
// function trusted that this leaves out, which piac checks when it compiles.
// interfaceArtifacts marks each exported function listed here `@trusted`,
// so importers know which callee `ensures` they may optimise from.
// Marks `@generic` each entry of `program`'s interfaces whose only generic
// parameters are value parameters, `n` in `(v : row n) -> u8` (#2289). It is
// exported with its definition, as every generic is, but its own text does
// not say it is one: that takes the type `row`, which another module may
// define, so it is read from `resolved`, the program with its imports.
void markValueGenerics(Node &program, const Node &resolved);

std::map<std::string, std::string> trustedContracts(const Node &resolved);

// The functions of `resolved` that may call a foreign function not declared
// `@threadsafe`, or that may use module state, each with what it names to get
// there, found the same way.
// interfaceArtifacts marks each exported one `@one_task`, so an importer's
// spread may not call it (docs/concurrency.md, section 3).
std::map<std::string, std::string> oneTaskFunctions(const Node &resolved);

// The functions of `resolved` that may call any foreign function, or use
// module state or an atomic, so that two calls with the same arguments may
// differ (ADR 0069). interfaceArtifacts marks each exported one `@impure`,
// unless it is `@one_task`, which says as much, so an importer's generator may
// not call it and its proofs do not take two calls to give the same.
std::map<std::string, std::string> impureFunctions(const Node &resolved);

// The functions of `resolved` that may call a foreign function declared
// `@blocking`, but for those that wait, which piac refuses unless they say
// `@allow(blocking)`. interfaceArtifacts marks each exported one `@blocking`,
// so an importer's function that waits may not call it.
std::map<std::string, std::string> blockingFunctions(const Node &resolved);

// Whether an interface entry lists a module state, `let s : fixed t` (ADR
// 0144, section 2): others name it in contracts and never write it.
bool listsState(const Node &entry);

// The flag of the item that an importer has for such a state, `let M.s :
// mutable t`, beside `import from:M`.
inline constexpr const char *kForeignState = "foreign_state";

// Whether the function `item` is the one that the interface entry `entry` of
// its name lists. `overloaded` says whether others have its name.
bool meetsEntry(const Node &item, const Node &entry, bool overloaded);

// Gives `item`, which meets `entry`, the entry's contract in place of its own,
// over its own parameters' names.
void takeEntryContract(Node &item, const Node &entry);

// Whether `item`, a definition, says `@allow(blocking)`.
bool allowsBlocking(const Node &item);

// What `piac --emit=imports` prints, one item a line, for a build tool to
// order modules by (ADR 0138): `module M` if the program names itself, then
// `interface I` for each interface it writes an artifact of, then
// `import M.I`, or `import M.I trusting`, for each one it needs, all in the
// program's order. An `import T` of a theory it declares is not listed.
std::string importList(const Node &program, Diagnostics &diags);

// Replaces each `import M.I` with the items of `M.I.piai`, found in the
// first directory of `paths` that has it, and rewrites `M.f` in the
// program to name them. An `import T` of a theory the program declares is
// left for the theories (ADR 0036).
// `loaded`, if given, gets each artifact imported, for its witness symbol
// (docs/abi.md). An imported module's own imports, which its artifact's
// `@imports` line lists, come in for its definitions alone, from `paths`
// or `depPaths` (#1383): the program cannot name them.
// `files`, if given, keeps what was read for the next call, so a session
// that resolves its imports with every cell goes on seeing the interfaces
// it began with.
using InterfaceFiles = std::map<std::string, std::string>; // by path
void resolveImports(Node &program, const std::vector<std::string> &paths,
                    Diagnostics &diags,
                    std::vector<InterfaceArtifact> *loaded = nullptr,
                    const std::vector<std::string> &depPaths = {},
                    InterfaceFiles *files = nullptr);

// The bitcode of the modules that `imported` came from and of all that those
// import: `<Module>.bc` in the first directory of `paths` that has it, beside
// `<Module>.imports`, as a download's library has them (ADR 0138, decision
// 7). A module with none there is left out.
std::vector<std::string>
importedBitcode(const std::vector<InterfaceArtifact> &imported,
                const std::vector<std::string> &paths);

// The text of a definition an import brought in with its body, a generic
// function, spec function or concept, by its qualified name `M.f`, as its
// interface artifact has it, or empty. Its nodes in the program are placed
// at the import, so a pass that reads a definition's tokens, as boxes over
// a concept do (ADR 0046), reads them from here. It outlives the program,
// as one of the current Compilation's notes.
std::string importedDefinitionText(const std::string &qualified);

// The definitions an imported module's artifact marks `@comptime`, by
// module: the ordinary functions its exported metaprograms call, and what
// they reach, named through the module (`M.f`). The importer's program
// keeps only their declarations; compile-time calls compile these (ADR
// 0097). Filled by resolveImports, in the current Compilation.
std::map<std::string, std::vector<NodePtr>> &comptimeDefinitions();

// A definition that takes its contract from an interface (ADR 0077):
// `program.kids[item]`, which `entry`, an item of `iface`, lists. The
// entry's clauses name the parameters as `rename` maps them, from the
// interface's names to the definition's; a name it leaves out is the same.
struct InheritedContract {
  size_t item = 0;
  const Node *iface = nullptr;
  const Node *entry = nullptr;
  std::map<std::string, std::string> rename;
};

// The definitions of `program` that state no contract and take one from an
// interface of the file, reporting the ones that cannot take one. With
// `listed`, every definition that an interface lists, whatever either states.
std::vector<InheritedContract> inheritedContracts(const Node &program,
                                                  Diagnostics &diags,
                                                  bool listed = false);

// The annotations of the parameters of `entry`, a function's.
std::vector<const Node *> domainsOf(const Node &entry);

// Gives each function that an interface of this file lists, and whose
// definition states no contract, that interface's contract, with its
// parameters renamed to the definition's (ADR 0077). The definition is then
// proved against it, and callers in the module use it, as if it had been
// written there. A `decreases` measure alone is not a contract.
void inheritInterfaceContracts(Node &program, Diagnostics &diags);

// Whether `n` says that a function may run code nobody can name: `@reenters`,
// or `@suspends`, since other tasks run while it waits (#78).
bool isReenters(const Node &n);

// The functions that interfaces list as `@suspends` (#77). Overloads of one
// name are told apart by the types of their parameters (#2197).
class Suspending {
public:
  Suspending() = default;
  // The same for the entries of another mark, such as `@generic`.
  explicit Suspending(std::string mark) : mark_(std::move(mark)) {}

  void add(const Node &iface);
  // Whether an entry of this name says `@suspends`.
  bool any(const std::string &name) const { return entries_.count(name) != 0; }
  // Whether every entry of this name does.
  bool all(const std::string &name) const {
    return any(name) && plain_.count(name) == 0;
  }
  // Whether the entry that the definition `def` meets does.
  bool has(const Node &def) const;

private:
  std::string mark_ = "suspends";
  // The parameters' types of each entry that does, by name.
  std::map<std::string, std::set<std::string>> entries_;
  std::set<std::string> plain_;
};

// Brings every transparent ("shown") type definition (`let T = type ...`) from
// the module's claimed interfaces into `program` when the module body does not
// already define `T` (#602). Abstract types (`let T : type`) still require a
// concrete definition in the module body. Returns true if any type was added.
// Idempotent.
bool inheritInterfaceTypes(Node &program, Diagnostics &diags);

}  // namespace pia::syntax

#endif  // PIA_SYNTAX_INTERFACES_H
