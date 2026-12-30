// IRGen: lowers the scalar subset of Pia to the pia and pia_contract
// dialects (milestone M4). docs/irgen.md describes the lowering.

#ifndef PIA_IRGEN_IRGEN_H
#define PIA_IRGEN_IRGEN_H

#include <map>
#include <set>
#include <string>
#include <string_view>
#include <vector>

#include "mlir/IR/BuiltinOps.h"
#include "mlir/IR/MLIRContext.h"
#include "mlir/IR/OwningOpRef.h"
#include "sema/State.h"
#include "syntax/Diagnostics.h"
#include "syntax/Embeds.h"
#include "syntax/Interfaces.h"
#include "syntax/Syntax.h"

namespace pia::irgen {

// Loads every dialect IRGen emits into `ctx`.
void loadDialects(mlir::MLIRContext &ctx);

// Lowers a parsed program. Returns null and reports to `diags` if the
// program is outside the subset or ill-typed. `filename` goes into the
// ops' locations.
struct Options {
  // `piac --explain-overloads=file:line`: each call of an overloaded or
  // generic function on this line (0 for none) explains which candidates
  // it had, which it removed and why, and which it chose (ADR 0035).
  unsigned explainLine = 0;
  std::vector<syntax::Diagnostic> *explanations = nullptr;
  // The program's text, which a box over a concept reads its
  // requirements' contracts from (ADR 0046).
  std::string_view source;
  // The triple code is generated for, which picks the model of the
  // built-in theory `Target` (ADR 0049); empty for the host's.
  std::string triple;
  // Values the build gives the target's model in place of its own, as
  // `piac --heap-bytes` sets `heap_bytes` (#1375).
  std::map<std::string, int64_t> targetValues;
  // Hermetic lookup options for `@embed(file = ...)` (ADR 0070).
  syntax::EmbedOptions embeds;
  // If non-null, populated with every resolved `@embed` blob in source order
  // so codegen can emit them directly as LLVM ConstantDataArrays.
  std::vector<syntax::EmbeddedBlob> *resolvedEmbeds = nullptr;
  // `piac -g` (#658): name the op or block argument that holds each
  // local's value, with its Pia type, for codegen's debug info. See
  // `debugName` in Gen.cpp for the location's shape.
  bool debugNames = false;
  // With debugNames, also say where a local takes a value computed before,
  // as `m <- b` does, by an op (`debugPlace` in Gen.cpp).
  bool debugPlaces = false;
  // The same for optimised code, told in the function's location, which
  // changes no code (`debugSet` in Gen.cpp).
  bool debugSets = false;
  // Functions that get a C entry point under their own name, as `main`
  // does: the callers of `piac --test`'s run cases (ADR 0093).
  std::vector<std::string> entryPoints;
  // Whether `main` is the program's entry point. Under `piac --test` it is
  // a function like the others: the harness has the `main` that C runs.
  bool exportMain = true;
  // Functions whose `ensures` is checked by running, though C never calls
  // them: the ones a property's harness calls on the values it drew (ADR
  // 0101). In a build with any, `pia_test_holds e` and `pia_test_show
  // name v` are the harness's own operations, and `ensures pia_test_kept e`
  // is a clause that is proved and not run: what the harness needs of a
  // container to give it back.
  std::vector<std::string> checked;
  // The module that `piac --test` runs, not the one it proves: a theory's
  // sorts and functions are those of its `@reference` model, which have
  // values (ADR 0101, section 5), and `pia_test_as p q` is q, not p.
  bool runsModels = false;
  // `piac --verify-only`'s selections. An imported generic's definition
  // check only lets its instances be proved by its module's proof, so it
  // is skipped when no selection can reach the generic (#1423).
  std::vector<std::string> verifyOnly;
  // The module's state (ADR 0120), from sema::moduleState: an entry
  // wrapper (flag `state_entry:`) binds each state it names to its global.
  const sema::ModuleState *moduleState = nullptr;
  // Checks an imported generic's definition only once an instance of it is
  // made. Its own module proved it, and the check here only lets instances
  // be discharged by that proof (#1783).
  bool checkImportsOnUse = false;
  // The same, but only in a file that defines no generic of its own,
  // whose definition checks need the imported proofs first (#1803).
  bool checkImportsOnUseWithoutGenerics = false;
  // What the module's interfaces say of each function they list
  // (syntax::staticEffects), which IRGen holds the functions to: here, what
  // a call keeps (ADR 0141).
  const std::map<std::string, syntax::StaticEffects> *keeps = nullptr;
  // If non-null, filled with the marks of other modules' functions, worked
  // out by piac and not promised, that the program is accepted by: the
  // function, its parameter by position and name, and where first.
  struct ReliedMark {
    std::string param;
    syntax::SourceLoc at;
  };
  std::map<std::pair<std::string, unsigned>, ReliedMark> *relied = nullptr;
  // If non-null, filled with the assertions of `writable x` or `readable x`
  // alone in the program's own functions, by where they stand (ADR 0141,
  // section 3).
  struct Asserted {
    syntax::SourceLoc at;
    std::string name; // of what it asks about, or empty
    bool readable = false;
    // In each function made of the one that it is in: whether nothing gave the
    // memory to another holder, so that nothing depends on it, and whether that
    // function itself had the memory made.
    bool needless = true, fresh = true;
  };
  std::map<uint32_t, Asserted> *asserted = nullptr;
  // Statics of generic types (ADR 0120, section 2) are threaded one buffer
  // per instance, and which instances a function reaches depends on the
  // type arguments of its calls, which only IRGen deduces. So piac runs
  // IRGen twice: the first run fills `collect` with what each function
  // names and calls, `close` takes the closure, and the second reads it
  // as `footprints`.
  struct StaticFootprints {
    struct Instance {
      std::string family;
      std::vector<mlir::Type> args;
    };
    // What each applied type in an instance's arguments was made from. A
    // type's fields can differ between two runs, as the frame of a function
    // that waits has its slots only once a run has found them, so a run
    // makes the instance's types again from its own (IRGen's typeNow).
    struct Applied {
      std::string generic;
      std::vector<mlir::Type> args;
    };
    std::map<const void *, Applied> applied; // by the type's opaque pointer
    std::map<std::string, std::map<std::string, Instance>> direct;
    std::map<std::string, std::set<std::string>> calls;
    // The functions that may run code nobody can name, themselves and
    // through their calls: through a reference or a box, or on another
    // stack (`@reenters`). It may come back to any static.
    std::set<std::string> directReenters, reenters;
    // The families that each function may change without taking their
    // buffers, itself and through its calls: an imported function's
    // `@changes` (#1840), which binds the globals of its own instances.
    std::map<std::string, std::set<std::string>> directChanges, changes;
    // The instances each function assigns, itself and through its calls.
    std::map<std::string, std::set<std::string>> directWrites, writes;
    // `writes`, but for what only code that comes back may do.
    std::map<std::string, std::set<std::string>> assigned;
    std::map<std::string, std::map<std::string, Instance>> footprint;
    // The states a lambda captures, `[inout count]`: its closure holds
    // their buffers, so its calls do not reach them for its caller.
    std::map<std::string, std::set<std::string>> captured;
    // The functions that step a task, which bind the statics its code takes,
    // so a call of one says nothing of them but that it `reenters`.
    std::set<std::string> binds;
    void close();
    // Of the functions `names`, by the wrapped ones' prefixed names, those
    // with no overload, but for instances of a generic, that reaches one.
    // `rerun` is set when an instance of such a name does: its symbol
    // changes with the name, so the first run must be made again.
    std::set<std::string> unreached(const std::set<std::string> &names,
                                    bool &rerun) const;
  };
  StaticFootprints *collect = nullptr;
  const StaticFootprints *footprints = nullptr;
  // A program with `view e` boxes (ADR 0105, views as boxes) is also run
  // twice: the first run records each type `widen` boxes as a view, with
  // its box, `box_view_<e>`, the bytes it takes in a box's line (-1 when
  // it cannot be held there), and where it is first widened. A view too
  // large for the line spills to the heap, and its `widen` returns a
  // result, which only the second run knows.
  struct ViewWiden {
    std::string box, type;
    int64_t bytes = -1;
    // It holds a container by loan, `src : borrowed c`.
    bool lent = false;
    syntax::SourceLoc at;
  };
  std::vector<ViewWiden> *viewWidens = nullptr;
  // The first run over boxes also records each type boxed as a concept
  // whose value something is dropped with: its own drop, or a field's
  // (ADR 0072, section 3). The second run's descriptor drops it.
  std::set<std::string> *droppedInBoxes = nullptr;
};

mlir::OwningOpRef<mlir::ModuleOp> generate(const syntax::Node &program,
                                           std::string_view filename,
                                           mlir::MLIRContext &ctx,
                                           syntax::Diagnostics &diags,
                                           const Options &options = {});

// Which instances of its module's generic states each function of `program`
// reaches (ADR 0120, section 2), found by a first run of `generate` in `ctx`,
// for the `footprints` of the run whose IR is used. They hold types of `ctx`,
// so that run is in `ctx` too. An entered function that reaches no state loses
// its wrapper.
void findFootprints(syntax::Node &program, std::string_view filename,
                    mlir::MLIRContext &ctx, const Options &options,
                    const sema::ModuleState &state,
                    Options::StaticFootprints &footprints);

}  // namespace pia::irgen

#endif  // PIA_IRGEN_IRGEN_H
