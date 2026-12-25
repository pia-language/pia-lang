#ifndef PIA_IRGEN_REFINEMENTS_H
#define PIA_IRGEN_REFINEMENTS_H

#include <string>
#include <vector>

#include "syntax/Diagnostics.h"
#include "syntax/Syntax.h"

namespace pia::irgen {

// A type that implements a sort of a theory (ADR 0102, section 5), for the
// trust report and the certificate.
struct Refinement {
  std::string type; // `table`
  std::string sort; // `Hpack.table`
  syntax::SourceLoc loc;
  struct Operation {
    std::string name;     // `Hpack.insert`
    std::string function; // the function that implements it
    // Its contract is trusted, since it is C (`= extern "..."`).
    bool foreign = false;
  };
  std::vector<Operation> operations;
  std::vector<std::string> specOnly; // those marked `@spec_only`
};

// Whether a type or a function of `program` says that it implements a
// theory, with `@refines` or `@implements`.
bool hasRefinements(const syntax::Node &program);

// What the obligation of `function` for the theory function `operation` is
// called in the goal report.
std::string implementsClaim(const std::string &function,
                            const std::string &operation);

// `let table = type { ... } @refines(Hpack.table, view)`: values of `table`
// stand for the sort `Hpack.table`, each for the one `view` gives.
//
// For each function of the theory that takes or returns the sort, this
// finds the functions that implement it, those marked
// `@implements(Hpack.insert)` and the one of the same name, and adds the
// commuting square to the postconditions of each: `view result =
// Hpack.insert (view t) h` for one that returns a table, over `old t` and
// the new `t` for one that updates it, and in the `Ok` case alone for one
// that can fail. IRGen proves it like any other postcondition, and callers
// may use it. A theory function that nothing implements is an error unless
// the theory marks it `@spec_only`. The attributes are removed.
//
// Runs before `flattenTheories`, while a theory's members have their own
// names. What a module imports was checked where it is defined.
std::vector<Refinement> expandRefinements(syntax::Node &program,
                                          syntax::Diagnostics &diags);

} // namespace pia::irgen

#endif // PIA_IRGEN_REFINEMENTS_H
