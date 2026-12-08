#ifndef PIA_VERIFY_OPAQUE_H
#define PIA_VERIFY_OPAQUE_H

#include <optional>

#include "z3++.h"

namespace pia::verify::solve {

// A query's assertions with every array that the query only passes around
// made a value of an uninterpreted sort (#1006, #1092). Such an array is a
// constant that is never read, written or compared but with `=` to another
// one, and is only an argument of spec functions in places where every
// argument is one: the state of a lower layer, such as a container's
// allocators, which the caller's goals only reason about through that
// layer's spec functions. Z3 must decide for each pair of array terms
// whether they are equal before it can give a model, and the pairs grow
// with the square of the arrays: a failed goal after a few calls on a map
// with three heaps drowned in 15,000 extensionality axioms and 5 GB, where
// the opaque values give the counterexample at once.
//
// Equisatisfiable: an array sort here has at least 2^256 values, more than
// any model of the opaque sort needs, so a model of either query gives one
// of the other. A proof of the result is a proof of the query, and a model
// of it a counterexample. Empty when fewer than 32 arrays qualify, or when
// the query has a lambda, so every other query is solved exactly as before.
std::optional<z3::expr_vector> opaqueArrays(z3::context &ctx,
                                            const z3::expr_vector &assertions);

} // namespace pia::verify::solve

#endif // PIA_VERIFY_OPAQUE_H
