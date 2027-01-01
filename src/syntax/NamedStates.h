// States with a name of their own (ADR 0144, section 3): `let line (id : int)
// : mutable Chan.chan = Chan.empty` is one state for each integer. The parser
// makes it one plain state, `line : mutable #names Chan.chan`, which holds the
// value of every name at once and which no code sees. What a program says of
// it becomes operations on that value here, before states are rewritten.

#ifndef PIA_SYNTAX_NAMEDSTATES_H
#define PIA_SYNTAX_NAMEDSTATES_H

#include "syntax/Syntax.h"

namespace pia::syntax {

class Diagnostics;

// The type of such a state, a TypeName with the type of one name's value.
inline constexpr const char *kNamesType = "#names";
// What one name's state holds: `#names_at line k`.
inline constexpr const char *kNamesAt = "#names_at";
// The states with that of one name changed: `#names_put line k v`.
inline constexpr const char *kNamesPut = "#names_put";
// The states where each name's holds the same: `#names_fill v`.
inline constexpr const char *kNamesFill = "#names_fill";
// A name that no state has: `#names_fresh line__pia_used`, of `fresh line`.
inline constexpr const char *kNamesFresh = "#names_fresh";
// After a state's name: the state that says which names were given a value,
// which `unused k` reads.
inline constexpr const char *kUsedSuffix = "__pia_used";

// The flag of a clause made for `@changes(line k)` that a loop which may change
// `line` keeps too.
inline constexpr const char *kLoopClause = "loop_clause";

// The type of a state with names whose values are `value`.
NodePtr namesType(NodePtr value);

// Gives each state with names in `program` its record of the names used, and
// rewrites `line k`, `line k <- v`, `unused k` and `@changes(line k)`. Doing it
// again changes nothing.
void takeNamedStates(Node &program, Diagnostics &diags);

} // namespace pia::syntax

#endif // PIA_SYNTAX_NAMEDSTATES_H
