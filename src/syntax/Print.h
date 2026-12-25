// An item as Pia source, for one no source spells: a definition that a
// metaprogram wrote, which its module's interface exports with its body
// (ADR 0039, #1863).

#ifndef PIA_SYNTAX_PRINT_H
#define PIA_SYNTAX_PRINT_H

#include <optional>
#include <set>
#include <string>

#include "syntax/Syntax.h"

namespace pia::syntax {

// Rewrites `item`, a `let` a quote made, to what a person could have
// written. The names a quote binds, `x#3`, become plain ones that are none
// of `taken` and no other name of the item, and names marked as the
// module's or the compiler's own (docs/meta.md, "Hygiene") lose the mark.
// Returns the name for which that would change what the item means, since
// something the item binds has it too, or none.
std::optional<std::string> plainNames(Node &item,
                                      const std::set<std::string> &taken);

// The text of `item`, a `let` with no hygiene marks (plainNames), ending in
// a line break, or none if it holds something with no spelling here, whose
// kind goes in `why`. It spells every operand's grouping out, so it reads
// back the same whatever the operators' levels. The caller checks that.
std::optional<std::string> printItem(const Node &item, std::string &why);

} // namespace pia::syntax

#endif // PIA_SYNTAX_PRINT_H
