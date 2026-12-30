#ifndef PIA_IRGEN_BOXES_H
#define PIA_IRGEN_BOXES_H

#include <cstdint>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <vector>

#include "syntax/Diagnostics.h"
#include "syntax/Syntax.h"

namespace pia::irgen {

// Whether `program` uses a concept in type position (ADR 0046, section 2),
// so that expandErasedBoxes has something to do.
bool hasErasedBoxes(const syntax::Node &program);

// Whether `name` is a box over a concept that a program here made, as
// `box_Shape`: its state is the theory's `full` (ADR 0046, a box's state).
bool isConceptBox(const std::string &name);

// A box over a concept, `box Shape r` (ADR 0046, steps 2 to 4), for the
// verifier. A type function whose first parameter is `@unsized`, such as
// `let box = let (@unsized t : type) (r : region) => type { ... }`, takes a
// concept C there, and `box C` is then its own type, `box_C`: one cache
// line of `words` 64-bit words (the cache-line amendment), the first the
// address of the boxed type's descriptor, the rest the object in its C
// layout. What the object is, the verifier knows only through C: each
// requirement `r` with one receiver of C's type is an uninterpreted
// function `erased_C.r_of` of the box, its contract an axiom of it, and
// each law of C over one value an axiom too, in the theory `erased_C`.
// Those axioms hold because `widen` runs the use check: every type it
// boxes meets C, contracts and laws included. So
//
// - `widen b`, for a full `box t` with t meeting C, makes a `box_C`, by
//   `erased_C_pack_t`, whose body is a `pia.box_pack`;
// - `r b` calls the requirement through the box, `erased_C_call_r`, whose
//   body is a `pia.box_call` through the descriptor: its precondition is a
//   goal at the call, and its result is, to the verifier,
//   `erased_C.r_of b`, about which the contract and laws say what they
//   say;
// - each type's `erased_C_thunk_r_t` calls `r` on a value of that type,
//   and codegen makes the descriptor's entries from them;
// - the call functions are `box_C`'s instance of C, so `box C` meets C and
//   generic code instantiates at it.
//
// A requirement whose receiver is not the only value of C's type, or
// whose result is one, cannot be called through a box (section 4); a call
// is an error that says why. A box crosses modules in a later step; until
// then an interface shows a box only to C.
//
// Anywhere else a concept in type position is an error that suggests
// `box`. `source` is the program's text, for the requirements' contracts.
// `widened`, when given, is each concept's widened types in this module,
// found by a first pass, for their pack functions and thunks.
// What the first run found of the widened types of each `view e` box,
// by its key `view_<e>` (ADR 0105, views as boxes): those too large for a
// box's line on every target, each with where it is first widened, which
// live out of line, in a block from the heap; and those that hold a
// container by loan, whose box is lent from what the view is.
struct ViewFacts {
  std::map<std::string, std::map<std::string, syntax::SourceLoc>> spills;
  std::map<std::string, std::set<std::string>> lent;
  // The types boxed as a concept that own something to drop, in a field
  // too, which only their fields' types tell.
  std::set<std::string> dropped;
};

// The bytes a box's line holds inline on every target: a 64-byte line,
// less its descriptor's address and its lease's two words.
constexpr int64_t kViewInlineBytes = 40;

void expandErasedBoxes(
    syntax::Node &program, std::string_view source, syntax::Diagnostics &diags,
    const std::map<std::string, std::vector<std::string>> *widened = nullptr,
    int words = 8, const ViewFacts *facts = nullptr);

// What a generated function's body is, when it is a box's own op: a
// `pia.box_pack` (pack), a `pia.box_call` (call), a `pia.box_holds`
// (holds), a `pia.box_unpack` (unpack), a `pia.box_empty` (empty) or a
// `pia.box_drop` (drop), else none.
struct BoxOp {
  enum Kind { None, Pack, Call, Holds, Unpack, Empty, Drop, Give } kind = None;
  std::string descriptor; // Pack, Holds, Empty: the descriptor's symbol
  std::vector<std::string> thunks; // Pack: one per callable requirement
  // Pack: the thunks of the requirements that proofs take for a function of
  // the box and the arguments, each with its requirement's name.
  std::vector<std::pair<std::string, std::string>> functions;
  std::string drop; // Pack: the thunk that drops the object, if it has one
  // Pack, Give: the lease's table, `pia$l$heap`, for a box made by `make`;
  // a Pack with one takes the block Give returned first.
  std::string lease;
  // Call: the entry to call by name, when the call's type is proved, as
  // `pia$t$square$Shape$0`; empty for a call through the descriptor.
  std::string direct;
  int entry = 0; // Call: which requirement; Empty, and Holds of the empty
                 // block: how many
  int words = 0; // Call: the box's words
  bool function = false; // Call: of a requirement among `functions`
  // Holds: the descriptor is the concept's empty control block, which the
  // module defines if nothing else has.
  bool emptyBlock = false;
};
BoxOp boxOp(const syntax::Node &item);

// Why the function `item`, a generated stub, cannot be called through a
// box, or empty when it can.
std::string boxUncallable(const syntax::Node &item);

}  // namespace pia::irgen

#endif  // PIA_IRGEN_BOXES_H
