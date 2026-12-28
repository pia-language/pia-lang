#ifndef PIA_IRGEN_SUSPENDS_H
#define PIA_IRGEN_SUSPENDS_H

#include "syntax/Diagnostics.h"
#include "syntax/Syntax.h"

namespace pia::irgen {

// The flag of a call that `wait` was written on: `g a` of `wait (g a)`.
inline constexpr const char *kWaitedCall = "waited";

// The flag of a call written without `wait` whose name has overloads, of
// which only some may suspend: the one that its arguments choose must not.
inline constexpr const char *kUnwaitedCall = "plain_call";

// The attribute left on an interface's entry that says `@suspends`, when only
// some overloads of its name do: the definition that meets it must be one.
inline constexpr const char *kListedSuspends = "suspends'";

// The flag of a function that may suspend.
inline constexpr const char *kSuspends = "suspends";

// Finds the functions of `program` that may suspend (#77): those marked
// `@suspends`, and those whose own body waits on one. A `wait` is `wait (g
// a)` for such a `g`; `wait` is a plain name anywhere else, so a program may
// have a function of that name.
//
// To the proof, waiting is calling: the frame of `g` runs to its end before
// the caller goes on, and nobody else can reach what either of them owns or
// borrows meanwhile. So each `wait (g a)` becomes the call `g a`, flagged
// `kWaitedCall`, and each function that suspends is flagged `kSuspends`.
//
// `g a` given to a function, as in `run (g a)`, is a task: the frame of `g`
// (Generators.h), for that function to step.
//
// Overloads of one name are told apart by their types, which nobody knows
// here. Where only some of them may suspend, the calls and the interface's
// entries are marked, and Gen checks them once it has chosen one.
//
// Reports a call of such a function that is not waited on, a `wait` where
// the function cannot stop (a lambda, a `spread`, a contract), a function
// that waits on itself, whose frame would have no size, and an exported one
// whose interface does not say `@suspends`.
void expandWaits(syntax::Node &program, syntax::Diagnostics &diags);

// A `main` that waits is run as a task: its code becomes `main'waits`, and
// `main` is `Pia.Task.run (main'waits)`, with the same contract. It must come
// before module state is given its buffers, since `main` is what the launch
// enters. Without `Pia.Task` in the program nothing changes, and expandWaits
// reports the `main`.
void runMain(syntax::Node &program);

// A `main` whose type is not written as a unit, `bool` or integer may return
// a `result` (#2238). Its code becomes `main'result`, and `main` is an `i32`
// that calls it: IRGen turns what it returns into the exit status, 0 for
// `Ok`, and 1 for an `Err` after a line on standard error that names it
// (Gen::genMainStatus). It comes after runMain, and before module state too.
void reportMain(syntax::Node &program);
inline constexpr const char *kMainResult = "main'result";
inline constexpr const char *kMainSay = "__pia_main_say";

// Whether an interface's `entry` has the attribute `kListedSuspends`.
bool listsSuspends(const syntax::Node &entry);

// Whether any function of `program` says `@suspends`. Without one, nothing in
// it suspends.
bool mentionsSuspends(const syntax::Node &program);

} // namespace pia::irgen

#endif // PIA_IRGEN_SUSPENDS_H
