#ifndef PIA_IRGEN_GENERATORS_H
#define PIA_IRGEN_GENERATORS_H

#include <map>
#include <string>
#include <vector>

#include "syntax/Diagnostics.h"
#include "syntax/Syntax.h"

namespace pia::irgen {

// The flag of `more`, `item`, `step` and the other functions piac declares
// over a frame. A walk calls each as `#more`, past any local of the name.
inline constexpr const char *kFrameFunction = "generator_frame";

// Set on the modifiers of a frame's field that holds what the task owns.
inline constexpr const char *kOwnedField = "owned";

// The local of f'body that counts what it has yielded.
inline constexpr const char *kYieldedLength = "yielded'len";

// Whether `item` is a stackless generator (#77): a function that returns
// `gen t`, whose own body may suspend with `yield e`.
bool isGenerator(const syntax::Node &item);

// Whether `item` is a function that may suspend and that the program runs as
// a task (Suspends.h): its flag `task`, which comes last.
bool isTask(const syntax::Node &item);

// The function that makes the frame of the task `name`.
std::string taskMaker(const std::string &name);

// In the name of a function that runs one of several of a name as a task, and
// the name of that one.
inline constexpr const char *kOwnTask = "'overload";
std::string taskName(const std::string &name);

// The function that proves the generator `name`.
std::string generatorBody(const std::string &name);

// For each generator, the types of what its frame keeps across its yields,
// as source.
using GeneratorFrames = std::map<std::string, std::vector<std::string>>;

// Reports each generator an interface lists that no item of `program`
// defines as one.
void checkListedGenerators(const syntax::Node &program,
                           syntax::Diagnostics &diags);

// Replaces each generator f in `program` with what proves it and what the
// program runs.
//
// f'body proves it: f's body as written, from its start to its end, with
// the sequence it yields kept in a buffer. `yield e` writes e at the next
// position, so
//
//   let f (n : u64) : gen u64 ensures len result = n && result.[0] = 1 = b
//
// is proved as
//
//   let f'body (n : u64) (yielded : inout mutable [u64]) : usize
//     ensures result = n && yielded.[0] = 1
//   = let yielded'len : mutable usize = 0 in b; yielded'len
//
// In b, `yielded` is the sequence so far, for the invariants of its loops.
// The buffer is the proof's alone and has no end: its writes raise no bounds
// goal, and nothing is said of its length. That one walk of the body speaks
// for every way of running it in steps, since Pia proves that it ends, and
// what it reads cannot change while the generator lives.
//
// The program runs the frame, f'gen, a plain record of the state, the value
// last yielded, the parameters, and the `frames` slots. f makes one, and
// f'next steps it: both are a `pia.generator` op, whose code is split from
// f'body once it is proved, and callers see only their contracts. A frame is
// a place along one run of the body: the theory f'seq has a sort of runs,
// the run and the place of a frame, and a run's length and values. All that
// is known of them is f's own `ensures`, and that a step moves the place on
// by one. With `more`, `item`, `step`, `left`, `ok`, `rest_len` and
// `rest_at` over the frame, it meets Pia.Range's `View`.
//
// A generic generator's frame, theory and functions take its type
// parameters. f'body is proved once, over stand-ins for them, and each
// instance of f and f'next is split from f'body's instance at its types.
//
// A function f that may suspend is proved as it is written, and one that is
// run as a task has a frame too, f'frame: the state, the value it ended with,
// the parameters and the slots. f'task makes one and `resume` runs it until
// it stops again or ends, split from f itself.
//
// Without `frames`, on the first of two runs, no frame has a slot.
void expandGenerators(syntax::Node &program, const GeneratorFrames *frames,
                      syntax::Diagnostics &diags);

} // namespace pia::irgen

#endif // PIA_IRGEN_GENERATORS_H
