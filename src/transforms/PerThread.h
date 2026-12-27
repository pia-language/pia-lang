#ifndef PIA_TRANSFORMS_PERTHREAD_H
#define PIA_TRANSFORMS_PERTHREAD_H

#include "mlir/IR/BuiltinOps.h"

namespace pia::transforms {

// The storage of the states and statics that each thread has its own of
// (`@per_thread`, ADR 0132, section 7). The proofs pass such a state down as
// a buffer, from where the module is entered to who uses it. But a task may
// go on in another thread at each place it waits, and code above the wait
// would then hold the first thread's state. So a function that itself reads
// or writes one finds its thread's when it is called. It must not wait
// itself, which is an error.
//
// It leaves the symbols of these states on the module, as `pia.per_thread`,
// for code generation to give each thread an entry of (giveEachThread).
// After an error the module is marked kRefused, and no code is made of it.
void settlePerThread(mlir::ModuleOp module);
inline constexpr const char *kRefused = "pia.refused";

// The entries of each such state: one for each number a thread can have, and
// entry 0, which is no thread's (codegen/ThreadSlots.h).
inline constexpr unsigned kThreads = 1024;

} // namespace pia::transforms

#endif // PIA_TRANSFORMS_PERTHREAD_H
