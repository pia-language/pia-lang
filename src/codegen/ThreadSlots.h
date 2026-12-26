#ifndef PIA_CODEGEN_THREADSLOTS_H
#define PIA_CODEGEN_THREADSLOTS_H

#include "llvm/ADT/StringRef.h"
#include "llvm/IR/Module.h"

namespace pia::codegen {

// Each thread has a slot, a number from 1 to 1023 that no other running
// thread has. It is the thread's entry in the table of each `@per_thread`
// state (ADR 0132, section 7; giveEachThread in ToLLVM.cpp).
//
// `__pia_my_thread_slot()` is the slot of the thread that calls it. Code
// that finds a state calls it, and the optimiser cannot keep what it gives
// across anything that may move the code to another thread.
inline constexpr llvm::StringLiteral kMyThreadSlot = "__pia_my_thread_slot";

// Defines the routines of the slots that `m` calls, each shared by all the
// objects of a program, and puts the short way of `__pia_my_thread_slot` in
// each place that calls it. Run once nothing is optimised any more.
//
// A thread that Pia.Sys.Thread starts is given its slot:
// `__pia_claim_thread_slot()` takes one, or gives 0 when there is none,
// `__pia_set_thread_slot(n)` makes it the thread's own, and
// `__pia_give_thread_slot()` gives the thread's back.
// `__pia_free_thread_slot(n)` gives one back that no thread was started for.
// Any other thread, `main`'s and those that C started, claims one when it first
// uses a state, and gives it back as it ends.
void defineThreadSlots(llvm::Module &m);

// The routines by the names that code calls them by once it is made.
inline constexpr llvm::StringLiteral kThreadSlotRoutines[] = {
    "__pia_find_thread_slot", "__pia_claim_thread_slot",
    "__pia_set_thread_slot", "__pia_give_thread_slot",
    "__pia_free_thread_slot"};

// Has `m` call the routine that finds a thread's slot, and define none: for
// code that is linked to where they are, as a cell of `pia repl` is.
void callThreadSlots(llvm::Module &m);

} // namespace pia::codegen

#endif // PIA_CODEGEN_THREADSLOTS_H
