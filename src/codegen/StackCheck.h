// The object check of stack bounds (ADR 0119, section 3).
//
// `costs stack <= e` is proved over `frame f`, a constant nothing in the
// source gives. The numbers are known once the code generator has laid out
// every frame, so this reads them there, with the calls the machine code
// makes: inlined bodies are already in their caller's frame, and a call the
// optimiser or an MLIR lowering added is seen like any other.
//
// The marks are LLVM function attributes, so they survive bitcode and
// `piac --link`:
//
//   pia-stack-source="f"     code of the Pia function `f`
//   pia-stack-limit="512"    `f` states `costs stack <= 512`
//   pia-stack-where="a:1:2"  where it states it
//   pia-stack-args           its bound is over its arguments and frames,
//                            proved by the verifier
//   pia-stack-proved="512"   the verifier proved that it needs no more, from
//                            `@frame(n)` and its callees' bounds
//   pia-stack-frame="256"    `f` promises `@frame(256)`, its own frame
//   pia-stack-extern="256"   a C function with @stack(256), trusted
//   pia-stack-apart          another module's function with no bound, which
//                            runs on the thread's own stack

#ifndef PIA_CODEGEN_STACKCHECK_H
#define PIA_CODEGEN_STACKCHECK_H

#include <string>
#include <vector>

#include "mlir/IR/BuiltinOps.h"
#include "mlir/Support/LLVM.h"
#include "llvm/ADT/StringRef.h"

namespace llvm {
class Module;
class raw_pwrite_stream;
class TargetMachine;
} // namespace llvm

namespace pia::codegen {

// The range the proof takes a frame to lie in (IRGen's stackConstant). A
// smaller frame counts as kMinFrame, and a larger one fails the check.
inline constexpr uint64_t kMinFrame = 16;
inline constexpr uint64_t kMaxFrame = uint64_t(1) << 31;

// What a compiler support routine the code generator calls by itself, such
// as memcpy, may use. They are leaves that keep no buffer on the stack.
// The calls are bound when the program loads (bindSupportEagerly), so a
// dynamic linker's lazy resolver never runs on the stack.
inline constexpr uint64_t kSupportStack = 512;

// Marks the module's functions as the source's, before any lowering adds
// its own, when some function has a stack bound. Returns whether one has.
bool markStackSources(mlir::ModuleOp module);

// The marks on the module's functions, read before Pia's attributes are
// dropped, and put on the LLVM functions of the same names.
struct StackMark {
  std::string function;
  std::vector<std::pair<std::string, std::string>> attrs;
};
std::vector<StackMark> takeStackMarks(mlir::ModuleOp module);
void putStackMarks(mlir::ModuleOp module, const std::vector<StackMark> &marks);

// Puts what a proxy says of the code it calls, through a function reference
// or a box, on the indirect call itself, and has the proxy inlined, so the
// bound travels with the call. Run before any optimisation.
void markIndirectCalls(llvm::Module &m);

// The routine a `pia.stack_depth` calls with a function's address, until
// nameStackDepths makes each call a load of a word that names the function.
// emitCheckingStacks writes the words.
inline constexpr llvm::StringLiteral kStackDepth = "pia.stack_depth";
void nameStackDepths(llvm::Module &m);

// Whether `m` has such a word, which only emitCheckingStacks can fill.
bool readsStackDepths(const llvm::Module &m);

// Whether `m` has a function with a stack bound, or reads how deep one goes.
bool hasStackBounds(const llvm::Module &m);

// The most stack a call of a C function with no @stack(n) takes: it runs on
// the thread's own stack (switchForeignCalls), and this is what the way there
// needs. Held to in the object.
inline constexpr uint64_t kForeignStack = 256;

// Has every call of a C function with no @stack(n), in code a stack bound
// covers, run on the thread's own stack when the code is on a coroutine's
// (ADR 0119, section 6). Defines Pia.Coro.Switch's `enter` and `leave`, which
// keep where that stack is, in a module that calls them. Run once nothing is
// optimised any more.
void switchForeignCalls(llvm::Module &m);

// Has the program's loader, not the first call, bind the routines the code
// generator calls.
void bindSupportEagerly(llvm::Module &m);

// Emits `m` as emitObject does and checks its stack bounds. The certificate
// in `m`, if it has one, gets what each exported function uses. False, with
// `error` set, when one does not hold or the target cannot emit.
bool emitCheckingStacks(llvm::Module &m, llvm::TargetMachine &tm,
                        llvm::raw_pwrite_stream &os, bool assembly,
                        std::string &error);

// Emits `m` as emitObject does and checks what it does with secrets
// (SecretCheck.h), as emitCheckingStacks does too.
bool emitCheckingSecrets(llvm::Module &m, llvm::TargetMachine &tm,
                         llvm::raw_pwrite_stream &os, bool assembly,
                         std::string &error);

// Whether `piac -g` gave the module debug info.
bool hasDebugInfo(const llvm::Module &m);

// Emits a module that has it, as TargetMachine::addPassesToEmitFile does
// but for one pass that loses debug records.
bool emitWithDebugInfo(llvm::Module &m, llvm::TargetMachine &tm,
                       llvm::raw_pwrite_stream &os, bool assembly,
                       std::string &error);

} // namespace pia::codegen

#endif // PIA_CODEGEN_STACKCHECK_H
