// Erasure of secrets from what a call leaves behind (ADR 0104, section 3).
//
// A function that returns leaves its registers and its stack frame as they
// are, for whatever runs next, and what may be read there later, by a bug or
// by an attack on the CPU's buffers, is in no source. So each function that
// has a value of a `@secret` type clears both before it returns: LLVM clears
// the registers the function used that no caller expects kept
// (`zero-call-used-regs`), and a pass over the machine code, once the frame is
// laid out, writes zeros over every local and spill. The optimiser runs before
// either, so it cannot take them for dead stores.
//
// IRGen says which functions those are, by type (Gen::markSecretHolders), and
// a function that is not one never has one inlined into it. The check of the
// object (SecretCheck.h) then looks that no register or slot still holds a
// secret at a return.
//
// Whoever makes a result public or secret by returning it leaves it in the
// result's registers, which are the caller's.

#ifndef PIA_CODEGEN_ERASE_H
#define PIA_CODEGEN_ERASE_H

#include <string>

#include "llvm/ADT/StringRef.h"

namespace llvm {
class FunctionPass;
class Function;
class Module;
class TargetMachine;
} // namespace llvm

namespace pia::codegen {

// On a function that has values of `@secret` types, in LLVM IR.
inline constexpr llvm::StringLiteral kHoldsSecret = "pia-holds-secret";

// What the text of a piece of assembly that clears a frame starts with.
inline constexpr llvm::StringLiteral kEraseAsm = "/* pia.erase */";

// Whether `m` defines a function that has values of `@secret` types.
bool holdsSecrets(const llvm::Module &m);

// Keeps those functions out of the others, whose frames are not cleared.
// Before any inlining, of a module and again of a linked program.
void keepSecretsApart(llvm::Module &m);

// Has the code generator clear their registers, and make no call of its own
// that would keep a secret in a frame that nobody clears. After every
// optimisation.
void clearRegisters(llvm::Module &m, llvm::TargetMachine &tm);

// Clears their frames, for just after the pass that makes the epilogues.
// Says in `error` where it cannot.
llvm::FunctionPass *createErasePass(std::string &error);

} // namespace pia::codegen

#endif // PIA_CODEGEN_ERASE_H
