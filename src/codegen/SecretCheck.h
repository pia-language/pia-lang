// The object check of secrets (ADR 0104, section 3).
//
// The type rules keep a Pia program from branching on a secret or using one
// as an address. LLVM is free to put such a branch back, so the machine code
// it made is followed too, once nothing changes it any more: from where a
// secret is read, through registers, flags and stack slots, to any branch,
// address or instruction whose time would tell it. That is a compile error.
//
// Where a secret is read is marked. IRGen's `pia.mark` (src/irgen/Secrets.cpp)
// becomes a `pia.marked`, and in LLVM IR a call of `pia.secret.i8`: a function
// that nothing defines and that reads and writes no memory, so the optimiser
// moves it, merges it and, through its vector variants, vectorises it, but
// learns nothing of what it returns. The marks survive bitcode and
// `piac --link`, whatever is inlined where. Once the optimiser is done, each
// is an empty piece of assembly, and those that say nothing new are gone. What
// a `@secret(f)` function returns goes through `pia.public.i8` the same way.
//
// So nothing in memory or across a call has to say that it is secret: whoever
// reads it as anything but bytes to move reads it through a mark.

#ifndef PIA_CODEGEN_SECRETCHECK_H
#define PIA_CODEGEN_SECRETCHECK_H

#include <string>

#include "mlir/IR/BuiltinOps.h"
#include "llvm/ADT/StringRef.h"

namespace llvm {
class FunctionPass;
class Module;
class raw_pwrite_stream;
class TargetMachine;
class Triple;
} // namespace llvm

namespace mlir {
class RewritePatternSet;
class TypeConverter;
} // namespace mlir

namespace pia::codegen {

// Puts a `pia.marked` in the place of each `pia.mark`, for the uses of its
// values that it comes before.
void placeSecretMarks(mlir::ModuleOp module);

// Lowers `pia.marked` to the calls.
void addMarkedPatterns(mlir::TypeConverter &types,
                       mlir::RewritePatternSet &patterns);

// Says of the marks what the optimiser may know. Before any optimisation.
void declareSecretMarks(llvm::Module &m);

// Whether `m` has marks, or a function with values of `@secret` types.
bool handlesSecrets(const llvm::Module &m);

// The code of a function that runs with arm64's data-independent timing on is
// in one of its own, under its name and this.
inline constexpr llvm::StringLiteral kDitBody = ".dit";

// Makes the marks assembly, which the code generator keeps, and tidies the
// code around those that go, if `optimise`. On an arm64 CPU that has it, the
// functions with marks then run with data-independent timing on. After every
// other optimisation. Those that hold secrets are set to clear them
// (Erase.h).
void settleSecretMarks(llvm::Module &m, llvm::TargetMachine &tm, bool optimise);

// The CPUs of `triple`'s kind that the timing battery ran on (tools/timing).
std::string timedOn(const llvm::Triple &triple);

// The check, for just before the printer. Says in `error` what does not hold.
llvm::FunctionPass *createSecretCheckPass(std::string &error);

} // namespace pia::codegen

#endif // PIA_CODEGEN_SECRETCHECK_H
