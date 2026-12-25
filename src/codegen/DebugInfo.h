// DWARF debug info for `piac -g` (#658).
//
// A compile unit for the Pia file, a subprogram for each function, and the
// Pia `FileLineColLoc` IRGen gave every op, kept through lowering, as each
// instruction's line (step 1); each parameter and local IRGen named as a
// variable (step 2), with its Pia type as a DWARF type (step 3).

#ifndef PIA_CODEGEN_DEBUGINFO_H
#define PIA_CODEGEN_DEBUGINFO_H

#include <optional>
#include <string>
#include <vector>

#include "mlir/IR/BuiltinOps.h"
#include "llvm/ADT/ArrayRef.h"

namespace llvm {
class Module;
class Triple;
} // namespace llvm

namespace pia::codegen {

// A fact `resolveFacts` decided on (ADR 0098, section 6): its kind, its
// class (proved, trusted or unproved), whether LLVM was given it, the goals
// and trusted items it rests on, where it is, and what it is about: the
// function as a whole, a parameter (`arg`, `name`) or one op.
struct Fact {
  std::string kind, cls, function, file, name;
  bool kept = false, whole = false;
  unsigned line = 0, col = 0;
  std::optional<unsigned> arg;
  std::vector<std::string> goals, trusted;
};

// The module's `pia.resolved_facts`, which translate() removes before LLVM
// IR is made, so it reads them first for finishDebugInfo.
std::vector<Fact> readFacts(mlir::ModuleOp module);

// A fact as one line of text, the value of its `pia.fact` annotation and
// of its `.debug_pia_facts` record (docs/abi.md): kind; class; kept, or
// dropped and why; goals; trusted items.
std::string describe(const Fact &fact);

// Gives the module a compile unit and every LLVM function a subprogram,
// named by its Pia name with its symbol as the linkage name. Runs on the
// llvm dialect, after lowerToLLVM, so that translation emits a line for
// each op from its location. A fact about a whole function becomes a
// `pia.fact` annotation of its subprogram.
void addDebugScopes(mlir::ModuleOp module, bool optimised);

// Finishes the translated module's debug info: the DWARF version the
// platform's debugger expects, and line 0 for any call that lowering left
// without a location, since LLVM requires a location on every inlinable
// call in a function that has a subprogram. Then the facts: a parameter's
// becomes a `pia.fact` annotation of its variable, and every fact with no
// DIE to hold it, which is each op's, a record of the `.debug_pia_facts`
// section (`__PIA,__facts` on Mach-O). Without -g there is no compile unit
// and nothing is added.
void finishDebugInfo(llvm::Module &module, const llvm::Triple &triple,
                     llvm::ArrayRef<Fact> facts);

// Before instruction selection: a variable given a call's result further
// down the block than the call is described as having no value there. LLVM's
// instruction selection puts such a record right after the call, so the
// debugger would show the value too early, and an older one in its place.
void dropMisplacedValues(llvm::Module &module);

} // namespace pia::codegen

#endif // PIA_CODEGEN_DEBUGINFO_H
