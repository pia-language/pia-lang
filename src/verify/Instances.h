#ifndef PIA_VERIFY_INSTANCES_H
#define PIA_VERIFY_INSTANCES_H

#include <vector>

#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/BuiltinOps.h"
#include "llvm/ADT/STLFunctionalExtras.h"
#include "llvm/ADT/StringRef.h"

namespace pia::verify {

// What the name of a copy that `wholeInstances` makes starts with.
inline constexpr llvm::StringLiteral kWhole = "whole ";

// A generic is proved once, over types of which nothing is known, and an
// instance at a record has one value for each field where that proof has one in
// all, and a number where the proof has a call that gives a type's size. This
// gives, for each such instance of `module`, whose records are not split yet, a
// copy that has neither: the record is a type of which nothing is known, and
// its size is asked for. One made for a function has the value for it that its
// proof has, also where the function captures nothing. It is what the core file
// has for pia-check to compare with the proof. They are added to `module`, each
// named `whole <instance>`, with the marks of a generic's proof, so that
// splitting records leaves theirs. Each call in one has what `writesOf` gives
// it as `pia.writes`, since a callee's own records are split later.
std::vector<mlir::func::FuncOp>
wholeInstances(mlir::ModuleOp module,
               llvm::function_ref<uint32_t(mlir::func::CallOp)> writesOf);

} // namespace pia::verify

#endif // PIA_VERIFY_INSTANCES_H
