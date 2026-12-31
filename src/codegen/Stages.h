// What the stages of codegen share (Codegen.h lists them): the marks an
// earlier stage leaves on ops and functions for a later one, and the helpers
// that more than one of the stages' files uses.

#ifndef PIA_CODEGEN_STAGES_H
#define PIA_CODEGEN_STAGES_H

#include <string>
#include <utility>

#include "dialect/PiaDialect.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/BuiltinOps.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/StringRef.h"

namespace pia::codegen {

template <typename OpTy, typename... Args>
OpTy make(mlir::OpBuilder &b, mlir::Location loc, Args &&...args) {
#if LLVM_VERSION_MAJOR >= 21
  return OpTy::create(b, loc, std::forward<Args>(args)...);
#else
  return b.create<OpTy>(loc, std::forward<Args>(args)...);
#endif
}

// Exact ranges are computed at a width no product of two Pia values can
// leave: both factors lie in [-2^63, 2^64 - 1].
constexpr unsigned kExact = 256;

struct Range {
  llvm::APInt lo, hi; // kExact bits, signed
};

inline Range rangeOf(IntType t) {
  return {t.getLo().sextOrTrunc(kExact), t.getHi().sextOrTrunc(kExact)};
}

// int, real and a theory's sort: values only the verifier computes with.
inline bool isSpecOnly(mlir::Type t) {
  return mlir::isa<UnboundedIntType, RealType, SortType, NamesType>(t);
}

// A fact `resolveFacts` kept (ADR 0098): codegen may tell LLVM what it
// says. Nothing else decides whether a goal was proved.
constexpr llvm::StringLiteral kFact = "pia.fact";
// A load's or store's alias scopes from a `disjoint` fact (#807), which
// resolveFacts sets and the lowering carries to LLVM in the location
// (settleAliases).
constexpr llvm::StringLiteral kAliasScopes = "pia.alias_scopes";
constexpr llvm::StringLiteral kNoAliasScopes = "pia.noalias_scopes";
// A load's or store's access groups, one for each loop around it whose
// `independent` fact was kept (#806), carried the same way.
constexpr llvm::StringLiteral kAccessGroups = "pia.access_groups";
// On a function, the fewest elements each argument's `requires` asks its
// buffer to have (#679), 0 for none.
constexpr llvm::StringLiteral kMinLength = "pia.min_len";
// The range of a range type's element, on a load of one (#680).
constexpr llvm::StringLiteral kRange = "pia.range";

// The LLVM function attribute that says the proof shows a function's own
// loops and recursion end (markEnds); markEffects reads it.
constexpr llvm::StringLiteral kEnds = "pia-ends";
// The LLVM function attribute that marks an `@abi(c)` function's C entry
// point (buildEntry), whose call to the function inlineCEntries inlines.
constexpr llvm::StringLiteral kCEntry = "pia-c-entry";
// The global that holds a module's certificate (addWitnesses).
constexpr llvm::StringLiteral kCertGlobal = "pia$cert";

// An argument of a signed type, one that spec erasure removes from the
// function, and the prefix of a renamed function: lowerToCore leaves them for
// lowerToLLVM.
constexpr llvm::StringLiteral kSigned = "pia.signed";
constexpr llvm::StringLiteral kErased = "pia.erased";
constexpr llvm::StringLiteral kInternalPrefix = "__pia_";

// The symbol prefix of a generic type's static's instance (ADR 0120,
// section 2), which IRGen names `__pia_static_<module>$<family>_<args>_`.
constexpr llvm::StringLiteral kStaticPrefix("__pia_static_");

constexpr llvm::StringLiteral kTsoAttr = "pia.tso";
// The placeholder for `@ordered`'s fake dependency (AtomicLoadLowering).
constexpr llvm::StringLiteral kOrderedAsm = "pia.ordered";

// One of the helpers that make a list of C strings (addStringHelpers), whose
// callers probeStringLists marks.
constexpr llvm::StringLiteral kStringsSize = "__pia_strings_size";

// The two routines that a call of a `@serial` foreign function is between.
// ForeignLowering calls them, and Emit.cpp's defineSerialLock gives their
// bodies.
constexpr llvm::StringLiteral kSerialEnter = "__pia_serial_enter";
constexpr llvm::StringLiteral kSerialLeave = "__pia_serial_leave";
// The two that take and give back the lock of a `@locked` state, which they
// are given the address of.
constexpr llvm::StringLiteral kStateTake = "__pia_state_take";
constexpr llvm::StringLiteral kStateGive = "__pia_state_give";

// The C name of a Pia function: each prime becomes `_prime`, so `step'`
// is `step_prime` (codegen.md, "C ABI").
std::string cName(llvm::StringRef name);

// Defines each box descriptor once its entries are LLVM functions: the
// object's size and alignment, its drop, and the entries.
void defineBoxDescriptors(mlir::ModuleOp module);

} // namespace pia::codegen

#endif // PIA_CODEGEN_STAGES_H
