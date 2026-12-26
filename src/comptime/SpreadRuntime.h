// What a `spread` compiles to calls (ADR 0060), for code the process compiled
// itself: MLIR's async runtime, which a linked program takes from
// libmlir_async_runtime.

#ifndef PIA_COMPTIME_SPREADRUNTIME_H
#define PIA_COMPTIME_SPREADRUNTIME_H

#include "llvm/ExecutionEngine/Orc/Core.h"
#include "llvm/ExecutionEngine/Orc/Mangling.h"

namespace pia::comptime {

// The runtime's functions by their link names. They are given by address,
// since libpia exports none of what is in it. A `spread` here returns only
// once every worker has left its code, and not only its iterations: an
// engine may be freed as soon as the call into it returns.
llvm::orc::SymbolMap spreadRuntime(llvm::orc::MangleAndInterner interner);

} // namespace pia::comptime

#endif // PIA_COMPTIME_SPREADRUNTIME_H
