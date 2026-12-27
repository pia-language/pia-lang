// What a `spread` compiles to calls (src/codegen/Spreads.h), for code the
// process compiled itself. A linked program takes it from
// lib/Pia/Task/Spread.pia, which piac compiles and so cannot have in itself.

#ifndef PIA_COMPTIME_SPREADRUNTIME_H
#define PIA_COMPTIME_SPREADRUNTIME_H

#include "llvm/ExecutionEngine/Orc/Core.h"
#include "llvm/ExecutionEngine/Orc/Mangling.h"

namespace pia::comptime {

// The runtime's function by its link name. It is given by address, since
// libpia exports none of what is in it. A `spread` returns only once every
// thread has left its code, so an engine may be freed as soon as the call into
// it returns.
llvm::orc::SymbolMap spreadRuntime(llvm::orc::MangleAndInterner interner);

} // namespace pia::comptime

#endif // PIA_COMPTIME_SPREADRUNTIME_H
