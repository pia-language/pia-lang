// An ORC JIT engine for code compiled for the host, which the REPL's cells
// (ADR 0031) and metaprograms' compile-time calls (ADR 0097) both run in.

#ifndef PIA_COMPTIME_JIT_H
#define PIA_COMPTIME_JIT_H

#include <memory>
#include <string>
#include <vector>

#include "mlir/ExecutionEngine/ExecutionEngine.h"
#include "mlir/IR/BuiltinOps.h"
#include "syntax/Embeds.h"
#include "llvm/ExecutionEngine/Orc/LLJIT.h"

namespace pia::comptime {

// Initialises LLVM's native target once per process.
void initHostTarget();

// Translates `module`, already lowered to the llvm dialect, for the host's
// triple and CPU, and loads it into a new engine. Every defined function
// gets a packed entry point (`invokePacked`). Null, with `error` set, when
// it cannot be translated or loaded.
std::unique_ptr<mlir::ExecutionEngine>
hostEngine(mlir::ModuleOp module, std::vector<syntax::EmbeddedBlob> embeds,
           std::string &error);

// Code compiled for the host, from a fresh compile or the compiled-code
// cache, ready to call by its packed entry points.
class HostCode {
public:
  ~HostCode();
  // The packed entry point of the function `name`, as
  // ExecutionEngine::lookupPacked gives it.
  llvm::Expected<void (*)(void **)> lookupPacked(llvm::StringRef name);

private:
  friend std::unique_ptr<HostCode>
  cachedHostCode(mlir::ModuleOp, std::vector<syntax::EmbeddedBlob>,
                 const std::string &, std::string &, bool &);
  std::unique_ptr<llvm::orc::LLJIT> jit_;
};

// An empty engine that links object files as MLIR's ExecutionEngine links
// what it compiles: RuntimeDyld, with symbols that no object defines taken
// from the process.
llvm::Expected<std::unique_ptr<llvm::orc::LLJIT>> objectLinker();

// An object that defines the routines of the threads' slots
// (codegen/ThreadSlots.h), for the code of hostEngine, which calls them.
llvm::Expected<std::unique_ptr<llvm::MemoryBuffer>> threadSlotObject();

// As hostEngine, through the compiled-code cache in `cacheDir` (ADR 0097,
// section 4): an object compiled before for the same module, embeds,
// compiler and host is loaded instead of compiled again, and one compiled
// now is stored. The key is a SHA-256 of all of them. With `cacheDir`
// empty nothing is cached. `hit` says whether the cache had it.
std::unique_ptr<HostCode>
cachedHostCode(mlir::ModuleOp module, std::vector<syntax::EmbeddedBlob> embeds,
               const std::string &cacheDir, std::string &error, bool &hit);

} // namespace pia::comptime

#endif // PIA_COMPTIME_JIT_H
