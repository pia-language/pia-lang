// Functions of a session that its host calls (ADR 0139, section 4).
//
// The host gets one address, of a stub, which stays while the function's
// code is replaced under it. Each version is compiled whole, with everything
// it calls, so a call that has started finishes in the definitions it started
// with, and only the call from the host is counted: one atomic add on the way
// in and one on the way out.

#ifndef PIA_REPL_EXPORTS_H
#define PIA_REPL_EXPORTS_H

#include <array>
#include <atomic>
#include <cstdint>
#include <memory>
#include <mutex>
#include <set>
#include <string>

#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/ExecutionEngine/ExecutionEngine.h"
#include "mlir/IR/BuiltinOps.h"
#include "mlir/IR/OwningOpRef.h"
#include "mlir/IR/SymbolTable.h"
#include "llvm/ADT/DenseSet.h"

namespace pia::repl {

// What two threads may not use at once: the session's states, statics and
// imported modules, whose interfaces do not say whether they keep state. A
// call of an export that uses any holds it, and so does a cell while it
// changes any.
struct SharedUse {
  std::recursive_mutex lock;
  unsigned calls = 0; // in progress on the thread that holds the lock
};

class Export {
public:
  struct Version {
    void *code = nullptr;
    SharedUse *shared = nullptr; // null when it uses nothing shared
    std::shared_ptr<mlir::ExecutionEngine> engine;
    std::atomic<uint64_t> left{0}; // calls that have ended
    uint64_t entered = 0;          // calls that began, once it is replaced
  };

  std::string name;            // the definition the host names
  std::string wrapper;         // the function with the exported contract
  std::set<std::string> fixed; // what the declaration's meaning rests on
  std::string signature;       // of its C entry point
  std::string ir;              // a digest of the newest version, lowered
  void *address = nullptr;     // the stub
  std::shared_ptr<mlir::ExecutionEngine> stub;

  // The newest version, with this call counted in. Its lock is held when it
  // uses anything shared.
  Version *enter();
  static void leave(Version *v);

  // Whether publish has room: false only when calls are still in progress in
  // each of the last 255 versions.
  bool canPublish();
  // Makes `v` the one that calls from now on run.
  void publish(std::unique_ptr<Version> v);
  // Frees the versions that were replaced and that no call is in.
  void reap();
  // Whether any call is in progress.
  bool inUse() const;
  bool usesShared() const;

private:
  static constexpr unsigned kCountBits = 56;
  static constexpr uint64_t kCount = (uint64_t(1) << kCountBits) - 1;

  // The newest version's place in `versions_`, above the number of calls
  // that have entered it. One add both finds the version and counts the call
  // in, so there is no moment at which the version could be freed. 2^56
  // calls of one version take years.
  std::atomic<uint64_t> newest_{0};
  std::array<std::unique_ptr<Version>, 256> versions_;
};

// A module with one function, `kStub`, of the C signature of `entry`. It
// enters `e`, calls the version it finds and leaves.
extern const char *const kStub;
mlir::OwningOpRef<mlir::ModuleOp> buildStub(mlir::LLVM::LLVMFuncOp entry);
// The addresses the stub's module needs.
void registerStub(mlir::ExecutionEngine &engine, Export *e);

// Gives `to`, which passes its arguments on to `from` after any it adds in
// front, and its `call`, the attributes C and Pia have to agree on, such as
// how a narrow integer is extended.
void forwardAttributes(mlir::LLVM::LLVMFuncOp from, mlir::LLVM::LLVMFuncOp to,
                       mlir::LLVM::CallOp call);

// The C signature of `f`, for comparing two of them.
std::string cSignature(mlir::LLVM::LLVMFuncOp f);

// The operations of a lowered module that `roots` reach, and those that are
// neither functions nor globals.
llvm::DenseSet<mlir::Operation *>
reachedFrom(mlir::ModuleOp m, const mlir::SymbolTable &symbols,
            const std::set<std::string> &roots);
// A copy of what `root` reaches in a lowered module, and a digest of it.
mlir::OwningOpRef<mlir::ModuleOp> reachable(mlir::ModuleOp m,
                                            const mlir::SymbolTable &symbols,
                                            const std::string &root);
std::string digest(mlir::Operation *op);

} // namespace pia::repl

#endif // PIA_REPL_EXPORTS_H
