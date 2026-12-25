// The key of a goal before it is encoded (#1086).
//
// The proof cache (ADR 0032) is keyed by a goal's query, so finding that a
// goal was proved before means encoding it first, which on a large module
// costs more than most of its proofs. A goal's query is a function of what
// the encoder reads: the goal's function, the functions, axioms and types it
// reaches, piac itself and a few options. GoalKeys hashes those instead, so
// a goal whose inputs are unchanged is neither encoded nor solved.
//
// The key errs towards a miss: it covers everything reached by name from the
// function, whether or not the query uses it, and a miss only costs the
// encoding, after which the query's own key still finds the proof. What it
// may never do is leave out something the encoder reads. Anything new that
// the Encoder looks up in the module, other than through a call, an
// attribute that names a function, or an axiom, must be added here;
// `piac --check-goal-keys` encodes each goal found by its key anyway, and
// fails it if its query is not the one that was proved.
//
// Lines are not part of a key, only which ops share one, so that an edit
// above a function does not lose its proofs. The place of an `assume` is,
// since a proof's report names it.

#ifndef PIA_VERIFY_GOALKEY_H
#define PIA_VERIFY_GOALKEY_H

#include <optional>
#include <string>
#include <vector>

#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/BuiltinOps.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/STLFunctionalExtras.h"

namespace pia::verify {

class GoalKeys {
public:
  // `options` is what besides the module decides a goal's queries and its
  // verdict. `onDevice` says whether the encoder takes a function to run on
  // the GPU too, and `floatReals` whether it gives floats their real
  // meaning: both are found from the whole module. `onThreads(n, work)` runs
  // `work(k)` for each k below n.
  GoalKeys(mlir::ModuleOp module, llvm::StringRef options, bool floatReals,
           llvm::function_ref<bool(mlir::func::FuncOp)> onDevice,
           llvm::function_ref<void(size_t, llvm::function_ref<void(size_t)>)>
               onThreads);

  // The digest of everything the encoding of `fn` reads, and of `witness`,
  // its copy in a model, when it has one.
  std::string function(mlir::func::FuncOp fn, mlir::func::FuncOp witness);

private:
  struct Node {
    mlir::func::FuncOp fn;
    std::string digest;
    std::vector<unsigned> names; // the functions it names
    std::string theory;
    bool axiom = false;
    bool inModel = false; // sees a model's functions by a name it makes
    std::optional<llvm::BitVector> reach;
  };
  void read(unsigned i);
  const llvm::BitVector &reach(unsigned i);

  std::vector<Node> nodes_;
  llvm::DenseMap<mlir::StringAttr, unsigned> index_;
  std::vector<unsigned> axioms_;
  // The digest of the options and of what every goal's encoding reads.
  std::string shared_;
};

// What a goal found by its key was proved with: what the report reads of
// its queries and of its verdict. `cost` is the answer's and `total` every
// query's it took.
struct GoalProof {
  std::string method;
  unsigned long long cost = 0, clauses = 0;
  unsigned long long totalCost = 0, totalClauses = 0;
  bool fallback = false;
  std::vector<std::string> axioms, premises, axiomsUsed;
  std::string query; // the SHA-256 of its queries, under --check-goal-keys
};

// The entry's name in the proof cache for goal `index` of the function
// whose digest is `function`.
std::string goalKey(const std::string &function, size_t index, unsigned width,
                    llvm::StringRef kind, llvm::StringRef claim);

// Reads and writes `<cacheDir>/goals/<program id>/<key>`: only this build
// of piac can find the entry again, so a directory of another's may be
// deleted at any time. A missing or damaged entry reads as none.
std::optional<GoalProof> readGoalProof(const std::string &cacheDir,
                                       const std::string &key);
void writeGoalProof(const std::string &cacheDir, const std::string &key,
                    const GoalProof &proof);

// What tells this build of the running program from any other: the linker's
// build id, a hash of its contents.
const std::string &programId();

} // namespace pia::verify

#endif // PIA_VERIFY_GOALKEY_H
