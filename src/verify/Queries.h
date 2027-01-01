// What encoding a goal takes and gives, for the parts of the verifier that
// ask for queries (Jobs.h, Checks.h). Encoder.h holds the encoder.

#ifndef PIA_VERIFY_QUERIES_H
#define PIA_VERIFY_QUERIES_H

#include <cstddef>
#include <functional>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "dialect/PiaDialect.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/IR/BuiltinOps.h"
#include "verify/CoreFile.h"
#include "verify/Solve.h"
#include "verify/Triggers.h"
#include "verify/Verifier.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SmallVector.h"

namespace pia::verify {

using contract::ObligationKind;
using mlir::Operation;
using mlir::Value;

// Where an op is, as the reports print it: "file:line:col", or "?".
std::string formatLoc(mlir::Location loc);

// A proof goal, found by walking a function in order. The same walk runs
// once to list the goals and once per goal to build its query, so goals
// are identified by their position.
//
// What is asked of an address that nothing vouches for (ADR 0148), as numbers
// of a probe: whether a view there is wrong in any way, whether the view cannot
// be reached, and which way it is wrong.
enum Hazard : int { kHazard = 2, kUnreached, kNull, kUnaligned };

struct Goal {
  ObligationKind kind;
  Operation *op;
  std::string claim;
  bool skipped = false;
  std::string reason = {};  // why it was skipped
  bool byIntervals = false; // the operand types already prove it
  // A reachability probe (#685): which arm of the `scf.if` at `op` (0 for
  // then, 1 for else) the goal `false` stands at. Proving it shows the arm
  // cannot run. It is never assumed, reported or counted. From kHazard on it
  // is a question about the address of a view (probeHazards).
  int probeArm = -1;
  // In a spec function's body, under the guard of a `&&`, `||` or `==>`
  // (#973): if it fails, the function is asked again with the guards.
  bool guarded = false;
};

// The module's functions by name, made once. ModuleOp::lookupSymbol scans
// every operation, and the encoder asks for callees at every call of every
// function it reads in every query, which made the lookups over a third of
// encoding a large module (#1529). A name not in the index, such as one
// added after it was made, falls back to the module's own lookup.
class FunctionIndex {
public:
  explicit FunctionIndex(mlir::ModuleOp module) {
    for (auto f : module.getOps<mlir::func::FuncOp>()) {
      order_.try_emplace(f.getOperation(), order_.size());
      functions_.try_emplace(f.getSymNameAttr(), f);
    }
  }
  // Where `f` stands among the module's functions; one added since is last.
  size_t order(mlir::func::FuncOp f) const {
    auto it = order_.find(f.getOperation());
    return it == order_.end() ? order_.size() : it->second;
  }
  // Only a name in the index, never a scan.
  mlir::func::FuncOp find(mlir::StringAttr name) const {
    return functions_.lookup(name);
  }
  // The function `call` calls, through `index` when there is one.
  static mlir::func::FuncOp callee(const FunctionIndex *index,
                                   mlir::func::CallOp call) {
    mlir::StringAttr name = call.getCalleeAttr().getAttr();
    if (index)
      if (auto f = index->find(name))
        return f;
    auto module = call->getParentOfType<mlir::ModuleOp>();
    return module ? module.lookupSymbol<mlir::func::FuncOp>(name)
                  : mlir::func::FuncOp();
  }

private:
  llvm::DenseMap<mlir::StringAttr, mlir::func::FuncOp> functions_;
  llvm::DenseMap<Operation *, size_t> order_;
};

// What an encoding reads of the whole module rather than of one function.
// Each goal builds its own Encoder, so finding these in its constructor
// walked the whole module twice per goal, which on a large module cost more
// than solving (#1146). They are found once, before the goals are listed,
// and again only after the module's calls or functions change.
struct ModuleScan {
  explicit ModuleScan(mlir::ModuleOp module) : functions(module) {
    // A float's real value (ADR 0038) costs real arithmetic in every query
    // that sees a float operation, so the facts that give floats their
    // real meaning are added only where some contract in the module asks
    // for one with `to_real`. Other float code keeps the bit encoding
    // alone.
    module.walk([&](ExactConvertOp c) {
      if (!mlir::isa<mlir::FloatType>(c.getInput().getType()))
        return mlir::WalkResult::advance();
      floatReals = true;
      return mlir::WalkResult::interrupt();
    });
    // The functions called, directly or through other functions, from a
    // loop placed on the GPU (ADR 0068, section 7). Such a function runs
    // on the device as well as on the CPU, so its float operations are
    // proved from what both guarantee (Encoder::deviceOp).
    llvm::SmallVector<mlir::func::FuncOp> work;
    auto callees = [&](Operation *root) {
      root->walk([&](mlir::func::CallOp call) {
        auto callee = function(call.getCalleeAttr().getAttr());
        if (callee && deviceFns.insert(callee.getOperation()).second)
          work.push_back(callee);
      });
    };
    module.walk([&](mlir::scf::ForOp f) {
      if (f->hasAttr("pia.place"))
        callees(f.getOperation());
    });
    while (!work.empty())
      callees(work.pop_back_val().getOperation());
  }

  bool runsOnDevice(mlir::func::FuncOp fn) const {
    return deviceFns.contains(fn.getOperation());
  }

  // The module's function named `name`, or null.
  mlir::func::FuncOp function(mlir::StringAttr name) const {
    return functions.find(name);
  }

  // An axiom's triggers depend only on the module, so they are found once
  // here rather than for every axiom in every query that uses a theory.
  const AxiomTriggers &triggersOf(mlir::ModuleOp module,
                                  mlir::func::FuncOp axiom) const {
    std::lock_guard<std::mutex> lock(triggersMutex);
    auto [it, fresh] = triggers.try_emplace(axiom.getOperation());
    if (fresh)
      it->second = axiomTriggers(module, axiom);
    return it->second;
  }

  FunctionIndex functions;
  bool floatReals = false;
  llvm::DenseSet<Operation *> deviceFns;
  // std::map: queries on other threads hold references into it.
  mutable std::map<Operation *, AxiomTriggers> triggers;
  mutable std::mutex triggersMutex;

public:
  // Where each op of a function is in its code: ops are numbered in
  // program order, each before the ops in its regions, so that asking what
  // encloses what, and what comes first, takes no walk of a deep nest.
  struct CodeOrder {
    explicit CodeOrder(mlir::func::FuncOp fn) { number(fn.getOperation()); }

    bool before(Operation *a, Operation *b) const {
      return spans_.lookup(a).first < spans_.lookup(b).first;
    }
    // Whether `op` is `outer` or inside it.
    bool encloses(Operation *outer, Operation *op) const {
      auto [first, last] = spans_.lookup(outer);
      unsigned at = spans_.lookup(op).first;
      return first <= at && at <= last;
    }
    // Whether `op` is in the block of `sibling`, or nested in it.
    bool inBlockOf(Operation *sibling, Operation *op) const {
      mlir::Block *block = sibling->getBlock();
      unsigned at = spans_.lookup(op).first;
      return spans_.lookup(&block->front()).first <= at &&
             at <= spans_.lookup(&block->back()).second;
    }

  private:
    void number(Operation *op) {
      unsigned first = ++count_;
      for (mlir::Region &region : op->getRegions())
        for (mlir::Block &block : region)
          for (Operation &inner : block)
            number(&inner);
      spans_[op] = {first, count_};
    }
    unsigned count_ = 0;
    // Its number, and the last one inside it.
    llvm::DenseMap<Operation *, std::pair<unsigned, unsigned>> spans_;
  };
  // A use of a buffer, and the buffers (or addresses) that the user makes
  // of it, which are the same storage.
  struct BufferUse {
    Value buffer;
    Operation *user;
    llvm::SmallVector<Value, 2> makes;
  };
  // What Encoder::usedAfter asks of a function's code, found once for all
  // its queries.
  struct BufferUses {
    explicit BufferUses(mlir::func::FuncOp fn) : order(fn) {}
    CodeOrder order;
    llvm::DenseSet<Value> buffers;
    std::vector<BufferUse> uses; // in program order
    // The buffers in use after an op, for those from outside a loop.
    std::map<std::pair<Operation *, Operation *>, llvm::DenseSet<Value>> live;
    std::mutex mutex; // of `live`
  };
  mutable std::mutex usesMutex;
  mutable std::map<Operation *, std::unique_ptr<BufferUses>> uses;

  // Answers that depend only on the code, which every query of a function
  // asks again: whether a function stores to a parameter
  // (Encoder::callStores).
  template <typename K> struct Answers {
    std::optional<bool> find(const K &key) const {
      std::lock_guard<std::mutex> lock(mutex_);
      auto it = known_.find(key);
      return it == known_.end() ? std::nullopt : std::optional(it->second);
    }
    void add(const K &key, bool answer) const {
      std::lock_guard<std::mutex> lock(mutex_);
      known_[key] = answer;
    }

  private:
    mutable std::mutex mutex_;
    mutable llvm::DenseMap<K, bool> known_;
  };
  Answers<std::pair<Operation *, unsigned>> stores;
};

// A constant a query declares, so its model value can be read.
struct Decl {
  std::string exported; // the SMT-LIB name
  std::string display;  // the name shown in a counterexample
  solve::Sort sort;
  // A quantifier's witness, or a call's value at it, which the
  // counterexample shows first (#1264).
  bool lead = false;
  // A field the query only passes to uninterpreted functions or compares
  // with constants, such as a container's allocator fields: its value
  // explains nothing, so the counterexample only counts it (#1264).
  bool folded = false;
};

// What the lead query of a spread's ownership goal shows (#76): the two
// iterations and the cell are its first witnesses, and the last says
// which access of the other iteration reaches it.
struct Race {
  std::string buffer; // empty for any other goal
  std::string var;    // the spread's variable
  struct Kind {
    bool writes = false; // or reads
    bool passes = false; // the cells to a call, which may do so
  };
  Kind here;                // the goal's access
  std::vector<Kind> others; // each access of the other's
};

// A goal's query as the encoder made it: what solving reads (the base,
// Solve.h), and what only the report and the encoder's callers read.
// Whether a term is a constant, which makes a product or a quotient linear.
struct Query : solve::Query {
  std::string smtlib;
  std::vector<Decl> decls, witnesses;
  std::vector<ParamSymbols> params;
  // The lead query, which names a failed goal's witnesses (#1264): its
  // script, its witnesses and the calls at them, and the symbols its
  // counterexample reads, the goal's and then those.
  std::string leadSmtlib;
  // The lead query with spec definitions over their parameters (#618).
  std::string definedLead;
  std::vector<Decl> leads;
  Race race; // of a spread's ownership goal
  std::vector<solve::Symbol> leadSymbols;
  bool reached = false;
  bool theories = false;              // it applies a theory function
  bool lostAxiom = false;             // an axiom it could not encode
  bool leftUnshown = false;           // Encoder::showByBody would add to it
  std::set<std::string> opaque;       // opaque functions left unrevealed
  std::vector<std::string> contracts; // callees whose ensures it assumes
  std::vector<std::string> untrackedContracts; // of those, never tracked
  QueryShape shape;                            // what it holds (#1142)
};

// What the core file says of the goals' queries (--core-file), gathered as
// they are built, on many threads.
struct CoreTerms {
  std::mutex mutex;
  llvm::DenseMap<Operation *, core::Terms> functions;
  // By outcome, and whether it is the fallback's query, which has more facts.
  std::map<std::pair<size_t, bool>, core::Asked> goals;
  // What each loop does, as the query of the first outcome that comes after it
  // has it.
  llvm::DenseMap<Operation *, std::pair<size_t, core::Loop>> loops;
  // The term of each value of the code, as the query of the first outcome
  // whose facts or claim read it has it.
  llvm::DenseMap<Value, std::pair<size_t, uint32_t>> values;
  // The same of the length of each buffer.
  llvm::DenseMap<Value, std::pair<size_t, uint32_t>> lengths;
  std::set<std::pair<std::string, unsigned>> widths; // of functions encoded
  // How the arguments of each specification function's calls were made.
  std::map<std::pair<std::string, unsigned>, std::set<std::string>> calledAs;
  // The buffers that each function's goals read elements of.
  std::map<std::pair<std::string, unsigned>,
           std::map<std::pair<std::string, std::string>, mlir::Type>>
      buffers;
};

// A function's loop invariants, in one fixed order, by which a tracked
// query names the invariant it assumes (#758).
llvm::SmallVector<Operation *> invariantOps(mlir::func::FuncOp fn);

// The widest encoding, which holds the product of eight 64-bit values.
constexpr unsigned kMaxWidth = 516;

// How many bits the encoding of `fn` has for a number, or more than
// kMaxWidth where its contracts compute one that needs more, which the
// verifier refuses. `symbols`, when given, indexes the module's functions;
// verifyModule makes it once for all of them.
unsigned encodingWidth(mlir::ModuleOp module, mlir::func::FuncOp fn,
                       mlir::SymbolTable *symbols = nullptr);

Query buildQuery(
    mlir::ModuleOp module, const ModuleScan &scan, mlir::func::FuncOp fn,
    unsigned width, int target, std::vector<Goal> &goals,
    bool allAxioms = false, bool vacuity = false, bool presburgerStage = false,
    const std::function<bool(const std::string &)> &known = nullptr,
    bool trackPremises = false, bool guards = false, bool paramDefs = false,
    bool showBodies = true, CoreTerms *coreFile = nullptr, size_t outcome = 0,
    bool dropUnrelated = false);

// The consistency check's query for a trusted theory: its axioms and those
// they bring, encoded as a goal's axioms are.
Query buildTheoryQuery(mlir::ModuleOp module, const ModuleScan &scan,
                       mlir::func::FuncOp axiom, const std::string &theory);

} // namespace pia::verify

#endif // PIA_VERIFY_QUERIES_H
