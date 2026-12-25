#include "verify/Verifier.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <climits>
#include <cstdlib>
#include <functional>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <set>
#include <string>
#include <thread>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>

#include "dialect/PiaDialect.h"
#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/Dialect/SMT/IR/SMTDialect.h"
#include "mlir/Dialect/SMT/IR/SMTOps.h"
#include "mlir/Dialect/SMT/IR/SMTTypes.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/Dominance.h"
#include "mlir/IR/Iterators.h"
#include "mlir/Target/SMTLIB/ExportSMTLIB.h"
#include "pia-solve/Signature.h"
#include "sema/Sema.h"
#include "support/Cat.h"
#include "transforms/ScalarizeRecords.h"
#include "verify/Accesses.h"
#include "verify/CoreFile.h"
#include "verify/GoalFile.h"
#include "verify/GoalKey.h"
#include "verify/Presburger.h"
#include "verify/Reindex.h"
#include "verify/Repeats.h"
#include "verify/Solve.h"
#include "verify/Strategy.h"
#include "verify/Triggers.h"
#include "verify/Workers.h"
#include "z3++.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/STLFunctionalExtras.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Config/llvm-config.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SHA256.h"
#include "llvm/Support/SaveAndRestore.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::verify {

// Set on a module while it is verified with reachability probes (#685), so
// every query of a function raises them and its goals keep their indices.
constexpr llvm::StringLiteral kProbeArms = "pia.probe_arms";

using contract::ObligationKind;
using llvm::APInt;
using mlir::Location;
using mlir::OpBuilder;
using mlir::Operation;
using mlir::Type;
using mlir::Value;

std::string formatLoc(Location loc) {
  std::string out = "?";
  loc->walk([&](Location l) {
    if (auto f = mlir::dyn_cast<mlir::FileLineColLoc>(l)) {
      out = cat(f.getFilename().str(), ":", f.getLine(), ":", f.getColumn());
      return mlir::WalkResult::interrupt();
    }
    return mlir::WalkResult::advance();
  });
  return out;
}

namespace {

// A callee as the program names it: a function that takes module state is
// `__pia_stateful_<name>` behind its entry wrapper (ADR 0120).
std::string shownCallee(llvm::StringRef callee) {
  callee.consume_front("__pia_stateful_");
  return callee.str();
}

constexpr unsigned kBoundWidth = 128;

// The SMT-LIB sort of `real` (see Encoder::realType).
constexpr llvm::StringLiteral kRealSort = "Real";

// The solving library (ADR 0115).
using solve::cacheLookup;
using solve::cacheStore;
using solve::canIntBlast;
using solve::coreAxioms;
using solve::goalHash;
using solve::keyed;
using solve::kTheoryCheckRlimit;
using solve::kTrackedTimeoutMs;
using solve::rlimitCount;
using solve::scriptOf;
using solve::SolverCost;
using solve::solverCost;
using solve::tracked;

// The SMT-LIB names of a recursive type's datatype (ADR 0047) and its
// functions start with this, which no Pia name can: `rec` is a keyword.
using solve::kRecPrefix;

// The SMT-LIB functions the encoder declares under their own names because
// the smt dialect has no op for them (Encoder::interpreted).
constexpr llvm::StringLiteral kInterpreted[] = {
    "+", "-", "*", "/", "<", "<=", ">", ">=", "to_real", "bv2int"};

// On a quantifier of a query: where it comes from (QueryShape).
constexpr llvm::StringLiteral kOriginAttr = "pia.origin";
constexpr llvm::StringLiteral kFromLaw = "law", kFromSpec = "spec",
                              kFromContract = "contract", kFromData = "data";

// Marks the declaration of a module's spec function in a query.
constexpr llvm::StringLiteral kSpecFunAttr = "pia.spec_fun";

// A function's loop invariants, in one fixed order, by which a tracked
// query names the invariant it assumes (#758).
llvm::SmallVector<Operation *> invariantOps(mlir::func::FuncOp fn) {
  llvm::SmallVector<Operation *> out;
  fn.walk([&](contract::InvariantOp inv) { out.push_back(inv); });
  return out;
}

// A spec function is declared when a query asks for it, but one the query
// never applies is dropped before export. Z3's search depends on
// what a query declares, so a function a library adds must not change the
// cost of a proof that never uses it.
void dropUnusedSpecFuns(mlir::Block &block) {
  llvm::SmallVector<Operation *> dead;
  for (Operation &op : block)
    if (op.hasAttr(kSpecFunAttr) && op.use_empty())
      dead.push_back(&op);
  for (Operation *op : dead)
    op->erase();
}

// The symbols of `text`, an SMT-LIB script: what lies between whitespace
// and parentheses, with a `|quoted|` symbol taken whole.
static void addSymbols(llvm::StringRef text, llvm::StringSet<> &out) {
  size_t i = 0;
  while (i < text.size()) {
    char c = text[i];
    if (c == '(' || c == ')' || llvm::isSpace(c)) {
      ++i;
      continue;
    }
    size_t start = i;
    if (c == '|') {
      size_t close = text.find('|', i + 1);
      i = close == llvm::StringRef::npos ? text.size() : close + 1;
    } else {
      while (i < text.size() && text[i] != '(' && text[i] != ')' &&
             !llvm::isSpace(text[i]))
        ++i;
    }
    out.insert(text.slice(start, i));
  }
}

// `script` without the declarations of Real-valued functions and constants
// it never uses. The encoder declares every spec function of a module that
// uses a theory, and the constants of facts a slice left out, and an unused
// symbol of sort Real still makes Z3 treat a bit-vector goal as one over
// reals: `real (c + 1) = real c + 1.0` on a usize cost 33.7M rlimit in
// Pia.Float.Attention, which imports Pia.Float.Exp's theory, and 3k
// without them.
static std::string withoutUnusedSymbols(const std::string &script) {
  static constexpr llvm::StringLiteral kDecls[] = {"(declare-fun ",
                                                   "(declare-const "};
  auto declPrefix = [](llvm::StringRef line) -> size_t {
    for (llvm::StringRef d : kDecls)
      if (line.starts_with(d))
        return d.size();
    return 0;
  };
  llvm::StringSet<> used;
  llvm::SmallVector<llvm::StringRef> lines;
  llvm::StringRef(script).split(lines, '\n');
  for (llvm::StringRef line : lines)
    if (!declPrefix(line))
      addSymbols(line, used);
  std::string out;
  out.reserve(script.size());
  for (size_t k = 0; k < lines.size(); ++k) {
    llvm::StringRef line = lines[k];
    if (size_t at = declPrefix(line)) {
      llvm::StringRef rest = line.drop_front(at);
      llvm::StringRef name = rest.starts_with("|")
                                 ? rest.take_front(rest.find('|', 1) + 1)
                                 : rest.take_until([](char c) {
                                     return c == ' ' || c == '(' || c == ')';
                                   });
      // Only the Real ones: dropping an unused bit-vector or array
      // declaration changes nothing they decide but Z3's search, which
      // made Pia.Compress.Huffman 79% costlier.
      if (!name.empty() && !used.count(name) && rest.contains(kRealSort))
        continue;
    }
    out.append(line.begin(), line.end());
    if (k + 1 < lines.size())
      out.push_back('\n');
  }
  return out;
}

// The exported query with the declarations of interpreted functions and of
// the Real sort removed, so that Z3 reads them as SMT-LIB's own.
std::string interpretedSMTLIB(const std::string &smtlib) {
  std::string out;
  size_t pos = 0;
  while (pos < smtlib.size()) {
    size_t end = smtlib.find('\n', pos);
    if (end == std::string::npos) end = smtlib.size();
    llvm::StringRef line(smtlib.data() + pos, end - pos);
    pos = end + 1;
    // Every line is looked at, and most are assertions, so the declarations
    // are matched without building a string per line: building them was
    // half the time of exporting a query.
    llvm::StringRef rest = line;
    bool drop = false;
    if (rest.consume_front("(declare-sort ")) {
      drop = (rest.starts_with(kRealSort) &&
              rest.drop_front(kRealSort.size()) == " 0)") ||
             rest.starts_with(kRecPrefix);
    } else if (rest.consume_front("(declare-fun ")) {
      // A datatype and its functions are declared together (withDatatypes).
      drop = rest.starts_with(kRecPrefix);
      for (llvm::StringRef f : kInterpreted)
        if (rest.starts_with(f) && rest.drop_front(f.size()).starts_with(" ("))
          drop = true;
    } else if (rest.consume_front("(declare-const ")) {
      drop = rest.starts_with(kRecPrefix);
    }
    if (drop) continue;
    out.append(line.begin(), line.end()).push_back('\n');
  }
  return withoutUnusedSymbols(out);
}

APInt bound(const APInt &v, unsigned width) { return v.sextOrTrunc(width); }

// A proof goal, found by walking a function in order. The same walk runs
// once to list the goals and once per goal to build its query, so goals
// are identified by their position.
struct Goal {
  ObligationKind kind;
  Operation *op;
  std::string claim;
  bool skipped = false;
  std::string reason = {};     // why it was skipped
  bool byIntervals = false;    // the operand types already prove it
  // A reachability probe (#685): which arm of the `scf.if` at `op` (0 for
  // then, 1 for else) the goal `false` stands at. Proving it shows the arm
  // cannot run. It is never assumed, reported or counted.
  int probeArm = -1;
  // In a spec function's body, under the guard of a `&&`, `||` or `==>`
  // (#973): if it fails, the function is asked again with the guards.
  bool guarded = false;
};

std::string opSpelling(Operation *op) {
  if (mlir::isa<AddOp>(op)) return "'+'";
  if (mlir::isa<SubOp>(op)) return "'-'";
  if (mlir::isa<MulOp>(op)) return "'*'";
  if (mlir::isa<DivOp>(op)) return "'/'";
  if (mlir::isa<RemOp>(op)) return "'%'";
  if (mlir::isa<BAndOp>(op)) return "'&'";
  if (mlir::isa<BOrOp>(op)) return "'|'";
  if (mlir::isa<BXorOp>(op)) return "'^'";
  if (mlir::isa<ShlOp>(op)) return "'<<'";
  if (mlir::isa<ShrOp>(op)) return "'>>'";
  return cat("'", op->getName().getStringRef().str(), "'");
}

template <typename T>
std::optional<OverflowMode> overflowMode(Operation *op) {
  if (auto o = mlir::dyn_cast<T>(op)) return o.getOverflow();
  return std::nullopt;
}

std::optional<OverflowMode> arithMode(Operation *op) {
  if (auto m = overflowMode<AddOp>(op)) return m;
  if (auto m = overflowMode<SubOp>(op)) return m;
  if (auto m = overflowMode<MulOp>(op)) return m;
  if (auto m = overflowMode<DivOp>(op)) return m;
  if (auto m = overflowMode<RemOp>(op)) return m;
  if (auto m = overflowMode<BAndOp>(op)) return m;
  if (auto m = overflowMode<BOrOp>(op)) return m;
  if (auto m = overflowMode<BXorOp>(op)) return m;
  if (auto m = overflowMode<ShlOp>(op)) return m;
  if (auto m = overflowMode<ShrOp>(op)) return m;
  return std::nullopt;
}

// The storage width of a shift's left operand: the amount must be below it.
unsigned shiftWidth(Operation *op) {
  return mlir::cast<IntType>(op->getOperand(0).getType()).getStorageWidth();
}

// The buffer whose storage a value views: itself, unless it is a slice.
Value rootBuffer(Value buffer) {
  while (auto s = buffer.getDefiningOp<SliceOp>()) buffer = s.getBuffer();
  return buffer;
}

// The buffer whose array `arrays` holds for a value's storage: as
// rootBuffer, but stopping at a slice that has an array of its own, as a
// callee's returned slice has at a call (#1287).
Value anchoredBuffer(Value buffer, const llvm::DenseMap<Value, Value> &arrays) {
  while (auto s = buffer.getDefiningOp<SliceOp>()) {
    if (arrays.count(buffer))
      break;
    buffer = s.getBuffer();
  }
  return buffer;
}

std::string shiftClaim(Operation *op) {
  return cat("the shift amount is less than ", shiftWidth(op));
}

// `i32 x` of a float: the claim of its goal (Encoder::floatFits).
std::string floatFitsClaim(FloatToIntOp op) {
  return cat("the float is a number that fits in ",
             sema::typeName(op.getType()), " when truncated");
}

bool isContractSink(Operation *op) {
  return mlir::isa<contract::RequiresOp, contract::EnsuresOp, contract::CheckOp,
                   contract::HoldsOp, contract::InvariantOp,
                   contract::DecreasesOp, contract::AssertOp,
                   contract::AssumeOp, contract::ObligationOp, contract::OldOp,
                   contract::YieldOp, contract::TriggerOp>(op);
}

bool insideQuantifier(Operation *op) {
  return op->getParentOfType<contract::ForallOp>() ||
         op->getParentOfType<contract::ExistsOp>();
}

// A symbol as an SMT-LIB simple symbol: a concept's requirement in a
// generic proof is `Function<f, t, bool>.apply`, and a generated theory
// instance is `M.gen<f32, 4>.vec`; commas, spaces or quotes would end it.
std::string smtSymbol(llvm::StringRef name) {
  std::string out;
  for (char c : name) {
    if (c == ' ') continue;
    // A function parameter's stand-in type, `p#type` (ADR 0044, step 6).
    if (c == ',')
      out += '.';
    else if (c == '#')
      out += '!';
    else if (c == ':')
      out += '$';
    else if (std::isalnum(static_cast<unsigned char>(c)) ||
             std::strchr("~!@$%^&*_-+=<>.?/", c))
      out += c;
    else
      out += '_';
  }
  return out;
}

// A lambda passed as a function object is its closure's `apply`, whose
// first parameter is the closure. One that captures nothing is a record
// with no fields, which has one value (ADR 0044).
static bool closureParam(mlir::func::FuncOp f, Type t) {
  auto r = mlir::dyn_cast<RecordType>(t);
  return r && r.getFieldTypes().empty() &&
         f.getSymName().starts_with("apply[lambda@");
}

// An atomic op (ADR 0052): another task may write the cell between any two
// of them, so a function that has one never defines a value.
bool isAtomicOp(Operation *op) {
  return mlir::isa<AtomicNewOp, AtomicLoadOp, AtomicStoreOp, AtomicRmwOp,
                   AtomicCasOp, FenceOp>(op);
}

// An imported function of scalars: to the solver, an uninterpreted
// function with the interface's contract, wherever it is called.
bool contractOnly(mlir::func::FuncOp f) {
  if (!f || f.isExternal() || !f->hasAttr(PiaDialect::getImportAttrName()) ||
      f.getNumResults() != 1)
    return false;
  auto scalar = [](Type t) { return mlir::isa<IntType>(t) || t.isInteger(1); };
  if (!scalar(f.getFunctionType().getResult(0))) return false;
  // A float parameter is its bits, as in pureScalar.
  for (Type t : f.getFunctionType().getInputs())
    if (!scalar(t) && !mlir::isa<mlir::FloatType>(t))
      return false;
  return true;
}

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

// An ordinary function whose body is a definition: one scalar result,
// scalar parameters, and a body of arithmetic, comparisons, pure `if`s and
// calls of such functions, with no loop, buffer or abort and no recursion.
// It always returns, with exactly the value its body computes. A lambda
// passed to a higher-order function is usually one (ADR 0044), and so is
// the wrapper that gives a named function an arrow's contract.
bool pureScalar(mlir::func::FuncOp f, llvm::DenseMap<Operation *, bool> &memo,
                const FunctionIndex *index = nullptr) {
  // An imported function's body is in its module: here it is an
  // arbitrary value with the interface's contract, which is not a
  // definition (ADR 0039).
  if (!f || f.isExternal() || f->hasAttr(PiaDialect::getSpecAttrName()) ||
      f->hasAttr(PiaDialect::getImportAttrName()) || f->hasAttr("pia.extern") ||
      f->hasAttr(PiaDialect::getAbstractAttrName()) ||
      f->hasAttr("pia.lemma") || f->hasAttr("pia.generic_eq") ||
      f->hasAttr("pia.reference") || f->hasAttr("pia.proxy") ||
      f.getNumResults() != 1)
    return false;
  auto scalar = [](Type t) { return mlir::isa<IntType>(t) || t.isInteger(1); };
  if (!scalar(f.getFunctionType().getResult(0))) return false;
  // A float parameter is its bits, a term like an integer's, so a test of
  // floats such as `to_bits a = to_bits b` is a definition too.
  for (auto [i, t] : llvm::enumerate(f.getFunctionType().getInputs()))
    if (!scalar(t) && !mlir::isa<mlir::FloatType>(t) &&
        !(i == 0 && closureParam(f, t)))
      return false;
  if (auto it = memo.find(f.getOperation()); it != memo.end())
    return it->second;
  memo[f.getOperation()] = false; // a cycle is recursion
  bool ok = true;
  f.walk([&](Operation *op) {
    if (auto c = mlir::dyn_cast<mlir::func::CallOp>(op)) {
      auto callee = FunctionIndex::callee(index, c);
      if (!contractOnly(callee) && !pureScalar(callee, memo, index))
        ok = false;
    } else if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp, AbortOp, LoadOp,
                         StoreOp>(op) ||
               isAtomicOp(op)) {
      ok = false;
    }
    for (Type t : op->getResultTypes())
      if (mlir::isa<ArrayType, SliceType>(t)) ok = false;
  });
  memo[f.getOperation()] = ok;
  return ok;
}

// A call in a contract of a pure function without a precondition raises
// no goal, so it is specification like the arithmetic around it, and its
// arguments may be guarded: `result < len xs ==> p xs.[result]`.
bool specCall(mlir::func::CallOp call, mlir::func::FuncOp caller,
              llvm::DenseMap<Operation *, bool> &memo,
              const FunctionIndex *index = nullptr) {
  auto callee = FunctionIndex::callee(index, call);
  if (!callee || callee == caller) return false;
  // A theory's or a generic proof's abstract function is a term too.
  bool abstract = callee->hasAttr(PiaDialect::getAbstractAttrName());
  if (!abstract && !pureScalar(callee, memo, index))
    return false;
  if (!abstract &&
      !callee.getBody().front().getOps<contract::RequiresOp>().empty())
    return false;
  // Arithmetic in an argument stays code, with its goals: exact, it could
  // pass a value outside the parameter's type.
  for (Value a : call.getOperands())
    if (Operation *d = a.getDefiningOp())
      if (!mlir::isa<LoadOp, mlir::func::CallOp>(d) &&
          !d->hasTrait<mlir::OpTrait::ConstantLike>())
        return false;
  return true;
}

// Specification ops compute only what contracts read. They have exact
// semantics and no obligations of their own: `ensures result <= a + b`
// means the mathematical sum, and a guarded `xs.[i]` in a contract may
// read past the end without failing.
// Whether `op` calls a function that only computes a value: a spec
// function, a theory's or a concept's uninterpreted function, or a pure
// function of scalars (no loop, call, buffer or abort). In a contract such
// a call is specification like any other op, so a guarded `less xs.[i] v`
// reads xs.[i] only where the guard holds.
bool pureCallUncached(Operation *op, const FunctionIndex *index) {
  auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
  if (!call) return false;
  auto f = FunctionIndex::callee(index, call);
  if (!f || f->hasAttr(PiaDialect::getLemmaAttrName())) return false;
  if (f->hasAttr(PiaDialect::getSpecAttrName()) ||
      f->hasAttr(PiaDialect::getAbstractAttrName()) ||
      f->hasAttr("pia.generic_eq"))
    return true;
  if (f.isExternal() || f.getNumResults() != 1) return false;
  auto scalar = [](Type t) { return mlir::isa<IntType>(t) || t.isInteger(1); };
  if (!scalar(f.getFunctionType().getResult(0))) return false;
  for (Type t : f.getFunctionType().getInputs())
    if (!scalar(t)) return false;
  bool ok = true;
  f.walk([&](Operation *inner) {
    if (mlir::isa<mlir::func::CallOp, mlir::scf::ForOp, mlir::scf::WhileOp,
                  AbortOp, LoadOp, StoreOp>(inner) ||
        isAtomicOp(inner))
      ok = false;
  });
  return ok;
}

// specOps asks once per call per round, and a symbol lookup scans the
// module, so the answer is kept per call.
bool pureCall(Operation *op, llvm::DenseMap<Operation *, bool> &memo,
              const FunctionIndex *index) {
  auto it = memo.find(op);
  if (it != memo.end()) return it->second;
  bool r = pureCallUncached(op, index);
  memo[op] = r;
  return r;
}

llvm::DenseSet<Operation *> specOps(mlir::func::FuncOp fn,
                                    const FunctionIndex *index = nullptr) {
  llvm::DenseSet<Operation *> spec;
  llvm::DenseMap<Operation *, bool> pure, pureCalls;
  bool changed = true;
  while (changed) {
    changed = false;
    // Users before what they use, so a chain of n ops, each used only by
    // the next, settles in one round rather than n (#642). The rounds still
    // run to the same fixed point, since each rule only adds.
    fn.walk<mlir::WalkOrder::PostOrder, mlir::ReverseIterator>([&](Operation
                                                                       *op) {
      if (spec.contains(op))
        return;
      bool isSpec = false;
      if (insideQuantifier(op)) {
        isSpec = true;
      } else if (auto y = mlir::dyn_cast<mlir::scf::YieldOp>(op)) {
        isSpec = mlir::isa<mlir::scf::IfOp>(y->getParentOp()) &&
                 spec.contains(y->getParentOp());
      } else if (op->getNumResults() > 0 &&
                 !mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(op) &&
                 (!mlir::isa<mlir::func::CallOp>(op) ||
                  pureCall(op, pureCalls, index) ||
                  specCall(mlir::cast<mlir::func::CallOp>(op), fn, pure,
                           index))) {
        isSpec = true;
        bool anyUser = false;
        for (Value r : op->getResults())
          for (Operation *u : r.getUsers()) {
            anyUser = true;
            if (!isContractSink(u) && !spec.contains(u))
              isSpec = false;
          }
        if (!anyUser)
          isSpec = false;
        if (auto ifOp = mlir::dyn_cast<mlir::scf::IfOp>(op)) {
          // Only a pure `if` is a specification.
          ifOp.walk([&](Operation *inner) {
            if (mlir::isa<StoreOp, mlir::func::CallOp>(inner)) isSpec = false;
          });
        }
      }
      if (isSpec) {
        spec.insert(op);
        changed = true;
      }
    });
  }
  return spec;
}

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

// The function at the heart of the verifier: a symbolic walk of one
// function that encodes its ops in the smt dialect.
// Whether `t` is, or holds, a value of a recursive type (ADR 0047).
bool holdsRecursive(Type t) {
  if (mlir::isa<RecType>(t)) return true;
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return holdsRecursive(a.getElementType());
  if (auto sl = mlir::dyn_cast<SliceType>(t))
    return holdsRecursive(sl.getElementType());
  if (auto r = mlir::dyn_cast<RecordType>(t))
    return llvm::any_of(r.getFieldTypes(), holdsRecursive);
  return false;
}

// Whether a function takes, makes or returns a recursive value.
bool touchesRecursive(mlir::func::FuncOp fn) {
  auto ft = fn.getFunctionType();
  if (llvm::any_of(ft.getInputs(), holdsRecursive) ||
      llvm::any_of(ft.getResults(), holdsRecursive))
    return true;
  return fn
      .walk([](Operation *op) {
        for (Type t : op->getResultTypes())
          if (holdsRecursive(t)) return mlir::WalkResult::interrupt();
        for (Type t : op->getOperandTypes())
          if (holdsRecursive(t)) return mlir::WalkResult::interrupt();
        return mlir::WalkResult::advance();
      })
      .wasInterrupted();
}

// The buffers an op writes: a store's, a copy's destination, and those a
// call passes as `out` or `inout`.
llvm::SmallVector<Value> buffersWritten(mlir::ModuleOp module, Operation *op) {
  llvm::SmallVector<Value> out;
  if (auto st = mlir::dyn_cast<StoreOp>(op)) out.push_back(st.getBuffer());
  if (auto cp = mlir::dyn_cast<CopyOp>(op)) out.push_back(cp.getDst());
  if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
    if (auto callee = module.lookupSymbol<mlir::func::FuncOp>(call.getCallee()))
      for (unsigned i = 0; i < call.getNumOperands(); ++i) {
        if (!mlir::isa<ArrayType, SliceType>(call.getOperand(i).getType()))
          continue;
        auto mods = callee.getArgAttrOfType<mlir::StringAttr>(
            i, PiaDialect::getModifiersAttrName());
        if (mods && (sema::hasModifier(mods.getValue(), "out") ||
                     sema::hasModifier(mods.getValue(), "inout")))
          out.push_back(call.getOperand(i));
      }
  return out;
}

// The proof sees a recursive value as a value (ADR 0047, section 3): a
// buffer in its payload, such as a box's slot, holds what it held when
// the value was built. That is what the memory holds while the buffer is
// owned only by the value, which is why the function may not write a
// buffer after building a value with it, nor write a buffer taken out of
// one. Why a function does, or nothing.
std::optional<std::string> recursiveAliasing(mlir::ModuleOp module,
                                             mlir::func::FuncOp fn) {
  llvm::SmallVector<RecMakeOp> makes;
  fn.walk([&](RecMakeOp m) { makes.push_back(m); });
  std::optional<std::string> why;
  mlir::DominanceInfo dom(fn);
  fn.walk([&](Operation *op) {
    for (Value b : buffersWritten(module, op)) {
      Value root = rootBuffer(b);
      if (root.getDefiningOp<RecPayloadOp>()) {
        why = "it writes a buffer taken out of a recursive value, which "
              "the verifier sees as a value; write a copy instead";
        return mlir::WalkResult::interrupt();
      }
      // A view of the buffer's storage counts as the buffer. A write in a
      // loop that also builds the value comes after the value of an
      // earlier iteration, even where it comes first in the body.
      auto inSameLoop = [&](Operation *m) {
        for (Operation *l = op->getParentOp(); l && l != fn.getOperation();
             l = l->getParentOp())
          if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp,
                        mlir::scf::ParallelOp>(l) &&
              l->isAncestor(m))
            return true;
        return false;
      };
      // A write comes first when it dominates the value's construction,
      // or when it is nested in an op that comes before the construction
      // in the construction's block, as a write in a loop that fills a
      // buffer before the value is built from it.
      auto before = [&](Operation *m) {
        if (dom.properlyDominates(op, m))
          return true;
        // The innermost block that holds both: there, the op holding the
        // write must come before the op holding the construction.
        for (Operation *mm = m; mm && mm != fn.getOperation();
             mm = mm->getParentOp())
          if (Operation *a = mm->getBlock()->findAncestorOpInBlock(*op))
            return a != mm && a->isBeforeInBlock(mm);
        return false;
      };
      for (RecMakeOp m : makes)
        if (llvm::any_of(m.getPayload(),
                         [&](Value p) { return rootBuffer(p) == root; }) &&
            (!before(m.getOperation()) || inSameLoop(m.getOperation()))) {
          why = "it writes a buffer after building a recursive value "
                "with it, which the verifier sees as the buffer's contents "
                "when it was built";
          return mlir::WalkResult::interrupt();
        }
    }
    return mlir::WalkResult::advance();
  });
  return why;
}

class Encoder {
public:
  // Lists the goals when `target` is negative; otherwise stops at goal
  // `target` and asserts its negation.
  Encoder(mlir::ModuleOp module, const ModuleScan &scan, mlir::func::FuncOp fn,
          unsigned width, int target, OpBuilder &builder,
          std::vector<Goal> &goals)
      : module_(module), scan_(scan), fn_(fn), width_(width), target_(target),
        b_(builder), goals_(goals), ctx_(builder.getContext()),
        loc_(builder.getUnknownLoc()), spec_(specOps(fn, &scan.functions)),
        solverBlock_(builder.getInsertionBlock()) {
    // `@fuel(n)` on a lemma, written or from a tactic's fuel hint,
    // unfolds every spec function at least n levels in its proof.
    if (fn->hasAttr(PiaDialect::getLemmaAttrName()))
      if (auto a = fn->getAttrOfType<mlir::IntegerAttr>(
              PiaDialect::getFuelAttrName()))
        minFuel_ = static_cast<unsigned>(a.getInt());
    floatReals_ = scan.floatReals;
    deviceFn_ = scan.runsOnDevice(fn);
  }

  // Whether the float operation `op` may run on the GPU: it is in a loop
  // placed there, or in a function such a loop calls. The Apple GPU is not
  // IEEE 754 at the bottom of the range. Measured on an M3 (tests/gpu's
  // float_litmus), it rounds +, - and * to nearest like the CPU, but
  // reads a subnormal operand as zero and gives zero for a subnormal
  // result. So an operation that may run there gets its own function of
  // the bits, and error facts that hold with or without the flushing
  // (deviceSlack), which the CPU's operation meets too. A contract's
  // float operations are IEEE's whatever the code around them does.
  bool deviceOp(Operation *op) {
    if (isGhostOp(op))
      return false;
    if (deviceFn_)
      return true;
    for (Operation *p = op->getParentOp(); p; p = p->getParentOp())
      if (mlir::isa<mlir::scf::ForOp>(p) && p->hasAttr("pia.place"))
        return true;
    return false;
  }

  // The sort of a declared constant, so its model value can be read.
  using Sort = solve::Sort;

  struct Decl {
    std::string exported;  // the SMT-LIB name
    std::string display;   // the name shown in a counterexample
    Sort sort;
    // A quantifier's witness, or a call's value at it, which the
    // counterexample shows first (#1264).
    bool lead = false;
    // A field the query only passes to uninterpreted functions or compares
    // with constants, such as a container's allocator fields: its value
    // explains nothing, so the counterexample only counts it (#1264).
    bool folded = false;
  };

  void run() {
    // Recursive values are datatypes (ADR 0047, step 2). Where their
    // encoding does not hold, every goal of the function is unproved,
    // which is a compile error unless --allow-unproved accepts it.
    if (touchesRecursive(fn_)) {
      std::optional<std::string> why = recursiveAliasing(module_, fn_);
      if (!why && fn_->hasAttr("pia.generic_proof"))
        why = "a generic's proof over recursive values is not supported "
              "yet (ADR 0047)";
      if (!why)
        for (auto d : module_.getOps<DatatypeOp>())
          if (const RecInfo *ri = recInfo(d.getSymName()); !ri || !ri->ok) {
            why = cat("the payload of a constructor of '", d.getSymName().str(),
                      "' cannot be encoded yet");
            break;
          }
      if (why) {
        fn_.walk([&](Operation *op) {
          for (auto &[kind, claim] : describe(op))
            skipped(kind, op, claim, cat("not verified: ", *why));
        });
        return;
      }
    }
    declareSpecFunctions();
    mlir::Block &entry = fn_.getBody().front();
    for (unsigned i = 0; i < entry.getNumArguments(); ++i) declareParam(entry.getArgument(i), i);
    recFacts_ = fn_.walk([&](Operation *op) {
                     if (mlir::isa<RecMeasureOp>(op))
                       return mlir::WalkResult::interrupt();
                     if (auto c = mlir::dyn_cast<mlir::func::CallOp>(op);
                         c && c.getCallee() == fn_.getSymName())
                       return mlir::WalkResult::interrupt();
                     return mlir::WalkResult::advance();
                   }).wasInterrupted();
    if (recFacts_)
      for (mlir::BlockArgument a : entry.getArguments())
        if (auto rt = mlir::dyn_cast<RecType>(a.getType()))
          if (Value v = term(a)) recLeast(v, rt);
    entryArrays_ = arrays_;
    entryInner_ = innerLengths_;
    walkBlock(entry, nullptr);
  }

  // Asserts the function's contract as stepCall reads it at a call, over
  // constants for the parameters, the results and what the call leaves in
  // the buffers it writes, each clause marked `requires` or `ensures`
  // (--core-file). A precondition with no term is stated as `false`, which
  // no call meets; a postcondition with none is one no call assumes.
  void runContract() {
    declareSpecFunctions();
    mlir::Block &entry = fn_.getBody().front();
    Demand pre;
    pre.call = true;
    for (unsigned i = 0; i < entry.getNumArguments(); ++i) {
      mlir::BlockArgument a = entry.getArgument(i);
      declareParam(a, i);
      if (mlir::isa<ArrayType, SliceType>(a.getType())) {
        pre.arrays[a] = arrays_.lookup(a);
        pre.lengths[a] = lengths_.lookup(a);
        if (holdsSlices(a.getType()))
          pre.inner[a] = innerLengths_.lookup(a);
        else if (testsMoved(fn_, i))
          pre.inner[a] = heldOf(a);
      } else {
        pre.values[a] = term(a);
      }
    }
    auto state = [&](Value p, llvm::StringRef what) {
      assertTerm(p)->setAttr("pia.axiom", b_.getStringAttr(what));
    };
    for (auto r : entry.getOps<contract::RequiresOp>()) {
      Value p = demand(r.getPredicate(), pre);
      state(p ? p : boolConst(false), "requires");
    }
    Demand post = pre;
    post.memo.clear();
    post.oldArrays = pre.arrays;
    post.oldInner = pre.inner;
    for (unsigned i = 0; i < entry.getNumArguments(); ++i) {
      mlir::BlockArgument a = entry.getArgument(i);
      if (pre.arrays.count(a) && isWritable(a)) {
        havocArray(a);
        made_.push_back(post.arrays[a] = arrays_.lookup(a));
        if (pre.inner.count(a))
          made_.push_back(post.inner[a] = holdsSlices(a.getType())
                                              ? innerLengths_.lookup(a)
                                              : heldOf(a));
      }
    }
    fn_.walk([&](mlir::func::ReturnOp ret) {
      for (Value v : ret.getOperands()) {
        if (post.values.count(v) || post.arrays.count(v))
          continue;
        if (mlir::isa<ArrayType, SliceType>(v.getType())) {
          Type sort = sortOf(v.getType());
          if (!sort)
            continue;
          made_.push_back(post.arrays[v] = declare(sort, "", false));
          if (auto t = mlir::dyn_cast<ArrayType>(v.getType()))
            post.lengths[v] = bv(APInt(64, t.getLength()));
          else
            made_.push_back(post.lengths[v] = declare(bvType(), "", false));
          post.values[v] = bv(0);
        } else if (auto h = havoc(v.getType())) {
          made_.push_back(post.values[v] = *h);
        }
      }
    });
    fn_.walk([&](contract::EnsuresOp e) {
      if (Value p = demand(e.getPredicate(), post))
        state(p, "ensures");
    });
  }

  // Asserts what calls of the function in a specification state of its
  // value, over constants for the parameters (--core-file): `always` for its
  // range, which holds of every argument, and `ensures` for its
  // postconditions and its body, which hold where each clause marked
  // `requires` does: the ranges of the parameters and its preconditions.
  void runMeaning() {
    declareSpecFunctions();
    mlir::Block &entry = fn_.getBody().front();
    Demand args;
    args.call = true;
    for (unsigned i = 0; i < entry.getNumArguments(); ++i) {
      mlir::BlockArgument a = entry.getArgument(i);
      declareParam(a, i);
      args.computed.insert(a);
      if (mlir::isa<ArrayType, SliceType>(a.getType())) {
        args.arrays[a] = arrays_.lookup(a);
        args.lengths[a] = lengths_.lookup(a);
        if (holdsSlices(a.getType()))
          args.inner[a] = innerLengths_.lookup(a);
        else if (testsMoved(fn_, i))
          args.inner[a] = heldOf(a);
      } else {
        args.values[a] = term(a);
      }
    }
    for (unsigned k = 0; k < fn_.getNumResults(); ++k) {
      Demand call = args;
      meaningOf_ = fn_.getOperation();
      (void)specCallAnew(fn_, k, call);
      meaningOf_ = nullptr;
    }
  }

  // Whether only the target goal's query has the constant `name`: a later
  // goal's may have another by that name.
  bool ownName(llvm::StringRef name) const {
    int n = 0;
    return name.consume_front("pia_") && !name.getAsInteger(10, n) &&
           n >= ownNames_;
  }
  // The constants of runContract that stand for what a call makes.
  llvm::ArrayRef<Value> made() const { return made_; }

  bool reachedTarget() const { return done_; }
  // The assertion of the target goal's negation, once it is reached.
  mlir::smt::AssertOp goalAssertion() const { return goalAssert_; }
  // The negated goal with its witnesses named, if it has any (#1264).
  Value leadTerm() const { return leadTerm_; }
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
  const Race &race() const { return race_; }
  const std::vector<Decl> &leads() const { return leads_; }
  // Erases the lead query's own ops, once it is exported, so the goal's
  // query is the one it was without it.
  void dropLeads() {
    for (Operation *o : llvm::reverse(leadOps_))
      if (o->use_empty())
        o->erase();
    leadOps_.clear();
    leadTerm_ = Value();
  }
  // Whether a recursive spec function was left uninterpreted at its fuel.
  bool truncated() const { return truncated_; }
  bool lostSpecCall() const { return lostSpecCall_; }
  const std::set<std::string> &opaqueHidden() const { return opaqueHidden_; }
  void setVacuity(bool v) { vacuity_ = v; }
  void setGuards(bool g) { guards_ = g; }
  void setShowBodies(bool v) { showBodies_ = v; }
  bool leftUnshown() const { return leftUnshown_; }
  void setProbes(bool v) { probes_ = v; }
  // Narrowing the trusted class (ADR 0098, #758): the facts a query takes
  // from the function's own proof, each earlier goal, each loop invariant
  // and each callee's `ensures`, are tracked like axioms, so that an unsat
  // core names every one the proof used.
  void setTrackPremises(bool v) { trackPremises_ = v; }
  void setParamDefs(bool v) { paramDefs_ = v; }
  // Whether to keep the operation that each assertion was made at.
  void setTrackSteps(bool v) { trackSteps_ = v; }
  Operation *stepOf(Operation *assertion) const {
    return steps_.lookup(assertion);
  }
  bool wantsParamDefs() const { return wantsParamDefs_; }

  // The consistency check of a trusted theory (ADR 0036): every axiom of
  // `theory`, and, by the relevance closure, the axioms of the theories
  // they use, with nothing to prove. Satisfiable means consistent.
  void assertTheory(const std::string &theory) {
    declareSpecFunctions();
    goalAssert_ = create<mlir::smt::AssertOp>(boolConst(true));
    for (auto f : module_.getOps<mlir::func::FuncOp>())
      if (f->hasAttr(PiaDialect::getAxiomAttrName()) && theoryOf(f) == theory) {
        // Its functions count as used, so the closure sees them.
        f.walk([&](mlir::func::CallOp c) {
          if (auto callee = calleeOf(c)) noteTheoryUse(callee);
        });
        assertAxiom(f, scan_.triggersOf(module_, f));
      }
    addAxioms(false);
  }
  const std::vector<std::string> &sentAxioms() const { return sentAxioms_; }
  // Whether an axiom of the query, or one of its triggers' copies, could
  // not be encoded, so that a model of the query need not meet it.
  bool lostAxiom() const { return lostAxiom_; }
  // The `assume`s the query asserts, as `assume file:line:col`.
  const std::vector<std::string> &sentAssumes() const { return sentAssumes_; }
  const std::vector<std::string> &sentContracts() const {
    return sentContracts_;
  }
  const std::vector<std::string> &untrackedContracts() const {
    return untrackedContracts_;
  }
  const std::set<std::string> &sorts() const { return sorts_; }
  // The declarations of the datatypes the query uses (ADR 0047).
  std::string datatypeDecls() { return recDecls(); }
  bool usesTheories() const { return !theoryFuns_.empty(); }
  bool quantifiesBuffers() const { return quantifiesBuffers_; }

  // The axioms a query gets (ADR 0036, "Build time"). With `all` unset,
  // the relevance closure: an axiom is added when every function of one of
  // its triggers is in the query, and the functions it brings can fire
  // more, to a fixed point. With `all`, every axiom of every theory the
  // query mentions, for the fallback. A query that applies no theory
  // function gets none, so it is exactly what it was without theories.
  void addAxioms(bool all) {
    if (theoryFuns_.empty() || !goalAssert_) return;
    std::vector<mlir::func::FuncOp> axioms;
    for (auto f : module_.getOps<mlir::func::FuncOp>())
      if (f->hasAttr(PiaDialect::getAxiomAttrName())) axioms.push_back(f);
    std::vector<const AxiomTriggers *> triggers;
    triggers.reserve(axioms.size());
    for (auto f : axioms)
      triggers.push_back(&scan_.triggersOf(module_, f));
    // Whether an axiom can apply is asked of the theory's others: with
    // itself, one that denies its own `requires` would never apply.
    auto asked = fn_ ? fn_->getAttrOfType<mlir::StringAttr>("pia.applies")
                     : mlir::StringAttr();
    std::vector<bool> sent(axioms.size(), false);
    for (size_t i = 0; i < axioms.size(); ++i)
      sent[i] = llvm::is_contained(sentAxioms_, axioms[i].getSymName().str()) ||
                (asked && axioms[i].getSymName() == asked.getValue());
    // A generic's proof (ADR 0043) may use only the theories of the
    // concepts its own constraints promise.
    std::set<std::string> allowed;
    if (fn_)
      if (auto cs = fn_->getAttrOfType<mlir::ArrayAttr>("pia.concepts"))
        for (mlir::Attribute a : cs)
          allowed.insert(mlir::cast<mlir::StringAttr>(a).getValue().str());
    for (bool changed = true; changed;) {
      changed = false;
      std::set<std::string> theories;
      for (const std::string &f : theoryFuns_) {
        theories.insert(llvm::StringRef(f).split('.').first.str());
        if (auto g = funcNamed(f))
          if (!theoryOf(g).empty()) theories.insert(theoryOf(g));
      }
      for (size_t i = 0; i < axioms.size(); ++i) {
        if (sent[i]) continue;
        // A theory over types' axioms (#1404) hold at every argument.
        if (fn_ && fn_->hasAttr("pia.generic_proof") &&
            axioms[i]->hasAttr("pia.generic_proof") &&
            !axioms[i]->hasAttr("pia.theory_over_types") &&
            !allowed.count(theoryOf(axioms[i])))
          continue;
        bool fire = false;
        if (all) {
          fire = theories.count(theoryOf(axioms[i])) > 0;
          // A fact with no parameters that shares no function with the
          // query, as it stands or as other axioms grow it, constrains
          // only its own constants: the theory's model meets it, so it
          // cannot make the goal or its counterexample change. Leave it
          // out until a function it names comes in (#1571).
          if (fire && triggers[i]->triggers.empty()) {
            // Only the theory's abstract functions tie it to the query;
            // a defined helper such as `is_pow2` ties nothing.
            bool shares = false, names = false;
            axioms[i].walk([&](mlir::func::CallOp c) {
              std::string callee = c.getCallee().str();
              auto g = funcNamed(callee);
              if (!g || theoryOf(g).empty() || !g.isExternal())
                return;
              names = true;
              if (theoryFuns_.count(callee))
                shares = true;
            });
            fire = shares || !names;
          }
        } else if (triggers[i]->triggers.empty()) {
          // No parameters: it is a plain fact about its functions.
          fire = true;
          axioms[i].walk([&](mlir::func::CallOp c) {
            if (!theoryFuns_.count(c.getCallee().str())) fire = false;
          });
        } else {
          for (const Trigger &t : triggers[i]->triggers) {
            bool covered = true;
            for (const std::string &f : t.functions)
              covered &= theoryFuns_.count(f) > 0;
            fire |= covered;
          }
        }
        if (!fire) continue;
        sent[i] = true;
        changed = true;
        assertAxiom(axioms[i], *triggers[i]);
      }
    }
  }
  // Puts the constants before everything that uses them: a declaration or a
  // fact added at the query's start since goes ahead of those made earlier.
  void constantsFirst() {
    for (auto &[value, c] : constants_)
      c.getDefiningOp()->moveBefore(solverBlock_, solverBlock_->begin());
  }
  const std::vector<Decl> &decls() const { return decls_; }
  // What the query calls each parameter, by its index.
  const std::vector<ParamSymbols> &params() const { return params_; }
  const std::vector<Decl> &witnesses() const { return witnesses_; }

 private:
  // --- SMT construction -------------------------------------------------

  template <typename OpTy, typename... Args>
  OpTy create(Args &&...args) {
    if constexpr (std::is_same_v<OpTy, mlir::smt::DeclareFunOp>)
      ++declared_;
#if LLVM_VERSION_MAJOR >= 21
    return OpTy::create(b_, loc_, std::forward<Args>(args)...);
#else
    return b_.create<OpTy>(loc_, std::forward<Args>(args)...);
#endif
  }

  // Marks a quantifier with where it comes from, for the query's shape
  // (#1142). The export does not read it, so the query's text is the same.
  template <typename OpTy> void markOrigin(OpTy q, llvm::StringRef origin) {
    mlir::Operation *op = q;
    op->setAttr(kOriginAttr, b_.getStringAttr(origin));
  }

  // Where a quantifier written in Pia comes from: a theory's axiom, a spec
  // function's body, or a contract.
  static llvm::StringRef writtenIn(Operation *quantifier) {
    auto f = quantifier->getParentOfType<mlir::func::FuncOp>();
    if (!f)
      return kFromContract;
    if (f->hasAttr(PiaDialect::getAxiomAttrName()))
      return kFromLaw;
    return f->hasAttr(PiaDialect::getSpecAttrName()) ? kFromSpec
                                                     : kFromContract;
  }

  // The query's constant for `value`, made by `make` the first time it is
  // asked for. The export writes a constant's value wherever it is used, so
  // one op says what a new one at each use did, and an application of a
  // spec over a container's fields takes a hundred (#1320).
  Value constant(mlir::Attribute value, llvm::function_ref<Value()> make) {
    Value &c = constants_[value];
    if (!c) {
      OpBuilder::InsertionGuard g(b_);
      b_.setInsertionPointToStart(solverBlock_);
      c = make();
    }
    return c;
  }
  Value bvConst(const APInt &v) {
    auto a = mlir::smt::BitVectorAttr::get(ctx_, v);
    return constant(a, [&] { return create<mlir::smt::BVConstantOp>(a); });
  }
  Value intConst(mlir::IntegerAttr a) {
    return constant(
        a, [&] { return create<mlir::smt::IntConstantOp>(intType(), a); });
  }

  Type bvType() { return mlir::smt::BitVectorType::get(ctx_, width_); }
  Type boolType() { return mlir::smt::BoolType::get(ctx_); }
  Type intType() { return mlir::smt::IntType::get(ctx_); }
  // The upstream smt dialect has no Real sort at our LLVM pin, so `Real`
  // is written as a sort the export would declare, and that declaration is
  // dropped from the SMT-LIB text (interpretedSMTLIB).
  Type realType() {
    return mlir::smt::SortType::get(ctx_, kRealSort);
  }

  static Sort sortKind(Type sort) {
    if (mlir::isa<mlir::smt::BoolType>(sort)) return Sort::Bool;
    if (mlir::isa<mlir::smt::IntType>(sort)) return Sort::Int;
    if (auto s = mlir::dyn_cast<mlir::smt::SortType>(sort))
      return s.getIdentifier().getValue() == kRealSort ? Sort::Real
                                                       : Sort::Uninterpreted;
    return Sort::BitVector;
  }

  Type sortOf(Type t) {
    if (mlir::isa<IntType, mlir::IndexType>(t)) return bvType();
    if (t.isInteger(1)) return boolType();
    // A float is its IEEE bit pattern, a bit-vector of its own width
    // (floatSemantics).
    if (auto f = mlir::dyn_cast<mlir::FloatType>(t))
      return mlir::smt::BitVectorType::get(ctx_, f.getWidth());
    if (mlir::isa<UnboundedIntType>(t)) return intType();
    if (mlir::isa<RealType>(t)) return realType();
    // A theory's sort is an uninterpreted SMT sort of the same name.
    if (auto so = mlir::dyn_cast<SortType>(t)) {
      std::string name = smtSymbol(so.getName());
      sorts_.insert(name);
      return mlir::smt::SortType::get(ctx_, name);
    }
    // A type parameter in a generic's proof (ADR 0043) is a record with no
    // fields, which ScalarizeRecords leaves there: an uninterpreted sort.
    if (auto r = mlir::dyn_cast<RecordType>(t))
      if (r.getFieldTypes().empty() && fn_ && fn_->hasAttr("pia.generic_proof")) {
        std::string name = cat("generic.", smtSymbol(r.getName()));
        sorts_.insert(name);
        return mlir::smt::SortType::get(ctx_, name);
      }
    // Any other record left with no fields, such as the closure of a
    // lambda that captures nothing passed as a function object (ADR 0044),
    // has one value; as an uninterpreted sort, a spec function can still
    // take it, and nothing is claimed about it.
    if (auto r = mlir::dyn_cast<RecordType>(t))
      if (r.getFieldTypes().empty()) {
        std::string name = cat("unit.", smtSymbol(r.getName()));
        sorts_.insert(name);
        return mlir::smt::SortType::get(ctx_, name);
      }
    // A recursive value is a datatype, declared with its constructors
    // when the query is exported.
    if (auto r = mlir::dyn_cast<RecType>(t)) {
      recUsed_.insert(r.getName().str());
      return mlir::smt::SortType::get(ctx_, recSort(r.getName()));
    }
    // A function reference (ADR 0071) is an address the proof never looks
    // into: calls through it go to its proxy, whose contract is the arrow's.
    if (mlir::isa<mlir::FunctionType>(t)) {
      sorts_.insert("pia.fnref");
      return mlir::smt::SortType::get(ctx_, "pia.fnref");
    }
    if (auto a = mlir::dyn_cast<ArrayType>(t)) {
      Type e = sortOf(a.getElementType());
      return e ? mlir::smt::ArrayType::get(ctx_, bvType(), e) : Type();
    }
    if (auto s = mlir::dyn_cast<SliceType>(t)) {
      Type e = sortOf(s.getElementType());
      return e ? mlir::smt::ArrayType::get(ctx_, bvType(), e) : Type();
    }
    return {};
  }

  // --- recursive types (ADR 0047) ----------------------------------------

  // A datatype's constructor as SMT fields: a payload leaf is one field, a
  // buffer leaf its contents and its length, and a buffer of slices also
  // its elements' lengths.
  struct RecCtor {
    std::string name;                // the SMT constructor, rec.tree.Node
    llvm::SmallVector<Type> leaves;  // the payload's leaves
    llvm::SmallVector<Type> sorts;   // the fields' sorts
    // For a field that holds a buffer, the buffer's array; null for other
    // fields. Z3 does not decide datatypes whose constructors hold arrays
    // well, so the field is a handle of an uninterpreted sort, rec.bufN,
    // with `rec.bufN.of` the handle of an array and `rec.bufN.at` the
    // array of a handle: the walk asserts `at (of a) = a` for each array
    // it puts in a value. Datatypes are then plain, and the depth and size
    // axioms, not Z3's own acyclicity, are what make them well founded.
    llvm::SmallVector<Type> wide;
    // Leaves that are the field buffers of one buffer of records, which
    // share its length: each leaf's group, or -1.
    llvm::SmallVector<int> group;
  };

  // The groups of `t`'s leaves, in the order transforms::recordLeaves
  // gives them: the field buffers of a buffer of records are one group.
  static void leafGroups(Type t, llvm::SmallVectorImpl<int> &out, int &next) {
    auto elementRecord = [](Type b) -> RecordType {
      if (auto a = mlir::dyn_cast<ArrayType>(b))
        return mlir::dyn_cast<RecordType>(a.getElementType());
      if (auto sl = mlir::dyn_cast<SliceType>(b))
        return mlir::dyn_cast<RecordType>(sl.getElementType());
      return {};
    };
    if (auto r = mlir::dyn_cast<RecordType>(t)) {
      for (Type f : r.getFieldTypes())
        leafGroups(f, out, next);
      return;
    }
    if (RecordType r = elementRecord(t)) {
      llvm::SmallVector<Type> fields;
      transforms::recordLeaves(r, fields);
      int g = next++;
      for (size_t i = 0; i < fields.size(); ++i)
        out.push_back(g);
      return;
    }
    out.push_back(-1);
  }
  struct RecInfo {
    std::string sort;  // rec.tree
    std::vector<RecCtor> ctors;
    std::set<std::string> holds;  // the datatypes its fields hold
    bool ok = true;
  };

  static std::string recSort(llvm::StringRef name) {
    return (kRecPrefix + smtSymbol(name)).str();
  }

  // The handle sort of buffers whose array is `wide`, one per array sort.
  std::string bufSort(Type wide) {
    auto it = llvm::find(bufSorts_, wide);
    size_t n = it - bufSorts_.begin();
    if (it == bufSorts_.end()) bufSorts_.push_back(wide);
    return (kRecPrefix + "buf" + llvm::Twine(n)).str();
  }

  // The constructors of the datatype `name` at this query's width.
  const RecInfo *recInfo(llvm::StringRef name) {
    auto it = recs_.find(name.str());
    if (it != recs_.end()) return &it->second;
    DatatypeOp d;
    for (auto op : module_.getOps<DatatypeOp>())
      if (op.getSymName() == name) d = op;
    if (!d) return nullptr;
    // Working out the fields uses no datatype: the query still uses only
    // those it did.
    std::set<std::string> used = recUsed_;
    RecInfo info;
    info.sort = recSort(name);
    for (auto [i, c] : llvm::enumerate(d.getCtors().getAsValueRange<mlir::StringAttr>())) {
      RecCtor rc;
      rc.name = cat(info.sort, ".", smtSymbol(c));
      if (Type p = d.payloadOf(i)) {
        if (mlir::isa<RecordType>(p))
          transforms::recordLeaves(p, rc.leaves);
        else
          rc.leaves.push_back(p);
        int next = 0;
        leafGroups(p, rc.group, next);
      }
      for (Type leaf : rc.leaves) {
        std::set<std::string> before = recUsed_;
        Type sort = sortOf(leaf);
        for (const std::string &u : recUsed_)
          if (!before.count(u)) info.holds.insert(u);
        if (auto r = mlir::dyn_cast<RecType>(leaf))
          info.holds.insert(r.getName().str());
        if (auto r = recElement(leaf)) info.holds.insert(r.getName().str());
        if (!sort) {
          info.ok = false;
          continue;
        }
        auto narrow = [&](Type wide) -> Type {
          return mlir::smt::SortType::get(ctx_, bufSort(wide));
        };
        if (mlir::isa<ArrayType, SliceType>(leaf)) {
          rc.sorts.push_back(narrow(sort));
          rc.wide.push_back(sort);
          rc.sorts.push_back(bvType());
          rc.wide.push_back(Type());
          if (holdsSlices(leaf)) {
            Type lens = mlir::smt::ArrayType::get(ctx_, bvType(), bvType());
            rc.sorts.push_back(narrow(lens));
            rc.wide.push_back(lens);
          }
        } else {
          rc.sorts.push_back(sort);
          rc.wide.push_back(Type());
        }
      }
      info.ctors.push_back(std::move(rc));
    }
    recUsed_ = std::move(used);
    return &recs_.emplace(name.str(), std::move(info)).first->second;
  }

  static RecType recElement(Type t) {
    if (auto a = mlir::dyn_cast<ArrayType>(t))
      return mlir::dyn_cast<RecType>(a.getElementType());
    if (auto sl = mlir::dyn_cast<SliceType>(t))
      return mlir::dyn_cast<RecType>(sl.getElementType());
    return {};
  }

  // A function of a datatype, declared once per query and replaced by the
  // datatype's own declaration when the query is exported.
  Value recApply(const std::string &name, llvm::ArrayRef<Value> args,
                 Type range) {
    if (args.empty()) {
      auto it = interpreted_.find(name);
      if (it != interpreted_.end()) return it->second;
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointToStart(solverBlock_);
      Value c = create<mlir::smt::DeclareFunOp>(range, b_.getStringAttr(name));
      interpreted_[name] = c;
      return c;
    }
    return apply(name, args, range);
  }

  // The constructor `ctor` of `t`, its position and its fields.
  const RecCtor *recCtor(RecType t, llvm::StringRef ctor, unsigned &tag) {
    const RecInfo *ri = recInfo(t.getName());
    if (!ri || !ri->ok) return nullptr;
    for (auto op : module_.getOps<DatatypeOp>())
      if (op.getSymName() == t.getName())
        if (auto k = op.tagOf(ctor)) {
          tag = *k;
          return &ri->ctors[*k];
        }
    return nullptr;
  }

  // `depth v` or `size v`: an Int, of which the query knows only the
  // facts the walk asserts, all ground: a parameter's depth is at least 0
  // and its size at least 1, and a component's are smaller than its
  // holder's. That is what a measure needs, and true of every value,
  // since datatypes are well founded. Ground facts keep a failed goal's
  // query as quick as a proved one's; quantified axioms did not.
  Value recMeasure(llvm::StringRef kind, Value v, RecType t) {
    (kind == "size" ? recSize_ : recDepth_) = true;
    return recApply(cat(recSort(t.getName()), ".", kind.str()), {v}, intType());
  }

  Value intCmp(mlir::smt::IntPredicate p, Value a, Value b) {
    return create<mlir::smt::IntCmpOp>(boolType(), p, a, b);
  }

  // The facts that `child`, a component of `holder`, is smaller, when
  // `cond` holds.
  void recSmaller(Value child, RecType ct, Value holder, RecType ht,
                  Value cond) {
    using IP = mlir::smt::IntPredicate;
    for (const char *kind : {"depth", "size"}) {
      Value lt = intCmp(IP::lt, recMeasure(kind, child, ct),
                        recMeasure(kind, holder, ht));
      assertTerm(cond ? implies(cond, lt) : lt);
    }
  }

  // A value's depth is at least 0 and its size at least 1.
  void recLeast(Value v, RecType t) {
    using IP = mlir::smt::IntPredicate;
    assertTerm(intCmp(IP::ge, recMeasure("depth", v, t), intConst(APInt(64, 0))));
    assertTerm(intCmp(IP::ge, recMeasure("size", v, t), intConst(APInt(64, 1))));
  }

  // The datatypes the query uses and those they hold, declared as one
  // group, each with its tag function, and the measures it uses with
  // their axioms. Empty when it uses none.
  std::string recDecls() {
    if (recUsed_.empty()) return "";
    std::vector<std::string> order;
    std::set<std::string> seen;
    std::vector<std::string> work(recUsed_.begin(), recUsed_.end());
    while (!work.empty()) {
      std::string n = work.back();
      work.pop_back();
      if (!seen.insert(n).second) continue;
      const RecInfo *ri = recInfo(n);
      if (!ri) continue;
      order.push_back(n);
      for (const std::string &h : ri->holds) work.push_back(h);
    }
    std::sort(order.begin(), order.end());
    unsigned w = width_;
    // The buffer handles the fields of these datatypes use.
    std::vector<Type> bufs;
    for (const std::string &n : order)
      for (const RecCtor &c : recs_.at(n).ctors)
        for (Type wide : c.wide)
          if (wide && !llvm::is_contained(bufs, wide)) bufs.push_back(wide);
    std::string out;
    llvm::raw_string_ostream os(out);
    for (Type wide : bufs)
      os << "(declare-sort " << bufSort(wide) << " 0)\n";
    os << "(declare-datatypes (";
    for (const std::string &n : order)
      os << "(" << recSort(n) << " 0) ";
    os << ") (";
    for (const std::string &n : order) {
      os << "(";
      for (const RecCtor &c : recs_.at(n).ctors) {
        os << "(" << c.name;
        for (auto [k, so] : llvm::enumerate(c.sorts)) {
          os << " (" << c.name << "." << k << " ";
          printSort(os, so);
          os << ")";
        }
        os << ")";
      }
      os << ")";
    }
    os << "))\n";
    for (Type wide : bufs) {
      std::string so = bufSort(wide);
      os << "(declare-fun " << so << ".at (" << so << ") ";
      printSort(os, wide);
      os << ")\n(declare-fun " << so << ".of (";
      printSort(os, wide);
      os << ") " << so << ")\n";
    }
    for (const std::string &n : order) {
      const RecInfo &ri = recs_.at(n);
      // The tag as nested `ite`s, opened left to right and closed at the
      // end, so the body is written once rather than rebuilt per ctor.
      size_t last = ri.ctors.size() - 1;
      os << "(define-fun " << ri.sort << ".tag ((x " << ri.sort
         << ")) (_ BitVec " << w << ") ";
      for (size_t i = 0; i < last; ++i)
        os << "(ite ((_ is " << ri.ctors[i].name << ") x) (_ bv" << i << " "
           << w << ") ";
      os << "(_ bv" << last << " " << w << ")";
      for (size_t i = 0; i < last; ++i)
        os << ")";
      os << ")\n";
    }
    // The measures, whose facts the walk asserts (recSmaller).
    for (llvm::StringRef kind : {"depth", "size"}) {
      if (kind == "depth" ? !recDepth_ : !recSize_)
        continue;
      for (const std::string &n : order)
        os << "(declare-fun " << recs_.at(n).sort << "." << kind << " ("
           << recs_.at(n).sort << ") Int)\n";
    }
    return out;
  }

  static void printSort(llvm::raw_ostream &os, Type so) {
    if (mlir::isa<mlir::smt::IntType>(so)) {
      os << "Int";
    } else if (auto b = mlir::dyn_cast<mlir::smt::BitVectorType>(so)) {
      os << "(_ BitVec " << b.getWidth() << ")";
    } else if (auto a = mlir::dyn_cast<mlir::smt::ArrayType>(so)) {
      os << "(Array ";
      printSort(os, a.getDomainType());
      os << " ";
      printSort(os, a.getRangeType());
      os << ")";
    } else if (auto u = mlir::dyn_cast<mlir::smt::SortType>(so)) {
      os << u.getIdentifier().getValue();
    } else {
      os << "Bool";
    }
  }

  Value bv(const APInt &v) { return bvConst(bound(v, width_)); }
  Value bv(int64_t v) { return bv(APInt(64, v, /*isSigned=*/true)); }
  Value boolConst(bool v) {
    mlir::BoolAttr a = b_.getBoolAttr(v);
    return constant(
        a, [&] { return create<mlir::smt::BoolConstantOp>(boolType(), a); });
  }
  Value bvBin(mlir::StringRef which, Value a, Value c) {
    Type t = bvType();
    if (which == "add") return create<mlir::smt::BVAddOp>(t, a, c);
    if (which == "mul") return create<mlir::smt::BVMulOp>(t, a, c);
    if (which == "sdiv") return create<mlir::smt::BVSDivOp>(t, a, c);
    if (which == "srem") return create<mlir::smt::BVSRemOp>(t, a, c);
    if (which == "smod") return create<mlir::smt::BVSModOp>(t, a, c);
    // On sign-extended operands these are exact: the encoding is wide
    // enough for every shifted value (encodingWidth).
    if (which == "and") return create<mlir::smt::BVAndOp>(t, a, c);
    if (which == "or") return create<mlir::smt::BVOrOp>(t, a, c);
    if (which == "xor") return create<mlir::smt::BVXOrOp>(t, a, c);
    if (which == "shl")
      return create<mlir::smt::BVShlOp>(t, a, c);
    if (which == "ashr") return create<mlir::smt::BVAShrOp>(t, a, c);
    Value neg = create<mlir::smt::BVNegOp>(t, c);  // "sub"
    return create<mlir::smt::BVAddOp>(t, a, neg);
  }
  // `part <= whole`, unsigned on bit vectors, as a counter is.
  Value boundAtMost(Value part, Value whole) {
    if (mlir::isa<mlir::smt::IntType>(part.getType()))
      return intCmp(mlir::smt::IntPredicate::le, part, whole);
    return cmp(mlir::smt::BVCmpPredicate::ule, part, whole);
  }

  Value cmp(mlir::smt::BVCmpPredicate p, Value a, Value c) {
    return create<mlir::smt::BVCmpOp>(boolType(), p, a, c);
  }
  Value andOf(Value a, Value c) {
    return create<mlir::smt::AndOp>(boolType(), mlir::ValueRange{a, c});
  }
  Value orOf(Value a, Value c) {
    return create<mlir::smt::OrOp>(boolType(), mlir::ValueRange{a, c});
  }
  Value notOf(Value a) { return create<mlir::smt::NotOp>(boolType(), a); }
  Value implies(Value a, Value c) {
    return create<mlir::smt::ImpliesOp>(boolType(), a, c);
  }
  Value eq(Value a, Value c) {
    return create<mlir::smt::EqOp>(boolType(), mlir::ValueRange{a, c});
  }
  Value ite(Value c, Value t, Value e) {
    return create<mlir::smt::IteOp>(t.getType(), c, t, e);
  }
  Operation *assertTerm(Value t) {
    facts_.push_back(t);
    auto a = create<mlir::smt::AssertOp>(t);
    if (trackSteps_ && step_)
      steps_[a] = step_;
    return a;
  }

  Value inRange(Value t, IntType ty) {
    using P = mlir::smt::BVCmpPredicate;
    return andOf(cmp(P::sle, bv(ty.getLo()), t), cmp(P::sle, t, bv(ty.getHi())));
  }

  // A spec function's SMT name comes from its own symbol, `spec.M.f`, not
  // the query's counter. Z3's search depends on the names in a query, so a
  // counter would rename every later term whenever a module or an import
  // gained a function, and change the cost of proofs that never use it.
  std::string specSymbol(mlir::func::FuncOp f, size_t result) {
    std::string name = cat("spec.", smtSymbol(f.getSymName()));
    if (result > 0)
      name += cat("!", result);
    return name;
  }

  Value declare(Type sort, const std::string &display, bool record = true) {
    std::string name = cat("pia_", nextName_++);
    Value v = create<mlir::smt::DeclareFunOp>(sort, b_.getStringAttr(name));
    if (record && !display.empty())
      decls_.push_back({name, display, sortKind(sort)});
    return v;
  }

  // --- int and real (ADR 0036) -------------------------------------------

  // An SMT-LIB function that the smt dialect has no op for, such as Real
  // addition: declared under its SMT-LIB name, once per query, at the top
  // of the solver block. interpretedSMTLIB drops the declaration from the
  // exported text, so Z3 reads each use as the interpreted function.
  Value interpreted(llvm::StringRef name, llvm::ArrayRef<Type> domain,
                    Type range) {
    auto it = interpreted_.find(name);
    if (it != interpreted_.end()) return it->second;
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToStart(solverBlock_);
    Value f = create<mlir::smt::DeclareFunOp>(
        mlir::smt::SMTFuncType::get(ctx_, domain, range),
        b_.getStringAttr(name));
    interpreted_[name] = f;
    return f;
  }
  Value apply(llvm::StringRef name, llvm::ArrayRef<Value> args, Type range) {
    llvm::SmallVector<Type> domain;
    for (Value a : args) domain.push_back(a.getType());
    return create<mlir::smt::ApplyFuncOp>(range, interpreted(name, domain, range),
                                          mlir::ValueRange(args));
  }

  Value intConst(const APInt &v) {
    unsigned bits = std::max(64u, v.getBitWidth() + 1);
    APInt w = v.sext(bits);
    // SMT-LIB numerals are never negative: -n is (- 0 n).
    APInt mag = w.isNegative() ? -w : w;
    Value c = intConst(b_.getIntegerAttr(b_.getIntegerType(bits), mag));
    if (!w.isNegative()) return c;
    Value zero = intConst(b_.getIntegerAttr(b_.getIntegerType(bits), 0));
    return create<mlir::smt::IntSubOp>(intType(), zero, c);
  }
  Value toReal(Value i) { return apply("to_real", {i}, realType()); }

  // `n` or `n/d` (pia.exact.constant) as an Int or Real term.
  Value exactConst(llvm::StringRef text, bool real) {
    auto [num, den] = text.split('/');
    unsigned bits = 8 + 4 * static_cast<unsigned>(text.size());
    APInt n(bits, num, 10);
    if (!real) return intConst(n);
    Value r = toReal(intConst(n));
    if (den.empty()) return r;
    return apply("/", {r, toReal(intConst(APInt(bits, den, 10)))}, realType());
  }

  // A signed bit-vector as the Int it stands for. A product of two
  // non-constant terms is taken apart into the product of their Ints
  // wherever they are small enough that the bit-vector cannot wrap (#1004).
  // The machine operands of a goal always are, since the encoding is wider
  // than any product of two of them (encodingWidth), but through bv2int the
  // solver has to find that out itself: for a signed product it splits on
  // both signs and reasons about a product modulo 2^w, which timed out
  // where the same goal on unsigned operands took 33 ms. Taking it apart is
  // exact either way, since outside the bound the term converts as before.
  // Only products: taking sums apart too gave the bit-blaster more `Int`
  // terms to relate to their bit-vectors, and a Pia.Time goal that took
  // 5 ms timed out.
  Value bvToInt(Value x) {
    llvm::DenseMap<Value, Value> done;
    return bvToInt(x, kIntPushDepth, done);
  }

  // How many products deep bvToInt takes a term apart.
  static constexpr unsigned kIntPushDepth = 4;

  Value bvToInt(Value x, unsigned depth, llvm::DenseMap<Value, Value> &done) {
    if (Value seen = done.lookup(x))
      return seen;
    Value whole = wrappedToInt(x);
    if (depth > 0)
      if (auto m = x.getDefiningOp<mlir::smt::BVMulOp>())
        whole = productToInt(m, whole, depth - 1, done);
    done[x] = whole;
    return whole;
  }

  // Z3's bv2int reads a bit-vector unsigned, so 2^w is taken off a negative
  // value.
  Value wrappedToInt(Value x) {
    using P = mlir::smt::BVCmpPredicate;
    Value u = apply("bv2int", {x}, intType());
    Value neg = cmp(P::slt, x, bv(0));
    Value two = intConst(APInt::getOneBitSet(width_ + 2, width_));
    Value zero = intConst(APInt(64, 0));
    return create<mlir::smt::IntSubOp>(intType(), u, ite(neg, two, zero));
  }

  // -2^bits <= v < 2^bits.
  Value within(Value v, unsigned bits) {
    using P = mlir::smt::BVCmpPredicate;
    APInt top = APInt::getOneBitSet(width_, bits);
    return andOf(cmp(P::sle, bv(-top), v), cmp(P::slt, v, bv(top)));
  }

  // The Int of `m`, a product, given `whole`, its Int through bv2int. With
  // both factors within 2^((w-2)/2), the product is within 2^(w-2) and does
  // not wrap, so it is the product of the factors' Ints. A product by a
  // constant is linear, which the solvers decide well through bv2int, so it
  // is left as it is.
  Value productToInt(mlir::smt::BVMulOp m, Value whole, unsigned depth,
                     llvm::DenseMap<Value, Value> &done) {
    Value a = m.getLhs(), c = m.getRhs();
    if (width_ < 8 || a.getDefiningOp<mlir::smt::BVConstantOp>() ||
        c.getDefiningOp<mlir::smt::BVConstantOp>())
      return whole;
    unsigned half = (width_ - 2) / 2;
    Value guard = andOf(within(a, half), within(c, half));
    Value exact = create<mlir::smt::IntMulOp>(
        intType(),
        mlir::ValueRange{bvToInt(a, depth, done), bvToInt(c, depth, done)});
    return ite(guard, exact, whole);
  }

  Value exactArith(Operation *op, Value a, Value c, bool real) {
    if (real) {
      llvm::StringRef name = mlir::isa<ExactAddOp>(op)   ? "+"
                             : mlir::isa<ExactSubOp>(op) ? "-"
                             : mlir::isa<ExactMulOp>(op) ? "*"
                                                         : "/";
      return apply(name, {a, c}, realType());
    }
    if (mlir::isa<ExactAddOp>(op))
      return create<mlir::smt::IntAddOp>(intType(), mlir::ValueRange{a, c});
    if (mlir::isa<ExactMulOp>(op))
      return create<mlir::smt::IntMulOp>(intType(), mlir::ValueRange{a, c});
    return create<mlir::smt::IntSubOp>(intType(), a, c);
  }

  Value exactCmp(CmpPredicate p, Value a, Value c, bool real) {
    if (p == CmpPredicate::eq) return eq(a, c);
    if (p == CmpPredicate::ne) return notOf(eq(a, c));
    if (real) {
      llvm::StringRef name = p == CmpPredicate::lt   ? "<"
                             : p == CmpPredicate::le ? "<="
                             : p == CmpPredicate::gt ? ">"
                                                     : ">=";
      return apply(name, {a, c}, boolType());
    }
    using IP = mlir::smt::IntPredicate;
    IP ip = p == CmpPredicate::lt   ? IP::lt
            : p == CmpPredicate::le ? IP::le
            : p == CmpPredicate::gt ? IP::gt
                                    : IP::ge;
    return create<mlir::smt::IntCmpOp>(boolType(), ip, a, c);
  }

  // A fresh value of a Pia type, with its range assumed.
  std::optional<Value> havoc(Type t, const std::string &display = "") {
    Type sort = sortOf(t);
    if (!sort) return std::nullopt;
    Value v = declare(sort, display, !display.empty());
    // A float's counterexample value is read from its bits as a float.
    if (!display.empty() && mlir::isa<mlir::FloatType>(t))
      decls_.back().sort = t.isF32() ? Sort::F32 : Sort::F64;
    if (auto it = mlir::dyn_cast<IntType>(t)) assertTerm(inRange(v, it));
    if (mlir::isa<mlir::IndexType>(t)) assertTerm(inRange(v, indexRange()));
    return v;
  }

  IntType indexRange() {
    return IntType::get(ctx_, APInt(kBoundWidth, 0),
                        APInt::getMaxValue(64).zext(kBoundWidth));
  }

  // --- parameters and buffers ------------------------------------------

  // A parameter's name, as the source spells it.
  std::string argName(unsigned index) {
    mlir::BlockArgument arg = fn_.getArgument(index);
    if (auto n = mlir::dyn_cast<mlir::NameLoc>(arg.getLoc()))
      return n.getName().str();
    return cat("arg", index);
  }

  void declareParam(mlir::BlockArgument arg, unsigned index) {
    std::string name = cat("arg", index);
    if (auto n = mlir::dyn_cast<mlir::NameLoc>(arg.getLoc()))
      name = n.getName().str();
    Type t = arg.getType();
    if (mlir::isa<ArrayType, SliceType>(t)) {
      Type sort = sortOf(t);
      if (!sort) return;
      arrays_[arg] = declare(sort, "");
      symbolsOf(index).value = declaredName(arrays_[arg]);
      // An `out` buffer holds nothing yet: every element is empty
      // (ADR 0048, section 6).
      if (holdsSlices(t))
        innerLengths_[arg] =
            isWritable(arg) && !hasModifier(index, "inout")
                ? emptyLengths()
                : declare(mlir::smt::ArrayType::get(ctx_, bvType(), bvType()),
                          cat("lens ", name));
      if (holdsSlices(t))
        symbolsOf(index).lengths = declaredName(innerLengths_[arg]);
      auto shared = fn_.getArgAttrOfType<mlir::IntegerAttr>(
          index, PiaDialect::getLengthOfAttrName());
      if (auto a = mlir::dyn_cast<ArrayType>(t)) {
        lengths_[arg] = bv(APInt(64, a.getLength()));
      } else if (shared) {
        // A field buffer of a slice of records: the record slice has one
        // length, which every field shares. Read it by value first: the
        // insert below can grow the map and free the bucket a reference
        // would point into (#1191).
        Value len = lengths_.lookup(fn_.getArgument(shared.getInt()));
        lengths_[arg] = len;
        symbolsOf(index).length = declaredName(len);
      } else {
        Value len = declare(bvType(), cat("len ", name));
        assertTerm(inRange(len, indexRange()));
        lengths_[arg] = len;
        symbolsOf(index).length = declaredName(len);
      }
      return;
    }
    if (auto v = havoc(t, name)) {
      env_[arg] = *v;
      symbolsOf(index).value = declaredName(*v);
    }
  }

  // The name `v` is declared with, or "" when it is no declared constant.
  static std::string declaredName(Value v) {
    auto d = v ? v.getDefiningOp<mlir::smt::DeclareFunOp>()
               : mlir::smt::DeclareFunOp();
    return d && d.getNamePrefix() ? d.getNamePrefix()->str() : "";
  }

  ParamSymbols &symbolsOf(unsigned index) {
    if (params_.size() <= index)
      params_.resize(index + 1);
    return params_[index];
  }

  // Whether `t` is a buffer whose elements are slices (ADR 0048).
  static bool holdsSlices(Type t) {
    if (auto s = mlir::dyn_cast<SliceType>(t))
      return mlir::isa<SliceType>(s.getElementType());
    if (auto a = mlir::dyn_cast<ArrayType>(t))
      return mlir::isa<SliceType>(a.getElementType());
    return false;
  }

  // Element `at` of a buffer of slices. When the buffer was last written at
  // the same index, the element is the slice written there, the same term:
  // a call's ensures about a piece of `d.[s]`, `d.[s].[o .. o + 8]`, is
  // then about the piece a later `d.[s]` reads, not an equal-element copy
  // a spec function could tell apart (#1156).
  Value selectElement(Type sort, Value arr, Value at) {
    if (auto st = arr.getDefiningOp<mlir::smt::ArrayStoreOp>())
      if (sameTerm(st.getIndex(), at))
        return st.getValue();
    return create<mlir::smt::ArraySelectOp>(sort, arr, at);
  }

  // Sets a root buffer's contents. When it is a slice loaded from a buffer
  // of slices, the write goes back into that buffer's element, and every
  // other slice loaded from the buffer is read again from it.
  void setArray(Value root, Value arr) {
    writeArray(root, arr);
    aliasWritten(root);
  }

  // setArray, but for the buffers that may be `root` under another value.
  void writeArray(Value root, Value arr) {
    arrays_[root] = arr;
    heldWritten_.insert(root);
    for (Value child = root;;) {
      auto it = parent_.find(child);
      if (it == parent_.end()) break;
      auto [p, at] = it->second;
      Value parr = arrays_.lookup(p);
      Value carr = arrays_.lookup(child);
      if (!parr || !carr) break;
      parr = create<mlir::smt::ArrayStoreOp>(parr.getType(), parr, at, carr);
      arrays_[p] = parr;
      refreshChildren(p, child);
      refreshAliases(p, Value());
      child = p;
    }
    refreshChildren(root, Value());
    // A write that does not say where it fell leaves a byte buffer's faces,
    // or a face's bytes, unknown (ADR 0130); stores and calls say where.
    if (!preciseWrite_)
      forgetFacesOf(root);
  }
  bool preciseWrite_ = false;

  // The slices loaded from the buffer of slices `p`, but `except`, read
  // again from its contents.
  void refreshChildren(Value p, Value except) {
    auto it = children_.find(p);
    if (it == children_.end()) return;
    Value parr = arrays_.lookup(p);
    if (!parr) return;
    for (Value c : it->second) {
      if (c == except) continue;
      Value at = parent_.lookup(c).second;
      auto at2 = mlir::cast<mlir::smt::ArrayType>(parr.getType());
      arrays_[c] = selectElement(at2.getRangeType(), parr, at);
      refreshChildren(c, Value());
      refreshAliases(c, Value());
    }
  }

  // Buffers that may be one piece of memory under two values (#1797): what
  // an `if` yields is a buffer of the branch taken, a buffer a loop carries
  // may be the one it started from, and a slice a call hands back is the
  // one it was given. Each has a root of its own, so a write to one is
  // passed on to the other, where both are still in use (usedAfter).
  struct Alias {
    Value cond;   // when the two are one
    Value source; // the other buffer, or a view of it
    // Whether element i of one is element i of the other. If not, a write
    // to one leaves the other unknown.
    bool exact;
    llvm::SmallVector<Value, 2> roots; // whose contents `source` reads
  };
  llvm::DenseMap<Value, llvm::SmallVector<Alias>> aliasOf_;
  // The buffers with an alias that reads a root.
  llvm::DenseMap<Value, llvm::SetVector<Value>> aliases_;

  // Whether what `u` computes is read only by an `old`, as the load in
  // `old (xs.[i])` is: it then reads memory as it was on entry.
  // Kept for each op: what it computes may reach a user along many paths.
  bool onlyInOld(Operation *u, unsigned depth = 0) {
    if (mlir::isa<contract::OldOp>(u))
      return true;
    if (depth > 256)
      return false;
    if (auto it = onlyInOld_.find(u); it != onlyInOld_.end())
      return it->second;
    bool only = usersOnlyInOld(u, depth);
    onlyInOld_[u] = only;
    return only;
  }
  llvm::DenseMap<Operation *, bool> onlyInOld_;

  bool usersOnlyInOld(Operation *u, unsigned depth) {
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(u)) {
      for (unsigned i = 0; i < call.getNumOperands(); ++i)
        if (callWrites(call, i))
          return false;
    } else if (u->hasTrait<mlir::OpTrait::IsTerminator>()) {
      u = u->getParentOp();
      if (mlir::isa<mlir::func::FuncOp>(u))
        return false;
    } else if (!mlir::isa<LoadOp, SliceOp>(u) && !mlir::isMemoryEffectFree(u)) {
      return false;
    }
    return !u->use_empty() && llvm::all_of(u->getUsers(), [&](Operation *user) {
      return onlyInOld(user, depth + 1);
    });
  }

  // The uses of this function's buffers that read or write their storage.
  // Its length never changes, and `old` reads it as it was.
  ModuleScan::BufferUses &bufferUses() {
    if (bufferUses_)
      return *bufferUses_;
    std::lock_guard<std::mutex> lock(scan_.usesMutex);
    std::unique_ptr<ModuleScan::BufferUses> &found =
        scan_.uses[fn_.getOperation()];
    if (!found) {
      found = std::make_unique<ModuleScan::BufferUses>(fn_);
      auto isBuffer = [](Value v) {
        return mlir::isa<ArrayType, SliceType>(v.getType());
      };
      llvm::SmallVector<Value> todo;
      auto add = [&](mlir::ValueRange values) {
        llvm::copy_if(values, std::back_inserter(todo), isBuffer);
      };
      fn_->walk([&](Operation *op) {
        add(op->getResults());
        for (mlir::Region &region : op->getRegions())
          for (mlir::Block &block : region)
            add(block.getArguments());
      });
      while (!todo.empty()) {
        Value v = todo.pop_back_val();
        if (!found->buffers.insert(v).second)
          continue;
        for (Operation *u : v.getUsers()) {
          if (mlir::isa<LenOp>(u) || u->hasAttr("pia.lent") || onlyInOld(u))
            continue;
          ModuleScan::BufferUse use{v, u, {}};
          auto make = [&](mlir::ValueRange values, bool any = false) {
            llvm::copy_if(values, std::back_inserter(use.makes),
                          [&](Value r) { return any || isBuffer(r); });
          };
          if (u->hasTrait<mlir::OpTrait::IsTerminator>()) {
            if (!mlir::isa<mlir::func::FuncOp>(u->getParentOp()))
              make(u->getParentOp()->getResults());
          } else {
            for (mlir::Region &region : u->getRegions())
              for (mlir::Block &block : region)
                make(block.getArguments());
            make(u->getResults(), mlir::isa<AddressOp, FromIndexOp>(u));
          }
          todo.append(use.makes.begin(), use.makes.end());
          found->uses.push_back(std::move(use));
        }
      }
      llvm::stable_sort(found->uses, [&](const ModuleScan::BufferUse &a,
                                         const ModuleScan::BufferUse &b) {
        return found->order.before(a.user, b.user);
      });
    }
    bufferUses_ = found.get();
    return *bufferUses_;
  }
  ModuleScan::BufferUses *bufferUses_ = nullptr;

  // Whether the storage of `b` may be read or written once `at` has run,
  // or in `at` when it is a loop, other than through `at`'s own results.
  bool usedAfter(Value b, Operation *at) {
    ModuleScan::BufferUses &code = bufferUses();
    if (!code.buffers.contains(b))
      return true;
    // The outermost loop around `at` that `b` comes from outside of: all of
    // it may run again after `at`, in a later iteration.
    Operation *again = nullptr;
    for (Operation *p = at->getParentOp();
         p && !mlir::isa<mlir::func::FuncOp>(p) &&
         !p->isAncestor(b.getParentBlock()->getParentOp());
         p = p->getParentOp())
      if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(p))
        again = p;
    {
      std::lock_guard<std::mutex> lock(code.mutex);
      if (auto it = code.live.find({at, again}); it != code.live.end())
        return it->second.contains(b);
    }
    llvm::DenseSet<Value> live = liveAfter(code, at, again);
    std::lock_guard<std::mutex> lock(code.mutex);
    return code.live.try_emplace({at, again}, std::move(live))
        .first->second.contains(b);
  }

  // The buffers in use after `at`, of those from outside the loop `again`.
  static llvm::DenseSet<Value> liveAfter(const ModuleScan::BufferUses &code,
                                         Operation *at, Operation *again) {
    const ModuleScan::CodeOrder &order = code.order;
    bool loop = mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(at);
    auto runsAgain = [&](Operation *u) {
      return again && order.encloses(again, u);
    };
    // Whether `u`, which is not in `at`, may run after it.
    auto runsAfter = [&](Operation *u) {
      if (runsAgain(u))
        return true;
      if (order.before(u, at))
        return false;
      Operation *a = at;
      while (!order.inBlockOf(a, u))
        a = a->getParentOp();
      // `a` is around `at` in the innermost block around both. If it is
      // around `u` too, they are in two of its regions, and only one branch
      // of an `if` runs.
      return !mlir::isa<mlir::scf::IfOp>(a) || !order.encloses(a, u);
    };
    // Whether `u` ends the branch of an `if` that is not taken when `at`
    // runs, in the other one.
    auto otherBranch = [&](Operation *u) {
      Operation *ifOp = u->getParentOp();
      return u->hasTrait<mlir::OpTrait::IsTerminator>() &&
             mlir::isa<mlir::scf::IfOp>(ifOp) && ifOp != at &&
             order.encloses(ifOp, at) && !order.inBlockOf(u, at) &&
             !runsAgain(u);
    };
    llvm::DenseSet<Value> live;
    // What is made of a buffer mostly comes after it, so that few passes
    // from the end find them all.
    for (bool more = true; more;) {
      more = false;
      for (const ModuleScan::BufferUse &use : llvm::reverse(code.uses)) {
        Operation *u = use.user;
        if (u == at || live.contains(use.buffer))
          continue;
        bool used = order.encloses(at, u) ? loop : runsAfter(u);
        if (!used && !(u->hasTrait<mlir::OpTrait::IsTerminator>() &&
                       u->getParentOp() == at))
          used = llvm::any_of(use.makes,
                              [&](Value v) { return live.contains(v); }) &&
                 !otherBranch(u);
        if (used) {
          live.insert(use.buffer);
          more = true;
        }
      }
    }
    return live;
  }

  // Records that `b`, which `at` made, is `source` where `cond` holds; a
  // null `cond` says that it may be. `live` says that two of `at`'s
  // results are.
  void noteAlias(Value b, Value cond, Value source, bool exact, Operation *at,
                 bool live = false) {
    source = same(source);
    Value root = rootOf(source);
    if (root == b)
      return;
    llvm::SmallVector<Alias> found;
    llvm::SmallVector<Value, 2> roots{root};
    if (auto f = faces_.find(root); f != faces_.end())
      roots.push_back(f->second.bytes);
    // A face's key is no value of the code: its bytes are.
    if (live || usedAfter(roots.back(), at))
      found.push_back({cond, source, exact, roots});
    // What the source may be itself, `b` may be.
    if (auto it = aliasOf_.find(root); it != aliasOf_.end())
      for (const Alias &a : it->second)
        if (live || llvm::any_of(a.roots, [&](Value r) {
              return !faces_.count(r) && usedAfter(r, at);
            }))
          found.push_back({cond ? andOf(cond, a.cond) : a.cond,
                           source == root ? a.source : source, exact && a.exact,
                           a.roots});
    if (!found.empty())
      aliasOrder_.try_emplace(b, aliasOrder_.size());
    for (Alias &a : found) {
      if (!cond)
        a.cond = a.cond ? andOf(a.cond, declare(boolType(), "", false))
                        : declare(boolType(), "", false);
      for (Value r : a.roots)
        aliases_[r].insert(b);
      // One buffer reached in two ways is one alias.
      llvm::SmallVector<Alias> &known = aliasOf_[b];
      auto twin = llvm::find_if(known, [&](const Alias &k) {
        return k.source == a.source && k.exact == a.exact && k.roots == a.roots;
      });
      if (twin == known.end())
        known.push_back(std::move(a));
      else
        twin->cond = orOf(twin->cond, a.cond);
    }
  }

  // The bytes under a face, or `r` itself.
  Value bytesOf(Value r) {
    auto f = faces_.find(r);
    return f == faces_.end() ? r : f->second.bytes;
  }

  // Whether the write that this op says a loan's lender had was passed on
  // to the loan, which is known to be the buffer written, or not, by a
  // condition (#1797).
  bool passedOn(contract::HavocOthersOp h) {
    Value by = h.getOwner();
    if (!by || !h->hasAttr("pia.lent") || h->hasAttr("pia.cells"))
      return false;
    Value root = rootOf(h.getBuffer()), w = rootOf(by);
    return tracksAlias(root, bytesOf(w)) || tracksAlias(w, bytesOf(root));
  }

  // Whether a write to `other` reaches `b` as one of its aliases.
  bool tracksAlias(Value b, Value other) {
    auto it = aliasOf_.find(b);
    return it != aliasOf_.end() &&
           llvm::any_of(it->second, [&](const Alias &a) {
             return llvm::is_contained(a.roots, other);
           });
  }

  // Passes what `root` holds now on to the buffers that may be it.
  void aliasWritten(Value root) {
    if (aliasOf_.empty() || keepAliases_)
      return;
    bool precise = std::exchange(preciseWrite_, false);
    Value arr = arrays_.lookup(root);
    llvm::SmallVector<Value> written{root};
    if (auto it = aliasOf_.find(root); it != aliasOf_.end()) {
      llvm::SmallVector<Alias> from = it->second;
      for (const Alias &a : from)
        for (Value r : a.roots) {
          Value old = arrays_.lookup(r);
          if (!old)
            continue;
          Value now;
          Value off = views_.lookup(a.source), len = lengths_.lookup(a.source);
          if (a.exact && arr && a.source == r && arr.getType() == old.getType())
            now = arr;
          else if (a.exact && rootOf(a.source) == r && !faces_.count(r) &&
                   off && len)
            now = writtenThrough(old, off, len);
          else
            now = declare(old.getType(), "", false);
          writeArray(r, ite(a.cond, now, old));
          forgetInner(r);
          written.push_back(r);
        }
    }
    refreshAliases(written, root);
    preciseWrite_ = precise;
  }

  // Set while a call that stores nothing to a buffer gives it the new
  // contents its contract speaks of.
  bool keepAliases_ = false;

  // Reads the buffers that may be `root`, but `except`, again from it.
  void refreshAliases(Value root, Value except) {
    if (aliases_.count(root))
      refreshAliases(llvm::ArrayRef<Value>(root), except);
  }

  // Reads the buffers that may be one of `written` again, but `except`, and
  // those that may be one of them. Each is read once, after what it may
  // be: a chain of `if`s has a path through every subset of its buffers.
  void refreshAliases(llvm::ArrayRef<Value> written, Value except) {
    if (keepAliases_)
      return;
    llvm::DenseSet<Value> now(written.begin(), written.end());
    llvm::SetVector<Value> readers;
    llvm::SmallVector<Value> todo(written.begin(), written.end());
    while (!todo.empty())
      if (auto it = aliases_.find(todo.pop_back_val()); it != aliases_.end())
        for (Value b : it->second)
          if (b != except && readers.insert(b))
            todo.push_back(b);
    if (readers.empty())
      return;
    bool precise = std::exchange(preciseWrite_, false);
    llvm::SmallVector<Value> order = readers.takeVector();
    llvm::sort(order, [&](Value a, Value b) {
      return aliasOrder_.lookup(a) < aliasOrder_.lookup(b);
    });
    for (Value b : order) {
      Value arr = arrays_.lookup(b);
      if (!arr)
        continue;
      llvm::SmallVector<Alias> from;
      llvm::copy_if(aliasOf_[b], std::back_inserter(from), [&](const Alias &a) {
        return llvm::any_of(a.roots, [&](Value r) { return now.contains(r); });
      });
      // One that may be a buffer in some unknown way holds anything: what
      // the others say of it adds nothing.
      if (llvm::any_of(from, [](const Alias &a) { return !a.exact; })) {
        arr = declare(arr.getType(), "", false);
        from.clear();
      }
      for (const Alias &a : from) {
        Value read = a.exact ? calleeArray(a.source) : Value();
        if (!read || read.getType() != arr.getType())
          read = declare(arr.getType(), "", false);
        arr = ite(a.cond, read, arr);
      }
      writeArray(b, arr);
      forgetInner(b);
      now.insert(b);
    }
    preciseWrite_ = precise;
  }
  // The buffers with an alias, in the order they were made.
  llvm::DenseMap<Value, unsigned> aliasOrder_;

  // A buffer that may have been written under another value: its elements'
  // lengths, or its slots' states, are unknown.
  void forgetInner(Value b, bool slots = false) {
    if (!slots && !innerLengths_.count(b))
      return;
    innerLengths_[b] =
        declare(mlir::smt::ArrayType::get(ctx_, bvType(), bvType()), "", false);
  }

  // An element of `root` was moved out, which changes only what its slots
  // hold.
  void slotsChanged(Value root) {
    if (aliasOf_.empty())
      return;
    llvm::SetVector<Value> others;
    auto readersOf = [&](Value r) {
      if (auto it = aliases_.find(r); it != aliases_.end())
        others.insert(it->second.begin(), it->second.end());
    };
    readersOf(root);
    for (const Alias &a : aliasOf_.lookup(root))
      for (Value r : a.roots) {
        others.insert(r);
        readersOf(r);
      }
    for (Value b : others)
      if (b != root && arrays_.count(b))
        forgetInner(b, /*slots=*/true);
  }

  // Values in program order, for a loop over a pointer-keyed map or set
  // whose body declares fresh constants: the constants are numbered in
  // the order the loop makes them, and a goal file must not depend on where
  // the heap put each value (#1531). A value's place is its path of
  // indices from the outermost block, the face keys' block first.
  using Path = llvm::SmallVector<unsigned, 8>;
  const Path &pathOf(mlir::Block *block) {
    auto [it, fresh] = blockPaths_.try_emplace(block);
    if (!fresh)
      return it->second;
    Path path;
    if (Operation *parent = block->getParentOp()) {
      path = pathOf(parent);
      mlir::Region *region = block->getParent();
      path.push_back(region->getRegionNumber());
      unsigned i = 0;
      for (mlir::Block &b : *region) {
        if (&b == block)
          break;
        ++i;
      }
      path.push_back(i);
    } else {
      path.push_back(block == &faceKeys_ ? 0 : 1);
    }
    // try_emplace's iterator may have moved while the parents were added.
    return blockPaths_[block] = std::move(path);
  }
  Path pathOf(Operation *op) {
    mlir::Block *block = op->getBlock();
    if (!block)
      return {2};
    if (!opIndex_.count(op)) {
      unsigned i = 0;
      for (Operation &o : *block)
        opIndex_[&o] = i++;
    }
    Path path = pathOf(block);
    path.push_back(1 + opIndex_.lookup(op));
    return path;
  }
  Path pathOf(Value v) {
    if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
      Path path = pathOf(arg.getOwner());
      path.push_back(0);
      path.push_back(arg.getArgNumber());
      return path;
    }
    Path path = pathOf(v.getDefiningOp());
    path.push_back(mlir::cast<mlir::OpResult>(v).getResultNumber());
    return path;
  }
  template <typename Keys>
  llvm::SmallVector<Value> inProgramOrder(const Keys &keys) {
    llvm::SmallVector<std::pair<Path, Value>> keyed;
    for (const auto &k : keys) {
      Value v;
      if constexpr (std::is_same_v<std::decay_t<decltype(k)>, Value>)
        v = k;
      else
        v = k.first;
      keyed.push_back({pathOf(v), v});
    }
    llvm::stable_sort(
        keyed, [](const auto &a, const auto &b) { return a.first < b.first; });
    llvm::SmallVector<Value> out;
    for (auto &[path, v] : keyed)
      out.push_back(v);
    return out;
  }
  llvm::DenseMap<mlir::Block *, Path> blockPaths_;
  llvm::DenseMap<Operation *, unsigned> opIndex_;

  // Replaces a root buffer's contents with unknown ones, and its elements'
  // lengths too when it holds slices.
  void havocArray(Value root) {
    setArray(root, declare(arrays_[root].getType(), "", false));
    if (innerLengths_.count(root))
      innerLengths_[root] = declare(innerLengths_[root].getType(), "", false);
  }

  // Typed faces (ADR 0130). A `cast` view of a byte buffer `m` reads the
  // face of its element type: one array per (m, t), indexed by byte
  // position, shared by every view of that type, so a second cast of
  // unchanged bytes reads what the first wrote. The face stands in for
  // the views as their root: `faceKey` is a placeholder value that only
  // keys `arrays_`, never an operand.
  struct Face {
    Value bytes;   // the byte buffer, a root
    unsigned size; // the element's bytes: 1, 2, 4 or 8
  };
  mlir::Block faceKeys_;
  std::map<std::pair<const void *, const void *>, Value> faceKeyOf_;
  llvm::DenseMap<Value, Face> faces_;
  llvm::DenseMap<Value, llvm::SmallVector<Value, 2>> facesOfBytes_;
  llvm::DenseMap<Value, Value> align_; // a byte buffer's address mod 8

  // The slice a `cast` view was made from: genCast marks the view
  // `pia.within` and builds its address from the slice's.
  static Value castSource(Value v) {
    auto view = v.getDefiningOp<ViewOp>();
    if (!view || !view->hasAttr("pia.within"))
      return {};
    auto from = view.getAddress().getDefiningOp<FromIndexOp>();
    auto at = from ? from.getInput().getDefiningOp<AddressOp>() : AddressOp();
    return at ? at.getSlice() : Value();
  }

  // The face a view reads, or null. Only a view of plain elements of a
  // byte buffer has one: a view filled with a default (bool, a ranged
  // integer) or of leases, and one of a buffer of wider elements, stays a
  // buffer of its own, which writes on either side forget.
  Value faceKey(Value view) {
    auto v = view.getDefiningOp<ViewOp>();
    if (!v || v->hasAttr("pia.fill") || holdsSlices(v.getType()))
      return {};
    Value src = castSource(view);
    if (!src)
      return {};
    Value bytes = rootBuf(src);
    if (cur_)
      if (auto a = cur_->alias.find(bytes); a != cur_->alias.end())
        bytes = a->second.first;
    if (bytes.getDefiningOp<ViewOp>())
      return {};
    // Integers are wide bit-vectors in the solver, so sizes come from the
    // Pia types: bytes are 8-bit integers.
    auto bytesOf = [](Type t) -> unsigned {
      if (auto i = mlir::dyn_cast<IntType>(t))
        return i.getStorageWidth() / 8;
      if (auto f = mlir::dyn_cast<mlir::FloatType>(t))
        return f.getWidth() / 8;
      return 0;
    };
    Type from;
    if (auto s = mlir::dyn_cast<SliceType>(bytes.getType()))
      from = s.getElementType();
    else if (auto a = mlir::dyn_cast<ArrayType>(bytes.getType()))
      from = a.getElementType();
    if (!from || !mlir::isa<IntType>(from) || bytesOf(from) != 1)
      return {};
    Type elem = mlir::cast<SliceType>(v.getType()).getElementType();
    unsigned size = bytesOf(elem);
    if (elem == from || (size != 1 && size != 2 && size != 4 && size != 8))
      return {};
    auto k =
        std::make_pair(bytes.getAsOpaquePointer(), elem.getAsOpaquePointer());
    auto it = faceKeyOf_.find(k);
    if (it != faceKeyOf_.end())
      return it->second;
    OpBuilder ob(ctx_);
    ob.setInsertionPointToEnd(&faceKeys_);
#if LLVM_VERSION_MAJOR >= 21
    Value key =
        mlir::UnrealizedConversionCastOp::create(
            ob, view.getLoc(), mlir::TypeRange{v.getType()}, mlir::ValueRange{})
            .getResult(0);
#else
    Value key =
        ob.create<mlir::UnrealizedConversionCastOp>(
              view.getLoc(), mlir::TypeRange{v.getType()}, mlir::ValueRange{})
            .getResult(0);
#endif
    faceKeyOf_[k] = key;
    faces_[key] = {bytes, size};
    facesOfBytes_[bytes].push_back(key);
    return key;
  }

  // A face's array where a demand first reads it: the walk's, which a face
  // created now joins, unless the demand reads memory before a call.
  Value faceArray(Value key, Type sort) {
    if (!cur_ || cur_->before)
      return declare(sort, "", false);
    if (Value a = arrays_.lookup(key))
      return a;
    return arrays_[key] = newFace(key, sort);
  }

  // A face the walk meets for the first time. It is what the bytes held on
  // entry too, for `old`, if nothing has written them since; otherwise
  // what it held then is unknown.
  Value newFace(Value key, Type sort) {
    Value fresh = declare(sort, "", false);
    Value bytes = faces_.lookup(key).bytes;
    Value then = bytes ? entryArrays_.lookup(bytes) : Value();
    if (then && !entryArrays_.count(key))
      entryArrays_[key] =
          then == arrays_.lookup(bytes) ? fresh : declare(sort, "", false);
    return fresh;
  }

  // Where a byte buffer passed to a call lies, for the callee's alias: its
  // byte root and the argument's first byte there, or null when it is not
  // plain bytes of a known root.
  std::pair<Value, Value> bytesAt(Value actual,
                                  llvm::DenseMap<Value, Value> &views) {
    auto bytesType = [](Type t) {
      Type e;
      if (auto sl = mlir::dyn_cast<SliceType>(t))
        e = sl.getElementType();
      else if (auto a = mlir::dyn_cast<ArrayType>(t))
        e = a.getElementType();
      auto i = mlir::dyn_cast_or_null<IntType>(e);
      return i && i.getStorageWidth() == 8;
    };
    if (!bytesType(actual.getType()))
      return {};
    actual = same(actual);
    Value root = rootBuf(actual);
    if (root.getDefiningOp<ViewOp>() || faceKey(root))
      return {};
    Value off = bv(0);
    if (actual != root) {
      off = views.lookup(actual);
      if (!off)
        off = views_.lookup(actual);
      if (!off)
        return {};
    }
    if (cur_)
      if (auto a = cur_->alias.find(root); a != cur_->alias.end())
        return {a->second.first, bvBin("add", a->second.second, off)};
    return {root, off};
  }

  // rootBuffer, through an `if` both of whose branches yield the same
  // buffer, such as a record's slice field when the `if` set another field
  // (ScalarizeRecords yields every field).
  Value rootBuf(Value b) {
    for (;;) {
      b = rootBuffer(b);
      auto it = sameAs_.find(b);
      if (it == sameAs_.end())
        return b;
      b = it->second;
    }
  }
  llvm::DenseMap<Value, Value> sameAs_;
  // The buffer an `if` result stands for, or the value itself.
  Value same(Value v) {
    for (auto it = sameAs_.find(v); it != sameAs_.end(); it = sameAs_.find(v))
      v = it->second;
    return v;
  }

  // The root whose array holds a buffer's elements: rootBuffer, or the
  // face a cast view reads.
  Value rootOf(Value buffer) {
    if (cur_)
      if (Value key = cur_->faced.lookup(buffer))
        return key;
    if (Value key = walkFaced_.lookup(buffer))
      return key;
    Value r = rootBuf(buffer);
    if (Value key = faceKey(r))
      return key;
    return r;
  }

  // How far apart a buffer's elements are in its root: a face's element
  // size, else 1.
  unsigned strideOf(Value buffer) {
    auto it = faces_.find(rootOf(buffer));
    return it == faces_.end() ? 1 : it->second.size;
  }

  // A byte buffer's address modulo 8: the cast's run-time check gives a
  // non-empty view only on aligned bytes, so two views of one face start
  // a whole number of elements apart and never overlap in part.
  Value alignOf(Value bytes) {
    Value &a = align_[bytes];
    if (!a)
      a = declare(bvType(), "", false);
    return a;
  }

  // `at`, rounded down to an element of a face of `size`-byte elements.
  Value faceElementAt(Value bytes, unsigned size, Value at) {
    if (size == 1)
      return at;
    Value mis = bvBin("and", bvBin("add", alignOf(bytes), at), bv(size - 1));
    return bvBin("sub", at, mis);
  }

  void forgetCell(Value root, Value at) {
    Value arr = arrays_.lookup(root);
    if (!arr)
      return;
    auto t = mlir::cast<mlir::smt::ArrayType>(arr.getType());
    arrays_[root] = create<mlir::smt::ArrayStoreOp>(
        t, arr, at, declare(t.getRangeType(), "", false));
  }

  // An element of `size` bytes at byte `at` of `bytes` was just written
  // through `written` (a face, or the bytes themselves): what the bytes and
  // every other face held there is unknown now.
  void forgetOverlap(Value bytes, Value written, Value at, unsigned size) {
    if (written != bytes)
      for (unsigned j = 0; j < size; ++j)
        forgetCell(bytes, bvBin("add", at, bv(j)));
    for (Value key : facesOfBytes_.lookup(bytes)) {
      if (key == written || !arrays_.count(key))
        continue;
      unsigned k = faces_[key].size;
      Value first = faceElementAt(bytes, k, at);
      for (unsigned j = 0; j * k < size || j == 0; ++j)
        forgetCell(key, bvBin("add", first, bv(j * k)));
      aliasWritten(key);
    }
    if (written != bytes)
      aliasWritten(bytes);
  }

  // The bytes [lo, lo + n) of `bytes` were written through `written`, a
  // face or the bytes: every other one is unknown over them.
  void forgetOverlapRange(Value bytes, Value written, Value lo, Value n) {
    if (written != bytes && arrays_.count(bytes))
      arrays_[bytes] = writtenThrough(arrays_[bytes], lo, n);
    for (Value key : facesOfBytes_.lookup(bytes)) {
      if (key == written || !arrays_.count(key))
        continue;
      unsigned k = faces_[key].size;
      arrays_[key] = writtenThrough(arrays_[key], bvBin("sub", lo, bv(k - 1)),
                                    bvBin("add", n, bv(k - 1)));
      aliasWritten(key);
    }
    if (written != bytes)
      aliasWritten(bytes);
  }

  // `root` changed in a way that does not say where: a byte buffer's faces,
  // or a face's bytes and sibling faces, are unknown.
  void forgetFacesOf(Value root) {
    if (forgettingFaces_)
      return;
    forgettingFaces_ = true;
    Value bytes = root;
    if (auto it = faces_.find(root); it != faces_.end())
      bytes = it->second.bytes;
    if (bytes != root && arrays_.count(bytes))
      arrays_[bytes] = declare(arrays_[bytes].getType(), "", false);
    for (Value key : facesOfBytes_.lookup(bytes))
      if (key != root && arrays_.count(key))
        arrays_[key] = declare(arrays_[key].getType(), "", false);
    // The aliases of each, read again now that all are up to date.
    if (bytes != root)
      refreshAliases(bytes, root);
    for (Value key : facesOfBytes_.lookup(bytes))
      if (key != root)
        refreshAliases(key, root);
    forgettingFaces_ = false;
  }
  bool forgettingFaces_ = false;

  // Zero of an element's sort: a spec array may hold `int` or `bool` (ADR
  // 0058), and a float array holds bit patterns of the float's width, whose
  // zero is +0.0.
  Value zeroOf(Type sort) {
    if (mlir::isa<mlir::smt::IntType>(sort))
      return intConst(APInt(64, 0));
    if (mlir::isa<mlir::smt::BoolType>(sort))
      return boolConst(false);
    if (auto b = mlir::dyn_cast<mlir::smt::BitVectorType>(sort))
      return bvConst(APInt(b.getWidth(), 0));
    if (auto a = mlir::dyn_cast<mlir::smt::ArrayType>(sort))
      return create<mlir::smt::ArrayBroadcastOp>(a, zeroOf(a.getRangeType()));
    // A sort with no zero, such as a theory's: some value of it.
    if (sort)
      return declare(sort, "", false);
    return bv(0);
  }

  // Element lengths with every element empty.
  Value emptyLengths() {
    return create<mlir::smt::ArrayBroadcastOp>(
        mlir::smt::ArrayType::get(ctx_, bvType(), bvType()), bv(0));
  }

  // Which slots of `root` are full before anything here touched them
  // (#1227): a parameter's on entry, every slot of an `out` buffer empty,
  // and anything else, or a buffer written since, unknown.
  Value heldBaseline(Value root) { return heldBaseline(root, heldWritten_); }
  Value heldBaseline(Value root, const llvm::DenseSet<Value> &written) {
    auto sort = mlir::smt::ArrayType::get(ctx_, bvType(), bvType());
    if (written.contains(root))
      return declare(sort, "", false);
    if (outFresh_.contains(root))
      return emptyLengths();
    // A cast of bytes holds nothing live: every element comes out moved
    // out of its slot, as its slices come out empty (#1141).
    if (root.getDefiningOp<ViewOp>())
      return emptyLengths();
    if (Value v = heldEntry_.lookup(root))
      return v;
    auto arg = mlir::dyn_cast<mlir::BlockArgument>(root);
    bool param = arg && arg.getOwner() == &fn_.getBody().front();
    Value v =
        param && isWritable(arg) && !hasModifier(arg.getArgNumber(), "inout")
            ? emptyLengths()
            : declare(sort, "", false);
    heldEntry_[root] = v;
    if (param)
      entryInner_[root] = v;
    return v;
  }

  // Which slots of `root` are full now.
  Value heldOf(Value root) {
    if (Value v = innerLengths_.lookup(root))
      return v;
    Value v = heldBaseline(root);
    innerLengths_[root] = v;
    return v;
  }

  // `heldOf` as a callee sees it, through a view.
  Value calleeHeld(Value actual) {
    heldOf(rootOf(actual));
    return calleeInner(actual);
  }

  // Whether the callee's contracts or body test `moved` of anything,
  // themselves or through a spec function they call (a map's `valid`).
  // Cached: it is asked at every call that returns a buffer.
  bool testsAnySlot(mlir::func::FuncOp callee) {
    Operation *key = callee.getOperation();
    if (auto it = anySlot_.find(key); it != anySlot_.end())
      return it->second;
    // Inserted before the walk, so a recursive call sees what is known.
    anySlot_[key] = false;
    if (callee.isExternal())
      return false;
    bool found = false;
    callee.walk([&](Operation *op) {
      if (mlir::isa<MovedOp>(op)) {
        found = true;
        return mlir::WalkResult::interrupt();
      }
      auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
      if (!call)
        return mlir::WalkResult::advance();
      // calleeOf, not lookupNearestSymbolFrom: the module's lookup scans
      // every operation, and this walk meets every call of every callee.
      auto g = calleeOf(call);
      if (g && g->hasAttr("pia.spec") && testsAnySlot(g)) {
        found = true;
        return mlir::WalkResult::interrupt();
      }
      return mlir::WalkResult::advance();
    });
    anySlot_[key] = found;
    return found;
  }

  // Whether the callee's contracts or body test `moved` of parameter `i`.
  bool testsMoved(mlir::func::FuncOp callee, unsigned i) {
    Operation *key = callee.getOperation();
    if (!movedParams_.count(key)) {
      llvm::SmallVector<bool> tests(callee.getNumArguments(), false);
      // Inserted before the walk, so a recursive call sees what is known.
      movedParams_[key] = tests;
      // rootBuf, not rootOf: a view in the callee is no face of this
      // function's.
      auto param = [&](Value buffer) -> int {
        auto a = mlir::dyn_cast<mlir::BlockArgument>(rootBuf(buffer));
        if (!a || a.getOwner() != &callee.getBody().front())
          return -1;
        return a.getArgNumber();
      };
      if (!callee.isExternal())
        callee.walk([&](Operation *op) {
          if (auto m = mlir::dyn_cast<MovedOp>(op)) {
            if (int a = param(m.getBuffer()); a >= 0)
              tests[a] = true;
            return;
          }
          // A spec function it passes the buffer to may test it, as a
          // map's `vacant` does through `vacant_at` (#1141).
          auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
          if (!call)
            return;
          // calleeOf: a module lookup scans every operation, and
          // declareSpecFunctions asks this of every spec function in
          // every query, which made it over a third of BtreeMap's encode.
          auto g = calleeOf(call);
          if (!g || g.isExternal() || !g->hasAttr("pia.spec"))
            return;
          for (auto [j, operand] : llvm::enumerate(call.getOperands()))
            if (mlir::isa<ArrayType, SliceType>(operand.getType()))
              if (int a = param(operand); a >= 0 && testsMoved(g, j))
                tests[a] = true;
        });
      movedParams_[key] = tests;
    }
    const llvm::SmallVector<bool> &tests = movedParams_[key];
    return i < tests.size() && tests[i];
  }

  bool hasModifier(unsigned index, llvm::StringRef modifier) {
    auto mods = fn_.getArgAttrOfType<mlir::StringAttr>(
        index, PiaDialect::getModifiersAttrName());
    return mods && sema::hasModifier(mods.getValue(), modifier.str());
  }

  bool isWritable(Value buffer) {
    auto arg = mlir::dyn_cast<mlir::BlockArgument>(buffer);
    if (!arg || arg.getOwner() != &fn_.getBody().front()) return false;
    auto mods = fn_.getArgAttrOfType<mlir::StringAttr>(
        arg.getArgNumber(), PiaDialect::getModifiersAttrName());
    return mods && (sema::hasModifier(mods.getValue(), "out") ||
                    sema::hasModifier(mods.getValue(), "inout"));
  }

  // --- path conditions and goals ---------------------------------------

  Value pathCondition() {
    Value pc = boolConst(true);
    for (Value c : pc_) pc = andOf(pc, c);
    return pc;
  }

  Operation *assume(Value t) {
    if (pc_.empty()) return assertTerm(t);
    return assertTerm(implies(pathCondition(), t));
  }

  // Names an assumption by what justifies it, `goal k`, `invariant n` or
  // `contract f`, when premises are tracked (#758). `#m` keeps two
  // assertions of the same premise apart, as for an `assume`.
  void labelPremise(Operation *as, const std::string &premise) {
    if (!trackPremises_ || !as)
      return;
    as->setAttr("pia.premise",
                b_.getStringAttr(cat(premise, "#", ++premiseLabels_)));
  }

  // A loop invariant assumed in or after its loop rests on the goals that
  // prove it on entry and after each iteration, which may come later in
  // the walk: it is named by its index among the function's invariants.
  void assumeInvariant(contract::InvariantOp inv, Value p) {
    Operation *as = assume(p);
    if (!trackPremises_)
      return;
    if (invariantIds_.empty())
      for (auto [k, op] : llvm::enumerate(invariantOps(fn_)))
        invariantIds_[op] = k;
    labelPremise(as, cat("invariant ", invariantIds_.lookup(inv)));
  }

  // What a goal before the target assumes, when not its own term: an
  // invariant on entry is proved with its loads' ranges as hypotheses but
  // assumed as written, so the queries after it are the same as without.
  Value assumeAs_;

  // `t`, a goal, with each `forall` the negated goal makes an `exists` (a
  // `forall` where `t` is not negated, an `exists` where it is) replaced
  // by its body at constants of its own: Z3 does the same, but this way
  // the constants are ours, so a counterexample shows the value that
  // breaks the claim, `z = 3`, and the value of each call in the body that
  // reads it, `holds a z = true`, rather than only the parameters, which
  // for a container are its allocators' fields (#1264).
  Value witnessed(Value t, bool positive) {
    Operation *def = t.getDefiningOp();
    if (!def)
      return t;
    auto rebuilt = [&](llvm::ArrayRef<bool> polarity) -> Value {
      llvm::SmallVector<Value> parts;
      bool changed = false;
      for (auto [o, p] : llvm::zip(def->getOperands(), polarity)) {
        parts.push_back(witnessed(o, p));
        changed = changed || parts.back() != o;
      }
      if (!changed)
        return t;
      if (mlir::isa<mlir::smt::AndOp>(def))
        return create<mlir::smt::AndOp>(boolType(), parts);
      if (mlir::isa<mlir::smt::OrOp>(def))
        return create<mlir::smt::OrOp>(boolType(), parts);
      if (mlir::isa<mlir::smt::ImpliesOp>(def))
        return implies(parts[0], parts[1]);
      if (mlir::isa<mlir::smt::NotOp>(def))
        return notOf(parts[0]);
      return create<mlir::smt::IteOp>(parts[0], parts[1], parts[2]);
    };
    if (mlir::isa<mlir::smt::AndOp, mlir::smt::OrOp>(def))
      return rebuilt(llvm::SmallVector<bool>(def->getNumOperands(), positive));
    if (mlir::isa<mlir::smt::ImpliesOp>(def))
      return rebuilt({!positive, positive});
    if (mlir::isa<mlir::smt::NotOp>(def))
      return rebuilt({!positive});
    if (auto ite = mlir::dyn_cast<mlir::smt::IteOp>(def)) {
      if (ite.getType() != boolType())
        return t;
      // The condition is read both ways; only the branches keep the sign.
      llvm::SmallVector<Value> parts{ite.getCond(),
                                     witnessed(ite.getThenValue(), positive),
                                     witnessed(ite.getElseValue(), positive)};
      if (parts[1] == ite.getThenValue() && parts[2] == ite.getElseValue())
        return t;
      return create<mlir::smt::IteOp>(parts[0], parts[1], parts[2]);
    }
    bool forall = mlir::isa<mlir::smt::ForallOp>(def);
    if (!(forall && positive) &&
        !(mlir::isa<mlir::smt::ExistsOp>(def) && !positive))
      return t;
    // At most a few levels, `forall (i in ..) (j in ..)`, and never one
    // nested in a term another witness's body copies.
    if (witnessDepth_ >= 4)
      return t;
    mlir::Block &body = def->getRegion(0).front();
    auto binder = def->getAttrOfType<mlir::StringAttr>("pia.binder");
    mlir::IRMapping map;
    // What reads a witness, this one or an enclosing quantifier's: `holds s
    // i` is in the body of `forall (j : u16)` nested in `forall (i : u16)`.
    llvm::DenseSet<Value> &reads = witnessReads_;
    for (mlir::BlockArgument a : body.getArguments()) {
      Value c = declare(a.getType(), "", false);
      map.map(a, c);
      reads.insert(c);
      std::string name = binder ? binder.getValue().str() : "witness";
      leads_.push_back({mlir::cast<mlir::smt::DeclareFunOp>(c.getDefiningOp())
                            .getNamePrefix()
                            ->str(),
                        name, sortKind(a.getType()), /*lead=*/true});
    }
    // The body's calls on the witness, by their source text, each once.
    llvm::SmallVector<std::pair<std::string, Value>> calls;
    llvm::StringSet<> shown;
    for (Operation &o : body.without_terminator()) {
      Operation *c = b_.clone(o, map);
      bool readsWitness = llvm::any_of(
          c->getOperands(), [&](Value v) { return reads.contains(v); });
      if (!readsWitness)
        continue;
      for (Value r : c->getResults())
        reads.insert(r);
      auto text = c->getAttrOfType<mlir::StringAttr>("pia.text");
      if (text && c->getNumResults() == 1 &&
          shown.insert(text.getValue()).second)
        calls.push_back({text.getValue().str(), c->getResult(0)});
    }
    for (auto &[label, value] : calls) {
      Value w = declare(value.getType(), "", false);
      leads_.push_back({mlir::cast<mlir::smt::DeclareFunOp>(w.getDefiningOp())
                            .getNamePrefix()
                            ->str(),
                        label, sortKind(value.getType()), /*lead=*/true});
      leadValues_.push_back(eq(w, value));
    }
    Value inner = map.lookupOrDefault(body.getTerminator()->getOperand(0));
    ++witnessDepth_;
    Value out = witnessed(inner, positive);
    --witnessDepth_;
    return out;
  }
  // An access of a spread's body, as its ownership goal gives it.
  struct Access {
    contract::AssertOp op;
    Value iv, from, to; // `to` is null for one cell
    std::vector<Value> path;
  };
  std::vector<Access> accesses_;
  // The first op made for one iteration, by the spread's variable: what a
  // query makes from there on is that iteration's own.
  llvm::DenseMap<Value, Operation *> spreadStart_;
  Race race_;

  void recordAccess(contract::AssertOp a) {
    if (target_ < 0 || done_ || replay_ || a.getAccess().empty())
      return;
    Access x{a, term(a.getAccess()[0]), term(a.getAccess()[1]), Value(), pc_};
    if (a.getAccess().size() > 2)
      x.to = term(a.getAccess()[2]);
    if (x.iv && x.from && (x.to || a.getAccess().size() == 2) &&
        spreadStart_.count(x.iv))
      accesses_.push_back(std::move(x));
  }

  static Race::Kind kindOf(contract::AssertOp a) {
    return {a->hasAttr("pia.writes"), a->hasAttr("pia.passes")};
  }

  // The parameter whose contents `array` is, as the program names it.
  std::string parameterOf(Value array) {
    for (mlir::BlockArgument p : fn_.getArguments())
      if (entryArrays_.lookup(p) == array)
        return argName(p.getArgNumber());
    return "";
  }

  // A second iteration of the spread whose access `op` is the goal, which
  // reaches a cell that `op` does, one of the two writing it (#76). The
  // iteration is a copy of all that the query says of the first since its
  // body began, with constants of its own, so both run from the same
  // state, and under the same hypotheses. Null for any other goal.
  Value raceWitness(Operation *op, Value negated) {
    using P = mlir::smt::BVCmpPredicate;
    if (accesses_.empty() || accesses_.back().op != op)
      return Value();
    const Access here = accesses_.back();
    Operation *start = spreadStart_.lookup(here.iv);
    mlir::Block *block = b_.getInsertionBlock();
    if (!start || start->getBlock() != block)
      return Value();
    auto name = here.op->getAttrOfType<mlir::StringAttr>("pia.races");
    bool writes = here.op->hasAttr("pia.writes");
    llvm::SmallVector<const Access *> others;
    for (const Access &x : accesses_)
      if (x.iv == here.iv &&
          x.op->getAttrOfType<mlir::StringAttr>("pia.races") == name &&
          (writes || x.op->hasAttr("pia.writes")))
        others.push_back(&x);
    if (others.empty())
      return Value();

    llvm::SmallVector<Operation *> made;
    for (Operation *o = start; o && !(b_.getInsertionPoint() != block->end() &&
                                      o == &*b_.getInsertionPoint());
         o = o->getNextNode())
      made.push_back(o);
    mlir::IRMapping map;
    Value race = negated;
    for (Operation *o : made) {
      if (auto d = mlir::dyn_cast<mlir::smt::DeclareFunOp>(o)) {
        map.map(d.getResult(), declare(d.getType(), "", false));
        continue;
      }
      if (auto a = mlir::dyn_cast<mlir::smt::AssertOp>(o)) {
        race = andOf(race, map.lookupOrDefault(a.getInput()));
        continue;
      }
      b_.clone(*o, map);
    }
    auto copy = [&](Value v) { return map.lookupOrDefault(v); };
    Value otherIv = copy(here.iv);
    race = andOf(race, notOf(eq(here.iv, otherIv)));

    // The cell, in both ranges, and the other iteration's access.
    Value cell = declare(bvType(), "", false);
    Value which = declare(bvType(), "", false);
    auto reaches = [&](Value from, Value to) {
      return to ? andOf(cmp(P::sle, from, cell), cmp(P::slt, cell, to))
                : eq(cell, from);
    };
    race = andOf(race, reaches(here.from, here.to));
    Value any = boolConst(false);
    for (auto [k, x] : llvm::enumerate(others)) {
      Value path = eq(which, bv(k));
      for (Value c : x->path)
        path = andOf(path, copy(c));
      any = orOf(any, andOf(path, reaches(copy(x->from),
                                          x->to ? copy(x->to) : Value())));
      race_.others.push_back(kindOf(x->op));
    }
    race = andOf(race, any);

    auto show = [&](Value v, const std::string &as) {
      leads_.push_back({mlir::cast<mlir::smt::DeclareFunOp>(v.getDefiningOp())
                            .getNamePrefix()
                            ->str(),
                        as, sortKind(v.getType()), /*lead=*/true});
    };
    race_.buffer = name.getValue().str();
    race_.var = here.op->getAttrOfType<mlir::StringAttr>("pia.var").str();
    race_.here = kindOf(here.op);
    leads_.clear();
    show(here.iv, race_.var);
    show(otherIv, race_.var + "'");
    show(cell, "c");
    // What each iteration reads of a parameter at its own variable, when
    // the cell depends on it: the histogram's pixel.
    llvm::SmallVector<Value> work{here.from};
    llvm::SmallPtrSet<Operation *, 16> seen;
    llvm::StringSet<> shown;
    while (!work.empty()) {
      Operation *d = work.pop_back_val().getDefiningOp();
      if (!d || !seen.insert(d).second)
        continue;
      work.append(d->operand_begin(), d->operand_end());
      auto read = mlir::dyn_cast<mlir::smt::ArraySelectOp>(d);
      if (!read || read.getIndex() != here.iv)
        continue;
      std::string of = parameterOf(read.getArray());
      if (of.empty() || !shown.insert(of).second)
        continue;
      for (Value v : {read.getResult(), copy(read.getResult())}) {
        Value w = declare(v.getType(), "", false);
        race = andOf(race, eq(w, v));
        show(w, cat(of, ".[", race_.var, v == read.getResult() ? "]" : "']"));
      }
    }
    show(which, "");
    return race;
  }

  unsigned witnessDepth_ = 0;
  llvm::DenseSet<Value> witnessReads_;
  // The witnesses and the calls' values at them, which only the lead query
  // declares; the equalities that name the calls' values; the negated goal
  // with them; and the ops built for it alone.
  std::vector<Decl> leads_;
  llvm::SmallVector<Value> leadValues_;
  Value leadTerm_;
  std::vector<Operation *> leadOps_;

  // Registers goal number `counter_`. In the listing walk it records the
  // goal; in a query it asserts the negation at the target and assumes
  // the goal everywhere before it, and nothing after.
  void goal(ObligationKind kind, Operation *op, std::string claim, Value term,
            bool byIntervals,
            std::vector<std::pair<std::string, Value>> witnesses = {},
            int probeArm = -1) {
    // A replayed walk asks nothing: its goals were asked where it was
    // first walked (stepWhile).
    if (replay_) {
      if (probeArm < 0)
        assume(assumeAs_ ? assumeAs_ : term);
      return;
    }
    // Once the target is asked, the query is built: a later goal of the
    // same op, such as the next operand's, must not be assumed, or a goal
    // that fails would prove the one asked before it (#1352).
    if (done_)
      return;
    int index = counter_++;
    // A probe's `false` is what is asked, never what holds.
    bool probe = probeArm >= 0;
    if (target_ < 0) {
      Goal g{kind, op, std::move(claim)};
      g.byIntervals = byIntervals;
      g.probeArm = probeArm;
      g.guarded = guardDepth_ > 0;
      goals_.push_back(std::move(g));
      if (!probe)
        assume(assumeAs_ ? assumeAs_ : term);
      return;
    }
    if (index != target_) {
      if (!probe)
        labelPremise(assume(assumeAs_ ? assumeAs_ : term), cat("goal ", index));
      return;
    }
    ownNames_ = nextName_;
    // A cost goal's query, alone, holds the definitions of its counter's
    // sums (costSum).
    if (llvm::StringRef(claim).starts_with("the cost on"))
      for (Value d : costDefs_)
        assertTerm(d);
    for (auto &[label, value] : witnesses) {
      Value w = declare(value.getType(), "", false);
      witnesses_.push_back({mlir::cast<mlir::smt::DeclareFunOp>(
                                w.getDefiningOp()).getNamePrefix()->str(),
                            label, sortKind(value.getType())});
      assertTerm(eq(w, value));
    }
    // The vacuity check (ADR 0036, step 7) asks whether the hypotheses
    // hold at all, so it asserts them without the negated goal.
    if (vacuity_) {
      goalAssert_ =
          create<mlir::smt::AssertOp>(andOf(pathCondition(), boolConst(true)));
      done_ = true;
      return;
    }
    // The attempt with definitions over parameters is for a claim that
    // applies such a spec itself, as #618's does: one that only assumes
    // facts about it is proved as before.
    wantsParamDefs_ = !definedApps_.empty() && readsAny(term, definedApps_);
    Value path = pathCondition();
    leftUnshown_ = hasUnshown(term);
    Value asked = goalTerm(term);
    Value negated = andOf(path, notOf(asked));
    // The negated goal with its quantifiers' witnesses named (witnessed),
    // for the counterexample alone: solved only once the goal has failed,
    // so a proof's query, and its cost, stay what they were (#1264). Its
    // terms are the ops built from here to the goal's assertion, which
    // buildQuery exports and then erases.
    mlir::Block *block = b_.getInsertionBlock();
    mlir::Block::iterator at = b_.getInsertionPoint();
    Operation *before = at == block->begin() ? nullptr : &*std::prev(at);
    Value race = raceWitness(op, negated);
    Value shown = race ? Value() : witnessed(asked, true);
    if (race) {
      leadTerm_ = race;
      for (Operation *o = before ? before->getNextNode() : &block->front();
           o && (at == block->end() || o != &*at); o = o->getNextNode())
        leadOps_.push_back(o);
    } else if (!leads_.empty()) {
      Value led = andOf(path, notOf(shown));
      for (Value e : leadValues_)
        led = andOf(led, e);
      leadTerm_ = led;
      for (Operation *o = before ? before->getNextNode() : &block->front();
           o && (at == block->end() || o != &*at); o = o->getNextNode())
        leadOps_.push_back(o);
    }
    goalAssert_ = create<mlir::smt::AssertOp>(negated);
    done_ = true;
    dropUnusedDefinitions();
  }

  // Assertions that only say what a fresh constant is, each with that
  // constant, in the order they are made: the cells a spread's iteration
  // owns, when that is a tile, and the tile's ends (#76). Some value of the
  // constant always meets its definition, so where nothing else in a query
  // reads it, the query holds just as well without it. The queries of a
  // spread with no tiles stay as they are: dropping it there made them slower.
  std::vector<std::pair<Value, Operation *>> definitions_;

  // Whether an assertion other than `except` reads `v`.
  static bool readElsewhere(Value v, Operation *except) {
    llvm::SmallVector<Value> work{v};
    llvm::SmallPtrSet<Operation *, 16> seen;
    while (!work.empty())
      for (Operation *user : work.pop_back_val().getUsers())
        // A use under a quantifier is a use of the quantifier's value.
        for (Operation *o = user; o && !mlir::isa<mlir::smt::SolverOp>(o);
             o = o->getParentOp()) {
          if (!seen.insert(o).second)
            break;
          if (mlir::isa<mlir::smt::AssertOp>(o) && o != except)
            return true;
          work.append(o->result_begin(), o->result_end());
        }
    return false;
  }

  void dropUnusedDefinitions() {
    // The last first: an array's definition reads the ends of its tile.
    for (auto &[value, made] : llvm::reverse(definitions_))
      if (made && value.getDefiningOp<mlir::smt::DeclareFunOp>() &&
          !readElsewhere(value, made))
        made->erase();
    definitions_.clear();
  }

  static bool yields(Operation *op) { return op->hasAttr("pia.yielded"); }

  static std::string overflowClaim(Operation *op) {
    std::string type = sema::typeName(op->getResult(0).getType());
    if (yields(op))
      return cat("the number of values yielded fits in ", type);
    return cat(opSpelling(op), " does not overflow ", type);
  }

  // A field buffer's copy of a load, store or slice whose bound the first
  // field's copy carries (transforms/ScalarizeRecords.cpp).
  static bool boundsShared(Operation *op) {
    return op->hasAttr(PiaDialect::getBoundsSharedAttrName());
  }

  // A move of a linear element out of its slot, or a store of one into
  // it, whose slot's state the verifier keeps (#1227); an element that
  // owns slices keeps its state in their lengths instead.
  static bool movesOwner(StoreOp store) {
    return !mlir::isa<SliceType>(store.getValue().getType()) &&
           (store->hasAttr("pia.moved_out") || store->hasAttr("pia.fills"));
  }

  // The state, before this fill, of the slot a slice store of a whole
  // element fills, as the element's first store keeps it: the store of
  // the same element into the same slot, next to it in the block.
  Value slotBeforeFill(StoreOp slice, Value at) {
    auto sibling = [&](Operation &o) {
      auto s = mlir::dyn_cast<StoreOp>(&o);
      return s && s != slice && movesOwner(s) && !boundsShared(s) &&
                     s->hasAttr("pia.fills") &&
                     s.getIndex() == slice.getIndex() &&
                     s->getLoc() == slice->getLoc()
                 ? s
                 : StoreOp();
    };
    for (Operation *o = slice->getPrevNode(); o; o = o->getPrevNode()) {
      if (StoreOp s = sibling(*o))
        return heldBeforeFill_.lookup(s.getOperation());
      if (!mlir::isa<StoreOp>(o) || o->getLoc() != slice->getLoc())
        break;
    }
    for (Operation *o = slice->getNextNode(); o; o = o->getNextNode()) {
      if (StoreOp s = sibling(*o))
        return create<mlir::smt::ArraySelectOp>(heldOf(rootOf(s.getBuffer())),
                                                at);
      if (!mlir::isa<StoreOp>(o) || o->getLoc() != slice->getLoc())
        break;
    }
    return Value();
  }

  // A bounds goal, or only its assumption on an op whose bound is shared.
  void boundsGoal(Operation *op, std::string claim, Value term,
                  bool byIntervals,
                  std::vector<std::pair<std::string, Value>> witnesses) {
    // A generator's sequence has no end (#77): nothing to prove or to know.
    if (yields(op))
      return;
    if (boundsShared(op)) {
      assume(term);
      return;
    }
    goal(ObligationKind::inbounds, op, std::move(claim), term, byIntervals,
         std::move(witnesses));
  }

  void skipped(ObligationKind kind, Operation *op, std::string claim,
               std::string reason) {
    if (replay_)
      return;
    counter_++;
    if (target_ < 0) {
      Goal g{kind, op, std::move(claim)};
      g.skipped = true;
      g.reason = std::move(reason);
      goals_.push_back(std::move(g));
    }
  }

  // A loop the encoding cannot follow, such as one whose bounds it cannot
  // encode: every goal inside is skipped, and what the loop computes or
  // writes is unknown afterwards.
  bool skipLoop(Operation *loop) {
    loop->walk([&](Operation *op) {
      if (op == loop) return;
      for (auto &[kind, claim] : describe(op))
        skipped(kind, op, claim, "the loop could not be encoded");
    });
    for (Value r : loop->getResults())
      if (auto v = havoc(r.getType())) env_[r] = *v;
    for (Value buffer : writtenBuffers(loop)) havocArray(buffer);
    return true;
  }

  // The goals an op raises, without their terms.
  std::vector<std::pair<ObligationKind, std::string>> describe(Operation *op) {
    std::vector<std::pair<ObligationKind, std::string>> out;
    if (mlir::isa<contract::InvariantOp>(op)) {
      out.push_back({ObligationKind::invariant,
                     "the loop invariant holds on entry"});
      out.push_back({ObligationKind::invariant,
                     "the loop invariant holds after each iteration"});
    }
    if (mlir::isa<contract::DecreasesOp>(op) &&
        !mlir::isa<mlir::func::FuncOp>(op->getParentOp()))
      out.push_back({ObligationKind::decreases, "the measure decreases"});
    if (spec_.contains(op) || insideQuantifier(op)) return out;
    if (auto m = arithMode(op)) {
      if (mlir::isa<DivOp, RemOp>(op))
        out.push_back({ObligationKind::nonzero, "the divisor is not zero"});
      if (mlir::isa<ShlOp, ShrOp>(op))
        out.push_back({ObligationKind::shift, shiftClaim(op)});
      if (*m == OverflowMode::proof && !mlir::isa<RemOp>(op))
        out.emplace_back(ObligationKind::nooverflow, overflowClaim(op));
    }
    if (mlir::isa<RotlOp, RotrOp>(op))
      out.push_back({ObligationKind::shift, shiftClaim(op)});
    if (auto c = mlir::dyn_cast<ConvertOp>(op))
      if (c.getOverflow() == OverflowMode::proof && !c.isWidening())
        out.push_back({ObligationKind::nooverflow,
                       cat("the value fits in ", sema::typeName(c.getType()))});
    if (auto c = mlir::dyn_cast<FloatToIntOp>(op))
      out.push_back({ObligationKind::nooverflow, floatFitsClaim(c)});
    if (auto t = mlir::dyn_cast<ToIndexOp>(op))
      if (t.getInput().getType().isSigned() && !t.getLoopBound())
        out.push_back({ObligationKind::nooverflow, "the index is not negative"});
    if (auto f = mlir::dyn_cast<FromIndexOp>(op))
      if (!f.getType().contains(APInt::getMaxValue(64).zext(kBoundWidth)))
        out.push_back({ObligationKind::nooverflow,
                       cat("the index fits in ", sema::typeName(f.getType()))});
    if (mlir::isa<LoadOp, StoreOp>(op) && !boundsShared(op) && !yields(op))
      out.push_back({ObligationKind::inbounds, "the index is within bounds"});
    if (auto store = mlir::dyn_cast<StoreOp>(op);
        store && store->hasAttr("pia.fills") &&
        mlir::isa<SliceType>(store.getValue().getType()))
      out.push_back(
          {ObligationKind::emptyslot, "the element written over owns nothing"});
    if (auto store = mlir::dyn_cast<StoreOp>(op);
        store && movesOwner(store) && !boundsShared(op))
      out.emplace_back(ObligationKind::emptyslot,
                       store->hasAttr("pia.fills")
                           ? "the slot it fills was moved out of"
                           : "the element is in its slot");
    if (mlir::isa<SliceOp>(op) && !boundsShared(op))
      out.push_back({ObligationKind::inbounds, "the slice is within bounds"});
    if (mlir::isa<AbortOp>(op))
      out.push_back({ObligationKind::assert_, "'abort' is never reached"});
    if (mlir::isa<contract::AssertOp>(op))
      out.push_back({ObligationKind::assert_, "the assertion holds"});
    if (mlir::isa<contract::EnsuresOp>(op)) {
      auto claim = op->getAttrOfType<mlir::StringAttr>("pia.claim");
      out.emplace_back(ObligationKind::ensures,
                       claim ? claim.getValue().str()
                             : "the postcondition holds");
    }
    if (auto o = mlir::dyn_cast<contract::ObligationOp>(op)) {
      auto claim = o->getAttrOfType<mlir::StringAttr>("pia.claim");
      out.push_back({o.getKind(),
                     claim ? claim.getValue().str() : "the obligation holds"});
    }
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
      if (auto callee = calleeOf(call))
        if (!callee.isExternal())
          for (auto r : callee.getBody().front().getOps<contract::RequiresOp>()) {
            (void)r;
            out.push_back({ObligationKind::requires_,
                           cat("the precondition of '",
                               shownCallee(call.getCallee()), "' holds")});
          }
    return out;
  }

  // --- intervals ---------------------------------------------------------

  using Interval = std::pair<APInt, APInt>;  // 192-bit signed

  static Interval rangeOf(IntType t) {
    return {t.getLo().sextOrTrunc(192), t.getHi().sextOrTrunc(192)};
  }
  static bool within(const Interval &i, IntType t) {
    Interval r = rangeOf(t);
    return r.first.sle(i.first) && i.second.sle(r.second);
  }

  // The values `v` can take, from its type, looking through widening
  // conversions and constants: `a + b` on u8 values widened to u16 adds
  // ranges [0, 255], not [0, 65535].
  static Interval valueRange(Value v) {
    Interval type = rangeOf(mlir::cast<IntType>(v.getType()));
    if (auto c = v.getDefiningOp<ConvertOp>())
      if (c.isWidening()) return valueRange(c.getInput());
    if (auto k = v.getDefiningOp<ConstantOp>()) {
      APInt x = k.getValue().sextOrTrunc(192);
      return {x, x};
    }
    // A proof-mode result is exact, and its own goal keeps it in its type,
    // so its range is the exact range clipped to the type.
    Operation *op = v.getDefiningOp();
    if (op && arithMode(op) == OverflowMode::proof)
      if (auto exact = exactRange(op))
        return clip(*exact, type);
    return type;
  }

  static Interval clip(const Interval &i, const Interval &to) {
    return {i.first.slt(to.first) ? to.first : i.first,
            i.second.sgt(to.second) ? to.second : i.second};
  }

  // The exact result range of an arithmetic op on its operand ranges.
  static std::optional<Interval> exactRange(Operation *op) {
    if (!mlir::isa<IntType>(op->getOperand(0).getType()) ||
        !mlir::isa<IntType>(op->getOperand(1).getType()))
      return std::nullopt;
    return exactRange(op, valueRange(op->getOperand(0)),
                      valueRange(op->getOperand(1)));
  }
  static std::optional<Interval> exactRange(Operation *op, const Interval &a,
                                            const Interval &c) {
    if (mlir::isa<AddOp>(op))
      return Interval{a.first + c.first, a.second + c.second};
    if (mlir::isa<SubOp>(op))
      return Interval{a.first - c.second, a.second - c.first};
    if (mlir::isa<MulOp>(op)) {
      APInt ps[] = {a.first * c.first, a.first * c.second, a.second * c.first,
                    a.second * c.second};
      APInt lo = ps[0], hi = ps[0];
      for (const APInt &p : ps) {
        if (p.slt(lo)) lo = p;
        if (p.sgt(hi)) hi = p;
      }
      return Interval{lo, hi};
    }
    // Non-negative operands: the quotient lies in [0, a]. Division by zero
    // is its own goal.
    if (mlir::isa<DivOp>(op) && !a.first.isNegative() && !c.first.isNegative())
      return Interval{APInt(192, 0), a.second};
    if (mlir::isa<BAndOp, BOrOp, BXorOp>(op)) {
      bool nonneg = !a.first.isNegative() && !c.first.isNegative();
      if (nonneg && mlir::isa<BAndOp>(op))
        return Interval{APInt(192, 0), a.second.slt(c.second) ? a.second
                                                               : c.second};
      // Both operands fit k signed bits, so the result does too; with no
      // sign bit set on either side, it is not negative.
      unsigned k = std::max({a.first.getSignificantBits(),
                             a.second.getSignificantBits(),
                             c.first.getSignificantBits(),
                             c.second.getSignificantBits()});
      APInt hi = APInt::getSignedMaxValue(k).sext(192);
      APInt lo = nonneg ? APInt(192, 0) : APInt::getSignedMinValue(k).sext(192);
      return Interval{lo, hi};
    }
    // a >> b lies between a and 0, whatever b is.
    if (mlir::isa<ShrOp>(op)) {
      APInt zero(192, 0);
      return Interval{a.first.slt(zero) ? a.first : zero,
                      a.second.sgt(zero) ? a.second : zero};
    }
    // a << b is a * 2^b, for the amounts its own goal allows.
    if (mlir::isa<ShlOp>(op)) {
      if (c.first.isNegative()) return std::nullopt;
      uint64_t lo = c.first.getZExtValue();
      uint64_t hi = std::min<uint64_t>(
          c.second.getActiveBits() > 16 ? 1u << 16 : c.second.getZExtValue(),
          shiftWidth(op) - 1);
      if (lo > hi) return std::nullopt;
      APInt ps[] = {a.first.shl(lo), a.first.shl(hi), a.second.shl(lo),
                    a.second.shl(hi)};
      APInt rlo = ps[0], rhi = ps[0];
      for (const APInt &p : ps) {
        if (p.slt(rlo)) rlo = p;
        if (p.sgt(rhi)) rhi = p;
      }
      return Interval{rlo, rhi};
    }
    return std::nullopt;
  }

  // Whether the operand ranges alone prove that `op` does not overflow.
  bool arithByIntervals(Operation *op) {
    auto res = mlir::cast<IntType>(op->getResult(0).getType());
    auto exact = exactRange(op);
    if (exact && within(*exact, res))
      return true;
    // Arithmetic on range types has the exact range of its result as its
    // type (#151), which for a quotient is tighter than the range above.
    if (!mlir::isa<DivOp, ShrOp>(op))
      return false;
    Interval a = valueRange(op->getOperand(0));
    Interval c = valueRange(op->getOperand(1));
    auto tight = exactArithRange(op->getName().stripDialect(), a.first,
                                 a.second, c.first, c.second, shiftWidth(op));
    return tight && within(*tight, res);
  }

  bool indexByIntervals(Value buffer, Value index) {
    auto arr = mlir::dyn_cast<ArrayType>(buffer.getType());
    if (!arr || arr.getLength() == 0) return false;
    IntType valid = IntType::get(ctx_, APInt(kBoundWidth, 0),
                                 APInt(kBoundWidth, arr.getLength() - 1));
    if (auto t = index.getDefiningOp<ToIndexOp>())
      return within(valueRange(t.getInput()), valid);
    if (auto c = index.getDefiningOp<mlir::arith::ConstantIndexOp>())
      return c.value() >= 0 &&
             static_cast<uint64_t>(c.value()) < arr.getLength();
    return false;
  }

  // --- the walk ----------------------------------------------------------

  Value term(Value v) { return env_.lookup(v); }

  // Whether `with name` reveals the function `sym`: the function itself,
  // or an instance of it, `name<k>` in a generic proof or `name<u32>` at a
  // type, since `with` names the generic and a body calls its instances.
  static bool reveals(llvm::StringRef name, llvm::StringRef sym) {
    return sym == name || (sym.starts_with(name) && sym.size() > name.size() &&
                           sym[name.size()] == '<');
  }

  // Encodes the ops of `block` in order. Returns false once the target
  // goal has been reached. `yields` receives an scf.yield's operands.
  bool walkBlock(mlir::Block &block, llvm::SmallVectorImpl<Value> *yields) {
    // The reveals made in this block end with it (ADR 0063).
    blockReveals_.push_back(0);
    struct EndReveals {
      Encoder &e;
      ~EndReveals() {
        for (unsigned i = 0; i < e.blockReveals_.back(); ++i)
          e.revealed_.pop_back();
        e.blockReveals_.pop_back();
      }
    } endReveals{*this};
    for (Operation &op : block) {
      if (auto y = mlir::dyn_cast<mlir::scf::YieldOp>(op)) {
        if (yields)
          for (Value v : y.getOperands()) yields->push_back(term(v));
        continue;
      }
      // A while loop's condition, then the values it passes on.
      if (auto c = mlir::dyn_cast<mlir::scf::ConditionOp>(op)) {
        if (yields) {
          yields->push_back(term(c.getCondition()));
          for (Value v : c.getArgs()) yields->push_back(term(v));
        }
        continue;
      }
      llvm::SaveAndRestore<Operation *> at(step_, &op);
      if (!step(&op)) return false;
      if (done_) return false;
    }
    return true;
  }

  // Holds a spec body's guard (specBodyGuard) for one step: on the path
  // condition when the query is the guarded one, and counted either way, so
  // the goals it raises are marked as having one.
  struct GuardScope {
    Encoder &e;
    bool held, pushed;
    GuardScope(Encoder &e, Value g)
        : e(e), held(bool(g)), pushed(held && e.guards_) {
      e.guardDepth_ += held;
      if (pushed)
        e.pc_.push_back(g);
    }
    ~GuardScope() {
      e.guardDepth_ -= held;
      if (pushed)
        e.pc_.pop_back();
    }
  };

  // The guard of an op in a spec function's body: see contractGuard.
  Value specBodyGuard(Operation *op) {
    if (op->getNumResults() == 0)
      return Value();
    auto f = op->getParentOfType<mlir::func::FuncOp>();
    if (!f || !f->hasAttr(PiaDialect::getSpecAttrName()))
      return Value();
    return contractGuard(op, guards_);
  }

  bool step(Operation *op) {
    using P = mlir::smt::BVCmpPredicate;
    bool spec = spec_.contains(op);

    // A spec function's body is built as a contract is, with `&&`, `||`
    // and `==>` as eager logic (IRGen's genLogicChain), so an op on the
    // right of one is needed only under that operator's guard, as the
    // short-circuit `scf.if` of ordinary code would give it (#973).
    GuardScope guarded(*this, !spec ? specBodyGuard(op) : Value());

    // `with f` (ADR 0063): f's definition is a fact for its calls from
    // here to the end of the scope, and for the calls met before.
    if (auto r = mlir::dyn_cast<contract::RevealOp>(op)) {
      llvm::StringRef name = r.getCallee();
      // The end of `with f in e`.
      if (r->hasAttr("pia.end")) {
        auto at = llvm::find(llvm::reverse(revealed_), name);
        if (at != revealed_.rend()) {
          revealed_.erase(std::next(at).base());
          if (!blockReveals_.empty() && blockReveals_.back() > 0)
            --blockReveals_.back();
        }
        return true;
      }
      // `with f, g` reveals both before either unfolds, so that a call
      // of g inside f's body, under a quantifier there, is unfolded too:
      // only calls outside every quantifier wait for a later reveal.
      if (skipReveals_.erase(op))
        return true;
      llvm::SmallVector<llvm::StringRef> names{name};
      for (Operation *next = op->getNextNode(); next;
           next = next->getNextNode()) {
        auto more = mlir::dyn_cast<contract::RevealOp>(next);
        if (!more || more->hasAttr("pia.end"))
          break;
        names.push_back(more.getCallee());
        skipReveals_.insert(next);
      }
      if (blockReveals_.empty())
        blockReveals_.push_back(0);
      for (llvm::StringRef n : names) {
        revealed_.push_back(n);
        ++blockReveals_.back();
      }
      std::vector<Hidden> hidden = std::move(hiddenCalls_);
      hiddenCalls_.clear();
      knownCalls_.clear();
      for (Hidden &h : hidden) {
        if (!llvm::any_of(names, [&](llvm::StringRef n) {
              return reveals(n, h.callee.getSymName());
            })) {
          hiddenCalls_.push_back(std::move(h));
          continue;
        }
        if (Value again = specCall(h.callee, h.k, h.args))
          define(eq(h.app, again));
      }
      return true;
    }

    if (mlir::isa<mlir::func::ReturnOp>(op)) return true;

    if (auto r = mlir::dyn_cast<contract::RequiresOp>(op)) {
      assume(term(r.getPredicate()));
      return true;
    }
    if (auto a = mlir::dyn_cast<contract::AssumeOp>(op)) {
      // A fact IRGen derives from the language's rules, such as that a box
      // just made is full, is no premise anyone trusts.
      if (a->hasAttr("pia.derived")) {
        assume(term(a.getPredicate()));
        return true;
      }
      // An `assume` is trusted (ADR 0023). Its assertion is tracked like
      // an axiom's, `assume file:line:col`, so that the unsat core says
      // which goals rest on it; `#k` keeps two encodings of it apart.
      Operation *as = assume(term(a.getPredicate()));
      std::string label = cat("assume ", formatLoc(op->getLoc()));
      sentAssumes_.push_back(label);
      label += cat("#", sentAssumes_.size());
      as->setAttr("pia.axiom", b_.getStringAttr(label));
      return true;
    }
    // Checked by running, never proved or assumed (ADR 0101, section 3).
    if (mlir::isa<contract::CheckOp, contract::ShowOp>(op))
      return true;
    // A row that met the condition when it ran meets it in the proof. One
    // that did not may only have run out of steps.
    if (auto h = mlir::dyn_cast<contract::HoldsOp>(op)) {
      Value met = declare(boolType(), "");
      assume(implies(met, term(h.getPredicate())));
      env_[h.getResult()] = met;
      return true;
    }
    if (auto e = mlir::dyn_cast<contract::EnsuresOp>(op)) {
      // A lemma of a model check says which axiom it proves (ADR 0036).
      // And a function of a type that refines a theory, which of the
      // theory's it implements (ADR 0102, section 5).
      auto claim = e->getAttrOfType<mlir::StringAttr>("pia.claim");
      if (!claim)
        claim = fn_->getAttrOfType<mlir::StringAttr>("pia.obligation");
      goal(ObligationKind::ensures, op,
           claim ? claim.getValue().str() : "the postcondition holds",
           term(e.getPredicate()), false);
      return true;
    }
    if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op);
        h && h->hasAttr("pia.from_start")) {
      // At the start of a spread's iteration: the cells it owns hold what
      // they held before the loop.
      using P = mlir::smt::BVCmpPredicate;
      Value root = rootOf(h.getBuffer());
      Value cur = arrays_.lookup(root), before = spreadBefore_.lookup(root);
      Value len = lengths_.lookup(root);
      Value iv = term(h.getIv());
      std::optional<Shares> shares = sharesOf(h);
      if (!cur || !before || !len || !iv || !shares)
        return true;
      shares->nameTile(*this, iv);
      auto at = mlir::cast<mlir::smt::ArrayType>(cur.getType());
      Value keep = forallIndex([&](Value c) {
        Value in = andOf(cmp(P::sge, c, bv(0)), cmp(P::slt, c, len));
        Value own = andIf(shares->inView(*this, c), shares->owns(*this, c, iv));
        return implies(
            andOf(in, own),
            eq(create<mlir::smt::ArraySelectOp>(at.getRangeType(), cur, c),
               create<mlir::smt::ArraySelectOp>(at.getRangeType(), before, c)));
      });
      Operation *made = assume(keep);
      if (shares->tiled())
        definitions_.emplace_back(cur, made);
      if (shares->whole())
        derived_[cur] = {before, Value(), shares->owner, iv};
      return true;
    }
    if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op);
        h && h->hasAttr("pia.written")) {
      if (chosen_.contains(rootOf(h.getBuffer())))
        refuseChosenWrite(op);
      writtenByLambda(h.getBuffer(), h.getIv());
      return true;
    }
    if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op);
        h && h->hasAttr("pia.lent")) {
      // A loan whose lender a `@keeps` call may have written: its storage
      // is kept, so its length stands, but every element is unknown (ADR
      // 0103, step 2).
      Value root = rootOf(h.getBuffer());
      // What the slices in a buffer's elements view was written (#1715):
      // the slices stand, with their lengths, and their contents are
      // unknown. A field buffer that holds no slices is as it was.
      if (h->hasAttr("pia.cells")) {
        Value arr = arrays_.lookup(root);
        auto at = arr ? mlir::dyn_cast<mlir::smt::ArrayType>(arr.getType())
                      : mlir::smt::ArrayType();
        if (at && mlir::isa<mlir::smt::ArrayType>(at.getRangeType()))
          setArray(root, declare(arr.getType(), "", false));
        return true;
      }
      // A lender written through a view of one of its faces: the store or
      // call already forgot exactly what overlaps (ADR 0130).
      if (Value by = h.getOwner()) {
        Value w = rootOf(by);
        if (bytesOf(w) == bytesOf(root) &&
            (faces_.count(w) || faces_.count(root) ||
             facesOfBytes_.count(bytesOf(root))))
          return true;
      }
      if (passedOn(h))
        return true;
      // Every name of such a loan has an op of its own, and what the call
      // handed back holds what its contract says, so no alias changes.
      if (arrays_.count(root)) {
        writeArray(root, declare(arrays_[root].getType(), "", false));
        forgetInner(root);
      }
      return true;
    }
    if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op);
        h && h->hasAttr("pia.unless_ok")) {
      // After a for loop placed on the GPU: every cell of a buffer it
      // writes is unknown unless the run succeeded, `iv` (ADR 0068,
      // section 5).
      Value root = rootOf(h.getBuffer());
      Value old = arrays_.lookup(root);
      Value ok = term(h.getIv());
      if (!old || !ok) {
        havocArray(root);
        return true;
      }
      Value fresh = declare(old.getType(), "", false);
      setArray(root, ite(ok, old, fresh));
      return true;
    }
    if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op)) {
      // The cells of a spread's buffer that other iterations own take
      // unknown values (ADR 0060): forall c, if the iteration owns c,
      // the new contents at c are the old. In a body it is a collective, at
      // which every iteration waits: accesses before it race with none after
      // it, and its results are no iteration's own, so what follows is not
      // explained with a copy of the iteration (raceWitness).
      using P = mlir::smt::BVCmpPredicate;
      accesses_.clear();
      if (Value v = term(h.getIv()))
        spreadStart_.erase(v);
      Value root = rootOf(h.getBuffer());
      Value old = arrays_.lookup(root), len = lengths_.lookup(root);
      Value iv = term(h.getIv());
      std::optional<Shares> shares = sharesOf(h);
      if (!old || !len || !iv || !shares) {
        havocArray(root); // every cell unknown: sound, and stronger
        return true;
      }
      shares->nameTile(*this, iv);
      auto at = mlir::cast<mlir::smt::ArrayType>(old.getType());
      Value fresh = declare(at, "", false);
      Value keep = forallIndex([&](Value c) {
        Value in = andOf(cmp(P::sge, c, bv(0)), cmp(P::slt, c, len));
        // A cell outside the view written is no iteration's through it.
        Value own = shares->owns(*this, c, iv);
        if (Value inView = shares->inView(*this, c))
          own = orOf(notOf(inView), own);
        return implies(
            andOf(in, own),
            eq(create<mlir::smt::ArraySelectOp>(at.getRangeType(), fresh, c),
               create<mlir::smt::ArraySelectOp>(at.getRangeType(), old, c)));
      });
      Operation *made = assume(keep);
      if (shares->tiled())
        definitions_.emplace_back(fresh, made);
      if (shares->whole())
        derived_[fresh] = {old, Value(), shares->owner, iv};
      setArray(root, fresh);
      return true;
    }
    if (auto a = mlir::dyn_cast<contract::AssertOp>(op)) {
      // A contract lemma's assertion says whose precondition it checks.
      auto claim = fn_->getAttrOfType<mlir::StringAttr>("pia.assert_claim");
      // A spread's ownership goal names its own claim (ADR 0060).
      if (auto own = a->getAttrOfType<mlir::StringAttr>("pia.claim"))
        claim = own;
      recordAccess(a);
      goal(ObligationKind::assert_, op,
           claim ? claim.getValue().str() : "the assertion holds",
           term(a.getPredicate()), false);
      return true;
    }
    if (auto o = mlir::dyn_cast<contract::ObligationOp>(op)) {
      // A cost bound's goal names its own claim (ADR 0062).
      auto claim = o->getAttrOfType<mlir::StringAttr>("pia.claim");
      goal(o.getKind(), op,
           claim ? claim.getValue().str() : "the obligation holds",
           term(o.getGoal()), false);
      return true;
    }
    // A measure is checked by the loop or the recursive call it belongs to.
    if (mlir::isa<contract::DecreasesOp>(op)) return true;
    // Inside an iteration, the invariant is assumed. The loop proves it on
    // entry and after each iteration.
    if (auto inv = mlir::dyn_cast<contract::InvariantOp>(op)) {
      if (Value p = term(inv.getPredicate()))
        assumeInvariant(inv, p);
      return true;
    }

    if (auto ifOp = mlir::dyn_cast<mlir::scf::IfOp>(op)) return stepIf(ifOp);
    if (auto forOp = mlir::dyn_cast<mlir::scf::ForOp>(op)) return stepFor(forOp);
    if (auto w = mlir::dyn_cast<mlir::scf::WhileOp>(op)) return stepWhile(w);
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
      return stepCall(call);

    // A copy makes dst's elements src's: arrays are values.
    if (auto copy = mlir::dyn_cast<CopyOp>(op)) {
      Value root = rootOf(copy.getDst());
      if (chosen_.contains(root)) {
        refuseChosenWrite(op);
        return true;
      }
      Value src = arrays_.lookup(rootOf(copy.getSrc()));
      // A face's array is indexed by byte, not by element (ADR 0130).
      if (faces_.count(root) || faces_.count(rootOf(copy.getSrc())))
        src = Value();
      if (src && arrays_.count(root)) setArray(root, src);
      else if (arrays_.count(root)) havocArray(root);
      // A buffer of slices copies its elements' lengths with their
      // contents (ADR 0048), or, if they are not known, has any.
      if (src && !holdsSlices(copy.getDst().getType())) {
        // Elements that own no slices bring their slots' states (#1141).
        innerLengths_[root] = heldOf(rootOf(copy.getSrc()));
      } else if (Value inner = innerLengths_.lookup(root)) {
        Value from = innerLengths_.lookup(rootOf(copy.getSrc()));
        innerLengths_[root] =
            src && from ? from : declare(inner.getType(), "", false);
      }
      return true;
    }
    if (auto store = mlir::dyn_cast<StoreOp>(op)) {
      Value idx = term(store.getIndex());
      Value len = lengths_.lookup(store.getBuffer());
      Value root = rootOf(store.getBuffer());
      if (chosen_.contains(root)) {
        refuseChosenWrite(op);
        return true;
      }
      Value arr = arrays_.lookup(root);
      Value at = elementIndex(store.getBuffer(), idx, views_);
      if (!idx || !len || !arr || !at) return true;
      boundsGoal(op, "the index is within bounds",
           andOf(cmp(P::sge, idx, bv(0)), cmp(P::slt, idx, len)),
           indexByIntervals(store.getBuffer(), store.getIndex()),
           {{"index", idx}, {"length", len}});
      // A linear element read as a value leaves its slot, which must have
      // held it; a whole one stored goes where one was moved out (#1227).
      // The first field's store keeps the slot's state.
      if (movesOwner(store) && !boundsShared(op)) {
        Value held = heldOf(root);
        Value cell = create<mlir::smt::ArraySelectOp>(held, at);
        bool fills = store->hasAttr("pia.fills");
        if (fills)
          heldBeforeFill_[op] = cell;
        goal(ObligationKind::emptyslot, op,
             fills ? "the slot it fills was moved out of"
                   : "the element is in its slot",
             fills ? eq(cell, bv(0)) : notOf(eq(cell, bv(0))), false);
        innerLengths_[root] = create<mlir::smt::ArrayStoreOp>(
            held.getType(), held, at, bv(fills ? 1 : 0));
        slotsChanged(root);
      }
      // Replacing an element of a buffer of slices stores the slice's
      // contents and its length (ADR 0048).
      if (mlir::isa<SliceType>(store.getValue().getType())) {
        // An element moved out keeps its contents, which the moved value
        // may still read through, and owns none of them (ADR 0048,
        // section 6).
        if (store->hasAttr("pia.moved_out")) {
          if (Value inner = innerLengths_.lookup(root))
            innerLengths_[root] = create<mlir::smt::ArrayStoreOp>(
                inner.getType(), inner, at, bv(0));
          slotsChanged(root);
          return true;
        }
        Value sv = calleeArray(store.getValue());
        Value slen = heldTo(lengths_.lookup(store.getValue()), store.getValue(),
                            indexRange());
        Value inner = innerLengths_.lookup(root);
        // A box stored into a buffer goes where no box is: the element
        // written over must own nothing (ADR 0048, section 6).
        if (inner && store->hasAttr("pia.fills")) {
          // A slot that was moved out of owns nothing: moving an element
          // out empties its slices, and only a whole element, which
          // must go where one was moved out, fills them again. So where
          // the element's first store keeps its slot's state, that state
          // says this slice is empty (#1141).
          if (Value before = slotBeforeFill(store, at))
            assume(implies(
                eq(before, bv(0)),
                eq(create<mlir::smt::ArraySelectOp>(inner, at), bv(0))));
          goal(ObligationKind::emptyslot, op,
               "the element written over owns nothing",
               eq(create<mlir::smt::ArraySelectOp>(inner, at), bv(0)), false);
        }
        if (sv && slen && inner) {
          setArray(root, create<mlir::smt::ArrayStoreOp>(arr.getType(), arr, at, sv));
          innerLengths_[root] = create<mlir::smt::ArrayStoreOp>(
              inner.getType(), inner, at, slen);
        } else {
          havocArray(root);
        }
        return true;
      }
      // A fixed array stored into a buffer of them: its contents, or, if
      // they are not known, any.
      if (mlir::isa<ArrayType>(store.getValue().getType())) {
        if (Value sv = calleeArray(store.getValue()))
          setArray(root,
                   create<mlir::smt::ArrayStoreOp>(arr.getType(), arr, at, sv));
        else
          havocArray(root);
        return true;
      }
      Value v = term(store.getValue());
      if (auto it = mlir::dyn_cast<IntType>(store.getValue().getType()))
        v = heldTo(v, store.getValue(), it);
      if (v) {
        Value stored =
            create<mlir::smt::ArrayStoreOp>(arr.getType(), arr, at, v);
        derived_[stored] = {arr, at, Value(), Value()};
        // A store to bytes, or through a face, says which bytes it wrote:
        // only what overlaps them is forgotten (ADR 0130).
        Value bytes = root;
        unsigned size = 1;
        if (auto f = faces_.find(root); f != faces_.end()) {
          bytes = f->second.bytes;
          size = f->second.size;
        }
        bool faced = bytes != root || facesOfBytes_.count(root);
        preciseWrite_ = faced;
        setArray(root, stored);
        preciseWrite_ = false;
        if (faced)
          forgetOverlap(bytes, root, at, size);
      }
      return true;
    }

    // Goals raised by value-producing code ops, checked on their operands.
    if (!spec && !insideQuantifier(op)) {
      if (auto m = arithMode(op)) {
        Value a = term(op->getOperand(0)), c = term(op->getOperand(1));
        if (a && c) {
          if (mlir::isa<DivOp, RemOp>(op)) {
            Interval d = valueRange(op->getOperand(1));
            APInt zero(192, 0);
            bool nonzero = zero.slt(d.first) || d.second.slt(zero);
            goal(ObligationKind::nonzero, op, "the divisor is not zero",
                 notOf(eq(c, bv(0))), nonzero);
          }
          if (mlir::isa<ShlOp, ShrOp>(op)) {
            Interval d = valueRange(op->getOperand(1));
            APInt w(192, shiftWidth(op));
            bool inWidth = !d.first.isNegative() && d.second.slt(w);
            goal(ObligationKind::shift, op, shiftClaim(op),
                 andOf(cmp(P::sge, c, bv(0)),
                       cmp(P::slt, c, bv(static_cast<int64_t>(shiftWidth(op))))),
                 inWidth, {{"amount", c}});
          }
          if (*m == OverflowMode::proof && !mlir::isa<RemOp>(op)) {
            Value exact = exactArith(op, a, c);
            auto rt = mlir::cast<IntType>(op->getResult(0).getType());
            goal(ObligationKind::nooverflow, op, overflowClaim(op),
                 inRange(exact, rt), arithByIntervals(op), {{"result", exact}});
          }
        }
      }
      // A rotation's amount is in width, as a shift's is.
      if (mlir::isa<RotlOp, RotrOp>(op)) {
        if (Value c = term(op->getOperand(1))) {
          Interval d = valueRange(op->getOperand(1));
          APInt w(192, shiftWidth(op));
          bool inWidth = !d.first.isNegative() && d.second.slt(w);
          goal(ObligationKind::shift, op, shiftClaim(op),
               andOf(cmp(P::sge, c, bv(0)),
                     cmp(P::slt, c, bv(static_cast<int64_t>(shiftWidth(op))))),
               inWidth, {{"amount", c}});
        }
      }
      if (auto d = mlir::dyn_cast<ExactDivOp>(op)) {
        if (Value c = term(d.getRhs())) {
          auto k = d.getRhs().getDefiningOp<ExactConstantOp>();
          bool constant = k && k.getValue() != "0";
          goal(ObligationKind::nonzero, op, "the divisor is not zero",
               notOf(eq(c, exactConst("0", true))), constant);
        }
      }
      if (auto cv = mlir::dyn_cast<ConvertOp>(op)) {
        if (cv.getOverflow() == OverflowMode::proof && !cv.isWidening())
          if (Value x = term(cv.getInput()))
            goal(ObligationKind::nooverflow, op,
                 cat("the value fits in ", sema::typeName(cv.getType())),
                 inRange(x, cv.getType()), false, {{"value", x}});
      }
      if (auto fi = mlir::dyn_cast<FloatToIntOp>(op)) {
        if (Value x = term(fi.getInput()))
          goal(ObligationKind::nooverflow, op, floatFitsClaim(fi),
               floatFits(x, fi.getInput().getType(), fi.getType()), false, {});
      }
      if (auto ti = mlir::dyn_cast<ToIndexOp>(op)) {
        if (ti.getInput().getType().isSigned() && !ti.getLoopBound())
          if (Value x = term(ti.getInput()))
            goal(ObligationKind::nooverflow, op, "the index is not negative",
                 cmp(P::sge, x, bv(0)), false, {{"index", x}});
      }
      if (auto fi = mlir::dyn_cast<FromIndexOp>(op)) {
        if (!fi.getType().contains(APInt::getMaxValue(64).zext(kBoundWidth)))
          if (Value x = term(fi.getInput()))
            goal(ObligationKind::nooverflow, op,
                 cat("the index fits in ", sema::typeName(fi.getType())),
                 inRange(x, fi.getType()), false, {{"index", x}});
      }
      if (auto ld = mlir::dyn_cast<LoadOp>(op)) {
        Value idx = term(ld.getIndex());
        Value len = lengths_.lookup(ld.getBuffer());
        if (idx && len)
          boundsGoal(op, "the index is within bounds",
               andOf(cmp(P::sge, idx, bv(0)), cmp(P::slt, idx, len)),
               indexByIntervals(ld.getBuffer(), ld.getIndex()),
               {{"index", idx}, {"length", len}});
      }
      // The empty view IRGen leaves in an element moved out of a buffer
      // (`pia.emptied`, ADR 0048 section 6) is within any slice.
      if (auto sl = mlir::dyn_cast<SliceOp>(op);
          sl && !sl->hasAttr("pia.emptied")) {
        Value lo = term(sl.getLo()), hi = term(sl.getHi());
        Value len = lengths_.lookup(sl.getBuffer());
        if (lo && hi && len)
          boundsGoal(op, "the slice is within bounds",
               andOf(andOf(cmp(P::sge, lo, bv(0)), cmp(P::sle, lo, hi)),
                     cmp(P::sle, hi, len)),
               false, {{"start", lo}, {"end", hi}, {"length", len}});
      }
      if (mlir::isa<AbortOp>(op))
        goal(ObligationKind::assert_, op, "'abort' is never reached",
             boolConst(false), false);
    }

    if (auto old = mlir::dyn_cast<contract::OldOp>(op)) {
      // `old xs` of a whole slice, passed to a spec function: the slice's
      // memory on entry, with its length, which a slice keeps.
      if (mlir::isa<SliceType, ArrayType>(old.getType())) {
        Value inner = old.getValue();
        if (inner == rootOf(inner))
          if (Value arr = entryArrays_.lookup(inner)) {
            arrays_[old.getResult()] = arr;
            if (Value len = lengths_.lookup(inner))
              lengths_[old.getResult()] = len;
            // A buffer of slices reads its elements' lengths on entry
            // too, or a load through `old` would find none (#971).
            if (Value lens = entryInner_.lookup(inner))
              innerLengths_[old.getResult()] = lens;
          }
        return true;
      }
      Demand d;
      d.arrays = entryArrays_;
      d.inner = entryInner_;
      d.lengths = lengths_;
      d.envForBlockArgs = true;
      d.before = true;
      if (Value v = demand(old.getValue(), d)) env_[old.getResult()] = v;
      return true;
    }
    if (mlir::isa<contract::ForallOp, contract::ExistsOp>(op)) {
      Demand d;
      d.arrays = arrays_;
      d.lengths = lengths_;
      // `old` inside reads the memory on entry, as it does outside.
      d.oldArrays = entryArrays_;
      d.envOutside = op;
      if (Value v = quantifier(op, d))
        env_[op->getResult(0)] = v;
      else if (auto h = havoc(op->getResult(0).getType()))
        env_[op->getResult(0)] = *h;
      return true;
    }

    // The slice of every iteration's argument to a collective (ADR 0086):
    // a fresh buffer, whose length and own cell IRGen's assumptions give.
    if (auto g = mlir::dyn_cast<ForeignOp>(op); g && g->hasAttr("pia.gather")) {
      Value r = g.getResult(0);
      if (Type sort = sortOf(r.getType())) {
        arrays_[r] = declare(sort, "", false);
        Value len = declare(bvType(), "", false);
        assertTerm(inRange(len, indexRange()));
        lengths_[r] = len;
      }
      return true;
    }

    // Everything else: compute the results from the operands.
    llvm::SmallVector<Value> operands;
    for (Value v : op->getOperands()) operands.push_back(term(v));
    llvm::SmallVector<Value> results;
    if (semantics(op, operands, arrays_, lengths_, views_, results)) {
      for (auto [r, t] : llvm::zip(op->getResults(), results)) env_[r] = t;
      if (auto ld = mlir::dyn_cast<LoadOp>(op))
        if (auto it = mlir::dyn_cast<IntType>(ld.getType()))
          assertTerm(inRange(results[0], it));
      // A payload's integers are in their ranges, and its buffers' lengths
      // are lengths, as they were when the value was built.
      // The field buffers of one buffer of records share its length.
      if (auto pl = mlir::dyn_cast<RecPayloadOp>(op)) {
        unsigned tag = 0;
        if (const RecCtor *c =
                recCtor(pl.getInput().getType(), pl.getCtor(), tag))
          if (c->group.size() == pl.getNumResults())
            for (unsigned a = 0; a < pl.getNumResults(); ++a)
              for (unsigned b = a + 1; b < pl.getNumResults(); ++b)
                if (c->group[a] >= 0 && c->group[a] == c->group[b]) {
                  Value la = lengths_.lookup(pl.getResult(a));
                  Value lb = lengths_.lookup(pl.getResult(b));
                  if (la && lb)
                    assertTerm(eq(la, lb));
                  break;
                }
      }
      if (auto pl = mlir::dyn_cast<RecPayloadOp>(op))
        for (auto [r, t] : llvm::zip(pl.getResults(), results)) {
          if (auto it = mlir::dyn_cast<IntType>(r.getType()))
            assertTerm(inRange(t, it));
          if (Value len = lengths_.lookup(r))
            assertTerm(inRange(len, indexRange()));
        }
      if (auto tg = mlir::dyn_cast<RecTagOp>(op))
        assertTerm(inRange(results[0], tg.getType()));
      if (auto pl = mlir::dyn_cast<RecPayloadOp>(op); pl && recFacts_) {
        RecType ht = pl.getInput().getType();
        Value x = term(pl.getInput());
        for (auto [r, t] : llvm::zip(pl.getResults(), results)) {
          if (auto ct = mlir::dyn_cast<RecType>(r.getType())) {
            if (x && t) recSmaller(t, ct, x, ht, Value());
          } else if (recElement(r.getType()) && x) {
            recHolder_[r] = {x, ht};
          }
        }
      }
      if (auto ld = mlir::dyn_cast<LoadOp>(op); ld && recFacts_)
        if (auto ct = mlir::dyn_cast<RecType>(ld.getType())) {
          Value root = rootOf(ld.getBuffer());
          auto it = recHolder_.find(root);
          Value at = elementIndex(ld.getBuffer(), operands[1], views_);
          Value len = lengths_.lookup(root);
          using P = mlir::smt::BVCmpPredicate;
          if (it != recHolder_.end() && at && len && results[0])
            recSmaller(results[0], ct, it->second.first, it->second.second,
                       andOf(cmp(P::sge, at, bv(0)), cmp(P::slt, at, len)));
        }
      // A buffer put in a value is the array of its handle.
      if (auto mk = mlir::dyn_cast<RecMakeOp>(op))
        for (Value operand : mk.getPayload())
          for (Value arr :
               {arrays_.lookup(operand),
                // Slot states alone (no slices held) stay out of the
                // handle: they are ghost here, and have no handle sort.
                holdsSlices(operand.getType()) ? innerLengths_.lookup(operand)
                                               : Value()})
            if (arr) {
              std::string so = bufSort(arr.getType());
              Value h = recApply(cat(so, ".of"), {arr},
                                 mlir::smt::SortType::get(ctx_, so));
              assertTerm(eq(recApply(cat(so, ".at"), {h}, arr.getType()), arr));
            }
    } else {
      for (Value r : op->getResults())
        if (auto v = havoc(r.getType())) env_[r] = *v;
    }
    return true;
  }

  Value exactArith(Operation *op, Value a, Value c) {
    if (mlir::isa<AddOp>(op)) return bvBin("add", a, c);
    if (mlir::isa<SubOp>(op)) return bvBin("sub", a, c);
    if (mlir::isa<MulOp>(op)) return bvBin("mul", a, c);
    if (mlir::isa<DivOp>(op)) return bvBin("sdiv", a, c);
    if (mlir::isa<BAndOp>(op)) return bvBin("and", a, c);
    if (mlir::isa<BOrOp>(op)) return bvBin("or", a, c);
    if (mlir::isa<BXorOp>(op)) return bvBin("xor", a, c);
    if (mlir::isa<ShlOp>(op)) return bvBin("shl", a, c);
    if (mlir::isa<ShrOp>(op)) return bvBin("ashr", a, c);
    return bvBin("srem", a, c);
  }

  // `clz`, `ctz`, `popcount`, `bswap`, `rotl` and `rotr` on the w storage
  // bits of an unsigned operand, which the encoding holds exactly as a
  // non-negative value below 2^w. Each is written with constant shifts and
  // masks, so no intermediate value needs more than w + 1 bits, and the
  // encoding width is unchanged. A rotation's amount is below w, its goal.
  Value bitSemantics(Operation *op, llvm::ArrayRef<Value> in) {
    if (!mlir::isa<ClzOp, CtzOp, PopcountOp, BSwapOp, RotlOp, RotrOp>(op))
      return {};
    auto t = mlir::cast<IntType>(op->getOperand(0).getType());
    int64_t w = t.getStorageWidth();
    Value x = in[0];
    auto bit = [&](int64_t i) {
      return eq(bvBin("and", bvBin("ashr", x, bv(i)), bv(1)), bv(1));
    };
    // The SWAR count: bits summed in pairs, then nibbles, then bytes, and
    // the bytes folded into the low one. Every partial sum stays below
    // 2^w and no field carries into the next, so the value is exact. A
    // dozen operations, where adding the w bits one by one made a circuit
    // that was costly (and noisy) to bit-blast at 64 bits.
    if (mlir::isa<PopcountOp>(op)) {
      uint64_t all = w == 64 ? ~0ull : (1ull << w) - 1;
      auto mask = [&](uint64_t m) {
        return bv(static_cast<int64_t>(m & all & 0x7fffffffffffffffull));
      };
      Value v = bvBin("sub", x, bvBin("and", bvBin("ashr", x, bv(1)),
                                      mask(0x5555555555555555ull)));
      v = bvBin("add", bvBin("and", v, mask(0x3333333333333333ull)),
                bvBin("and", bvBin("ashr", v, bv(2)),
                      mask(0x3333333333333333ull)));
      v = bvBin("and", bvBin("add", v, bvBin("ashr", v, bv(4))),
                mask(0x0f0f0f0f0f0f0f0full));
      for (int64_t s = 8; s < w; s *= 2)
        v = bvBin("add", v, bvBin("ashr", v, bv(s)));
      return bvBin("and", v, bv(127));
    }
    if (mlir::isa<ClzOp>(op)) {
      Value r = bv(w);
      for (int64_t i = 0; i < w; ++i) r = ite(bit(i), bv(w - 1 - i), r);
      return r;
    }
    if (mlir::isa<CtzOp>(op)) {
      Value r = bv(w);
      for (int64_t i = w - 1; i >= 0; --i) r = ite(bit(i), bv(i), r);
      return r;
    }
    if (mlir::isa<BSwapOp>(op)) {
      int64_t k = w / 8;
      Value r = bv(0);
      for (int64_t i = 0; i < k; ++i) {
        Value byte = bvBin("and", bvBin("ashr", x, bv(8 * i)), bv(255));
        r = bvBin("or", r, bvBin("shl", byte, bv(8 * (k - 1 - i))));
      }
      return r;
    }
    // rotl x n = (x mod 2^(w-n)) * 2^n + x / 2^(w-n), and rotr x n is the
    // same with w - n for n, which also holds for n = 0. With the amount in
    // [0, w], every term stays below 2^w.
    Value n = in[1];
    Value ww = bv(w);
    Value left = mlir::isa<RotlOp>(op) ? n : bvBin("sub", ww, n);
    Value right = bvBin("sub", ww, left);  // w - left
    Value mask = bvBin("sub", bvBin("shl", bv(1), right), bv(1));
    Value r = bvBin("or", bvBin("shl", bvBin("and", x, mask), left),
                    bvBin("ashr", x, right));
    return r;
  }

  // The values `v`'s term can take on every path, or none where that is
  // not known. Code's arithmetic is exact, and a goal keeps its result in
  // its type only on the path that computes it: in `if k = 0 then 0 else
  // f (k - 1)`, the argument is -1 at k = 0. A contract's arithmetic has
  // no goal at all. So a fact asserted on every path must not rest on the
  // type of such a value (#1843), only on this, where valueRange's answer
  // is for the path that computes it.
  std::optional<Interval> everywhere(Value v) {
    auto type = mlir::dyn_cast<IntType>(v.getType());
    if (!type)
      return std::nullopt;
    if (auto o = v.getDefiningOp<contract::OldOp>())
      return everywhere(o.getOperand());
    if (auto c = v.getDefiningOp<ConvertOp>(); c && c.isWidening())
      return everywhere(c.getInput());
    if (auto k = v.getDefiningOp<ConstantOp>()) {
      APInt x = k.getValue().sextOrTrunc(192);
      return Interval{x, x};
    }
    // A callee's body, or this function's own at a call of itself, is read
    // at that call's arguments.
    bool callee = cur_ && cur_->call;
    Operation *def = v.getDefiningOp();
    if (!def) {
      if (callee || (cur_ && cur_->values.count(v)))
        return cur_->values.count(v) && !cur_->computed.contains(v)
                   ? std::optional(rangeOf(type))
                   : std::nullopt;
      auto arg = mlir::cast<mlir::BlockArgument>(v);
      // What a while loop's body gets is what its condition passed on.
      if (auto w =
              mlir::dyn_cast<mlir::scf::WhileOp>(arg.getOwner()->getParentOp());
          w && arg.getOwner() == &w.getAfter().front())
        return everywhere(w.getConditionOp().getArgs()[arg.getArgNumber()]);
      return fn_->isAncestor(arg.getOwner()->getParentOp())
                 ? std::optional(rangeOf(type))
                 : std::nullopt;
    }
    // Kept in their types where they are made.
    if (mlir::isa<LoadOp, ArbitraryOp, RecPayloadOp, RecTagOp>(def))
      return rangeOf(type);
    if (auto from = mlir::dyn_cast<FromIndexOp>(def))
      return everywhereIndex(from.getInput(), type);
    if (callee || !fn_->isAncestor(def))
      return computedRange(v, type);
    if (auto w = mlir::dyn_cast<mlir::scf::WhileOp>(def))
      return everywhere(
          w.getConditionOp()
              .getArgs()[mlir::cast<mlir::OpResult>(v).getResultNumber()]);
    if (mlir::isa<mlir::func::CallOp, mlir::LoopLikeOpInterface, ForeignOp>(
            def))
      return rangeOf(type);
    // A loop's carried value is what the demand binds it to.
    bool known = !cur_ || cur_->computed.empty();
    if (known)
      if (auto it = everywhere_.find(v); it != everywhere_.end())
        return it->second;
    std::optional<Interval> range = computedRange(v, type);
    // What code computes in the function's own block is computed on every
    // path, so its goal holds on every path.
    bool always = !spec_.contains(def) && !isSpecFunction(fn_) &&
                  def->getBlock() == &fn_.getBody().front();
    if (always && !(range && within(*range, type)))
      range = rangeOf(type);
    if (known)
      everywhere_[v] = range;
    return range;
  }
  llvm::DenseMap<Value, std::optional<Interval>> everywhere_;

  // `everywhere` for an index read as a `type`.
  std::optional<Interval> everywhereIndex(Value index, IntType type) {
    if (auto t = index.getDefiningOp<ToIndexOp>())
      return everywhere(t.getInput());
    if (auto l = index.getDefiningOp<LenOp>())
      return maybeOutside(l.getBuffer()) ? std::nullopt
                                         : std::optional(rangeOf(type));
    auto arg = mlir::dyn_cast<mlir::BlockArgument>(index);
    auto loop =
        arg ? mlir::dyn_cast<mlir::scf::ForOp>(arg.getOwner()->getParentOp())
            : nullptr;
    // An arbitrary iteration's index is a constant of its own, which only
    // the loop's path bounds: some value of its type satisfies what is said
    // of it on every other path. `at` says which other values it takes.
    if (!loop || arg != loop.getInductionVar() || !fn_->isAncestor(loop) ||
        (cur_ && cur_->computed.contains(index)))
      return std::nullopt;
    for (Value bound : {loop.getLowerBound(), loop.getUpperBound()}) {
      APInt c;
      if (auto t = bound.getDefiningOp<ToIndexOp>()) {
        if (!within(rangeOf(mlir::cast<IntType>(t.getInput().getType())), type))
          return std::nullopt;
      } else if (!bound.getDefiningOp<LenOp>() &&
                 !(mlir::matchPattern(bound, mlir::m_ConstantInt(&c)) &&
                   within({c.sextOrTrunc(192), c.sextOrTrunc(192)}, type))) {
        return std::nullopt;
      }
    }
    return rangeOf(type);
  }

  // Whether an index a loop starts, ends or steps by may be outside the
  // type it is computed in on some path.
  bool maybeOutsideIndex(Value index) {
    if (auto t = index.getDefiningOp<ToIndexOp>())
      return maybeOutside(t.getInput());
    if (auto l = index.getDefiningOp<LenOp>())
      return maybeOutside(l.getBuffer());
    return !index.getDefiningOp<mlir::arith::ConstantIndexOp>();
  }

  // `everywhere` for an op's result, from its operands' alone.
  std::optional<Interval> computedRange(Value v, IntType type) {
    Operation *op = v.getDefiningOp();
    // Either arm's value, on any path.
    if (auto ifOp = mlir::dyn_cast<mlir::scf::IfOp>(op)) {
      std::optional<Interval> either;
      for (mlir::Region *arm : {&ifOp.getThenRegion(), &ifOp.getElseRegion()}) {
        if (arm->empty())
          return std::nullopt;
        for (auto [result, yielded] :
             llvm::zip(ifOp.getResults(),
                       arm->front().getTerminator()->getOperands())) {
          if (result != v)
            continue;
          std::optional<Interval> one = everywhere(yielded);
          if (!one)
            return std::nullopt;
          if (!either)
            either = one;
          else
            either = Interval{
                one->first.slt(either->first) ? one->first : either->first,
                one->second.sgt(either->second) ? one->second : either->second};
        }
      }
      return either;
    }
    // A conversion that neither wraps nor saturates is its operand, exact.
    if (auto c = mlir::dyn_cast<ConvertOp>(op))
      return c.getOverflow() == OverflowMode::wrap ||
                     c.getOverflow() == OverflowMode::saturate
                 ? std::optional(rangeOf(type))
                 : everywhere(c.getInput());
    auto mode = arithMode(op);
    if (!mode)
      return std::nullopt;
    if ((*mode == OverflowMode::wrap || *mode == OverflowMode::saturate) &&
        !op->hasAttr("pia.exact"))
      return rangeOf(type);
    std::optional<Interval> a = everywhere(op->getOperand(0));
    std::optional<Interval> c = everywhere(op->getOperand(1));
    // `x & 0xFF` lies in 0 .. 255 whatever x is.
    if (mlir::isa<BAndOp>(op)) {
      std::optional<Interval> masked;
      for (const std::optional<Interval> &m : {a, c})
        if (m && !m->first.isNegative() &&
            (!masked || m->second.slt(masked->second)))
          masked = Interval{APInt(192, 0), m->second};
      if (masked)
        return masked;
    }
    if (!a || !c)
      return std::nullopt;
    if (mlir::isa<DivOp, RemOp>(op) &&
        (a->first.isNegative() || !c->first.isStrictlyPositive()))
      return std::nullopt;
    if (mlir::isa<RemOp>(op))
      return Interval{APInt(192, 0), c->second - 1};
    if (mlir::isa<ShlOp, ShrOp>(op) &&
        (c->first.isNegative() || c->second.sge(APInt(192, shiftWidth(op)))))
      return std::nullopt;
    std::optional<Interval> range = exactRange(op, *a, *c);
    // A result the encoding cannot hold wraps in it.
    if (!range || range->first.getSignificantBits() > width_ ||
        range->second.getSignificantBits() > width_)
      return std::nullopt;
    return range;
  }

  // Whether `v` may hold a value outside its type on some path.
  bool maybeOutside(Value v) {
    if (auto type = mlir::dyn_cast<IntType>(v.getType())) {
      std::optional<Interval> range = everywhere(v);
      return !range || !within(*range, type);
    }
    while (auto o = v.getDefiningOp<contract::OldOp>())
      v = o.getOperand();
    bool callee = cur_ && cur_->call;
    if (callee && cur_->computed.contains(v))
      return true;
    auto slice = v.getDefiningOp<SliceOp>();
    if (!slice)
      return false;
    return callee || !fn_->isAncestor(slice) || spec_.contains(slice) ||
           isSpecFunction(fn_) || slice->getBlock() != &fn_.getBody().front();
  }

  // Where `v` is in its type because code computed it: the path being
  // walked, on which its goals keep it there, or none for a value no goal
  // speaks of. The path is a better condition for a fact that needs the
  // type than the type itself: every goal on the path has it at hand, where
  // `0 <= k - 1` would have to be worked out. A parameter of a callee read
  // at a call of code's has the call's path.
  Value typedOn(Value v) {
    while (auto c = v.getDefiningOp<ConvertOp>()) {
      if (!c.isWidening())
        break;
      v = c.getInput();
    }
    if (cur_)
      return cur_->onPath.contains(v) ? cur_->path : Value();
    Operation *def = v.getDefiningOp();
    if (def && (spec_.contains(def) || !fn_->isAncestor(def) ||
                mlir::isa<contract::OldOp>(def)))
      return Value();
    return pathCondition();
  }

  // `t`, the term of `v`, where it is in `type`, and the type's least value
  // where it is not: what memory or a record holds on the path that
  // computes `v`, and on every other path a value it may hold. A load
  // assumes its element's type everywhere (#1843).
  Value heldTo(Value t, Value v, IntType type) {
    if (!t || !maybeOutside(v))
      return t;
    Value path = typedOn(v);
    return ite(path ? path : inRange(t, type), t, bv(type.getLo()));
  }

  // Bit-blasting a division is slow: Z3 cannot show `a mod b < b` for
  // 68-bit values within its timeout, nor `(a / b) * b + a mod b = a` for
  // 32-bit ones. So the facts of truncating division are stated beside the
  // term, when the divisor is not zero: the quotient and the remainder
  // rebuild the dividend, the remainder has the dividend's sign and is
  // smaller than the divisor in magnitude, and, for non-negative operands,
  // the quotient and remainder lie in [0, a]. Each holds of the encoding,
  // which is wide enough that none of these terms overflows. Inside a
  // quantifier the operands may be bound variables, which a top-level fact
  // cannot mention, so none is stated there.
  //
  // An operand's type bounds it only where the operand is computed: at
  // k = 0 the `k - 1` of a branch not taken is -1, though a u8. These facts
  // are asserted on every path, so what they say of an operand that may be
  // outside its type is said only where it is inside (#1843). The identity
  // holds of every value.
  void divisionLemma(Operation *op, Value a, Value c, Value r) {
    using P = mlir::smt::BVCmpPredicate;
    if (quantifierDepth_ > 0 || !mlir::isa<DivOp, RemOp>(op)) return;
    bool nonNegative = true;
    for (Value operand : op->getOperands()) {
      auto t = mlir::dyn_cast<IntType>(operand.getType());
      if (!t) return;
      nonNegative = nonNegative && !t.getLo().isNegative();
    }
    Value zero = bv(0);
    Value q = mlir::isa<DivOp>(op) ? r : bvBin("sdiv", a, c);
    Value m = mlir::isa<RemOp>(op) ? r : bvBin("srem", a, c);
    Value facts = eq(bvBin("add", bvBin("mul", q, c), m), a);
    std::optional<Interval> rangeA = everywhere(op->getOperand(0));
    std::optional<Interval> rangeC = everywhere(op->getOperand(1));
    if (nonNegative) {
      Value range = andOf(cmp(P::sge, r, zero), cmp(P::sle, r, a));
      if (mlir::isa<RemOp>(op))
        range = andOf(range, cmp(P::slt, r, c));
      Value inside, path;
      if (!rangeA || rangeA->first.isNegative()) {
        path = typedOn(op->getOperand(0));
        if (!path)
          inside = cmp(P::sge, a, zero);
      }
      if (!rangeC || rangeC->first.isNegative()) {
        if (Value p = typedOn(op->getOperand(1))) {
          path = p;
        } else {
          Value positive = cmp(P::sgt, c, zero);
          inside = inside ? andOf(inside, positive) : positive;
        }
      }
      if (path)
        inside = inside ? andOf(path, inside) : path;
      facts = andOf(facts, inside ? implies(inside, range) : range);
    } else if (mlir::isa<DivOp>(op)) {
      // The quotient rounds towards zero, so it lies between zero and the
      // dividend, or its negation: equal to it when the divisor is 1 or
      // -1, and strictly inside when it is larger. That decides whether
      // a quotient fits its type without bit-blasting the divider.
      Value negA = bvBin("sub", zero, a);
      Value one = bv(1), minusOne = bv(-1);
      auto between = [&](Value lo, Value hi) {
        return andOf(cmp(P::sle, lo, q), cmp(P::sle, q, hi));
      };
      auto inside = [&](Value lo, Value hi) {
        return andOf(cmp(P::slt, lo, q), cmp(P::slt, q, hi));
      };
      Value posA = cmp(P::sge, a, zero), negAq = cmp(P::sle, a, zero);
      Value posC = cmp(P::sgt, c, zero), negC = cmp(P::slt, c, zero);
      facts = andOf(facts, implies(andOf(posA, posC), between(zero, a)));
      facts = andOf(facts, implies(andOf(negAq, posC), between(a, zero)));
      facts = andOf(facts, implies(andOf(posA, negC), between(negA, zero)));
      facts = andOf(facts, implies(andOf(negAq, negC), between(zero, negA)));
      facts = andOf(facts, implies(eq(c, one), eq(q, a)));
      facts = andOf(facts, implies(eq(c, minusOne), eq(q, negA)));
      Value wide = andOf(notOf(eq(c, one)), notOf(eq(c, minusOne)));
      facts = andOf(facts, implies(andOf(wide, cmp(P::sgt, a, zero)), inside(negA, a)));
      facts = andOf(facts, implies(andOf(wide, cmp(P::slt, a, zero)), inside(a, negA)));
    } else if (mlir::isa<RemOp>(op)) {
      // |m| < |c|, as two linear cases rather than with ite, which is
      // the shape contracts state it in.
      Value negC = bvBin("sub", zero, c);
      facts = andOf(facts, implies(cmp(P::sgt, c, zero),
                                   andOf(cmp(P::slt, negC, m), cmp(P::slt, m, c))));
      facts = andOf(facts, implies(cmp(P::slt, c, zero),
                                   andOf(cmp(P::slt, c, m), cmp(P::slt, m, negC))));
      facts = andOf(facts, implies(cmp(P::sge, a, zero), cmp(P::sge, m, zero)));
      facts = andOf(facts, implies(cmp(P::sle, a, zero), cmp(P::sle, m, zero)));
    }
    Value given = notOf(eq(c, zero));
    // The least value has no negation, which the signed facts use. No type
    // reaches it, but a value outside its type may.
    if (!nonNegative) {
      Value least = bv(APInt::getSignedMinValue(width_).sextOrTrunc(192));
      if (!rangeA)
        given = andOf(given, notOf(eq(a, least)));
      if (!rangeC)
        given = andOf(given, notOf(eq(c, least)));
    }
    assertTerm(implies(given, facts));
  }

  // Whether `t` holds every value of its bits: [0, 2^k - 1] or
  // [-2^(k-1), 2^(k-1) - 1].
  static bool wholeWidth(IntType t) {
    APInt lo = bound(t.getLo(), 192), hi = bound(t.getHi(), 192);
    APInt size = hi - lo + 1;
    if (!size.isPowerOf2())
      return false;
    return lo.isZero() || lo == -(size.ashr(1));
  }

  // The values a cost counter's add (IRGen marks it `pia.cost_add`) can
  // take: the sum of its operands' type bounds. None for any other op:
  // code's own saturating arithmetic keeps both tests, which the solver
  // searches faster beside the code they guard (Inflate took 1.6 times the
  // cost without them).
  static std::optional<std::pair<APInt, APInt>> sumRange(Operation *op) {
    if (!mlir::isa<AddOp>(op) || op->getNumOperands() != 2 ||
        !op->hasAttr("pia.cost_add"))
      return std::nullopt;
    auto a = mlir::dyn_cast<IntType>(op->getOperand(0).getType());
    auto b = mlir::dyn_cast<IntType>(op->getOperand(1).getType());
    if (!a || !b)
      return std::nullopt;
    return std::make_pair(bound(a.getLo(), 192) + bound(b.getLo(), 192),
                          bound(a.getHi(), 192) + bound(b.getHi(), 192));
  }

  // `x` reduced into `t` by the overflow mode. `range`, when given, is
  // what x can be: a side of `t` it cannot pass gets no test. A cost counter's
  // saturating add of two usize values cannot go below 0, and each test it does
  // not need is one more case for the solver to split on in every cost goal
  // (#1441).
  Value applyMode(Value x, IntType t, OverflowMode mode,
                  std::optional<std::pair<APInt, APInt>> range = std::nullopt) {
    using P = mlir::smt::BVCmpPredicate;
    switch (mode) {
      case OverflowMode::proof:
      case OverflowMode::trap:
        return x;
      case OverflowMode::saturate: {
        Value lo = bv(t.getLo()), hi = bv(t.getHi());
        bool below = true, above = true;
        if (range) {
          below = range->first.slt(bound(t.getLo(), 192));
          above = range->second.sgt(bound(t.getHi(), 192));
        }
        // Built in the order it always was when both tests stay, so that
        // every other query is the same term for term.
        if (below && above)
          return ite(cmp(P::slt, x, lo), lo, ite(cmp(P::sgt, x, hi), hi, x));
        if (above)
          return ite(cmp(P::sgt, x, hi), hi, x);
        if (below)
          return ite(cmp(P::slt, x, lo), lo, x);
        return x;
      }
      case OverflowMode::wrap: {
        APInt size = bound(t.getHi(), 192) - bound(t.getLo(), 192) + 1;
        Value lo = bv(t.getLo());
        return bvBin("add", lo, bvBin("smod", bvBin("sub", x, lo), bv(size)));
      }
    }
    return x;
  }

  // Where element `i` of `buffer` lives in its root buffer: `i` itself, or
  // the slice's offset plus `i`. Null when a slice's offset is unknown.
  // A view of a face (ADR 0130) has its byte offset in `views` and its
  // elements `size` bytes apart there.
  Value elementIndex(Value buffer, Value i, llvm::DenseMap<Value, Value> &views) {
    if (!i) return Value();
    bool faced = faceKey(buffer) != Value() ||
                 (cur_ && cur_->faced.count(buffer)) ||
                 walkFaced_.count(buffer);
    if (!faced && !buffer.getDefiningOp<SliceOp>())
      return i;
    Value off = views.lookup(buffer);
    if (!off) off = views_.lookup(buffer);
    if (!off) return Value();
    unsigned k = strideOf(buffer);
    return bvBin("add", off, k == 1 ? i : bvBin("mul", i, bv(k)));
  }

  // `forall i. 0 <= i < len ==> f(i)`.
  Value forallIndex(llvm::function_ref<Value(Value)> body) {
    auto build = [&](OpBuilder &ob, Location, mlir::ValueRange vars) -> Value {
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
      return body(vars[0]);
    };
    auto q = create<mlir::smt::ForallOp>(mlir::TypeRange{bvType()}, build);
    markOrigin(q, kFromData);
    return q.getResult();
  }

  // A write through a buffer that an `if` or `match` chose: the verifier
  // does not know which buffer it reaches, so it is a goal that fails.
  void refuseChosenWrite(Operation *op) {
    goal(ObligationKind::assert_, op,
         "the write reaches a known buffer (writing through a slice chosen "
         "by an 'if' or 'match' is not supported yet; write before choosing)",
         boolConst(false), false);
  }

  // A fresh array that holds a slice's elements, read from `root` at
  // `off`: what a callee sees as its parameter.
  // Whether a term is the bit-vector constant 0.
  static bool isZeroBV(Value v) {
    auto c = v ? v.getDefiningOp<mlir::smt::BVConstantOp>() : nullptr;
    return c && c.getValue().getValue().isZero();
  }

  // Whether two terms are the same expression: the same value, or the
  // same op with the same attributes over operands that are the same.
  // Declarations are never the same, since each is a fresh constant.
  static bool sameTerm(Value a, Value b, unsigned depth = 8) {
    if (a == b)
      return true;
    if (!a || !b || depth == 0)
      return false;
    Operation *x = a.getDefiningOp(), *y = b.getDefiningOp();
    if (!x || !y || x->getName() != y->getName() ||
        x->getAttrDictionary() != y->getAttrDictionary() ||
        x->getNumOperands() != y->getNumOperands() || x->getNumRegions() != 0 ||
        y->getNumRegions() != 0 || mlir::isa<mlir::smt::DeclareFunOp>(x))
      return false;
    if (mlir::cast<mlir::OpResult>(a).getResultNumber() !=
        mlir::cast<mlir::OpResult>(b).getResultNumber())
      return false;
    for (auto [p, q] : llvm::zip(x->getOperands(), y->getOperands()))
      if (!sameTerm(p, q, depth - 1))
        return false;
    return true;
  }

  // Whether two terms are constants that differ.
  static bool distinctConstants(Value a, Value b) {
    auto x = a.getDefiningOp<mlir::smt::BVConstantOp>();
    auto y = b.getDefiningOp<mlir::smt::BVConstantOp>();
    return x && y && x.getValue().getValue() != y.getValue().getValue();
  }

  // Whether `inner` is `outer` or nested in it, so a value `outer` defined
  // earlier may be used at the end of `inner`.
  static bool encloses(mlir::Block *outer, mlir::Block *inner) {
    for (mlir::Block *b = inner; b;) {
      if (b == outer)
        return true;
      Operation *parent = b->getParentOp();
      b = parent ? parent->getBlock() : nullptr;
    }
    return false;
  }

  // A view array made in a block, for the slice of `root` at `off` of
  // `len` elements.
  struct View {
    mlir::Block *block;
    Value root, off, len, array;
    Operation *call; // the call it was made for, if any
    bool spec;       // made for a contract or a spec function
    unsigned stride; // a face's element size (ADR 0130), else 1
  };
  std::vector<View> viewArrays_;
  // The call whose arguments are being made, and whether it is in a
  // contract or calls a spec function.
  Operation *viewCall_ = nullptr;
  bool viewSpec_ = false;

  Value viewArray(Value root, Value off, Value len, bool reuse = false,
                  unsigned stride = 1) {
    using P = mlir::smt::BVCmpPredicate;
    // A view from 0 reads what its root does at each index below its
    // length, and nothing else is read through it: it is the root. So
    // `xs.[0 .. n]`, as an array is passed where a slice is wanted, is
    // the same term in code and in a contract, and needs no fact, which a
    // quantifier could not hold.
    if (isZeroBV(off) && stride == 1)
      return root;
    // A spec function applied to a view, `sum_r (w.[k .. k + n]) n` in a
    // contract, and a call passed the same view share one array, as do a
    // call's own precondition and postcondition, so a kernel's ensures
    // about the slice it was passed is about the caller's slice too: two
    // fresh arrays equal only element by element give a spec function two
    // unrelated values. Two calls in code never share one: that made some
    // code goals far costlier (Pia.Image.Gif.Encode's frame loop, +45%).
    mlir::Block *block = b_.getInsertionBlock();
    bool spec = reuse || viewSpec_;
    for (const View &m : viewArrays_)
      if ((spec || m.spec || (viewCall_ && m.call == viewCall_)) &&
          encloses(m.block, block) && sameTerm(m.root, root) &&
          sameTerm(m.off, off) && sameTerm(m.len, len) && m.stride == stride)
        return m.array;
    Value v = declare(root.getType(), "", false);
    Type elem = mlir::cast<mlir::smt::ArrayType>(root.getType()).getRangeType();
    assertTerm(forallIndex([&](Value i) {
      Value inside = andOf(cmp(P::sge, i, bv(0)), cmp(P::slt, i, len));
      Value same =
          eq(create<mlir::smt::ArraySelectOp>(elem, v, i),
             create<mlir::smt::ArraySelectOp>(
                 elem, root,
                 bvBin("add", off,
                       stride == 1 ? i : bvBin("mul", i, bv(stride)))));
      return implies(inside, same);
    }));
    // Two slices of one buffer with equal ends are one value, however the
    // ends are written, so a spec function that is not unfolded gives them
    // one result (#1742). Their arrays agree below their length, which
    // extensionality needs of every index. They are said to be equal here,
    // rather than each to its root past its length: a contract may equate
    // slices of two buffers, which says nothing of what lies beyond them.
    for (const View &m : viewArrays_)
      if ((spec || m.spec || (viewCall_ && m.call == viewCall_)) &&
          encloses(m.block, block) && sameTerm(m.root, root) &&
          m.stride == stride && !distinctConstants(m.off, off) &&
          !distinctConstants(m.len, len))
        assertTerm(
            implies(andOf(eq(m.off, off), eq(m.len, len)), eq(m.array, v)));
    viewArrays_.push_back({block, root, off, len, v, viewCall_, spec, stride});
    return v;
  }

  // The root after a call wrote the slice [off, off + len) of it: fresh,
  // and equal to `root` everywhere else.
  Value writtenThrough(Value root, Value off, Value len) {
    using P = mlir::smt::BVCmpPredicate;
    Value r = declare(root.getType(), "", false);
    Type elem = mlir::cast<mlir::smt::ArrayType>(root.getType()).getRangeType();
    Value end = bvBin("add", off, len);
    assertTerm(forallIndex([&](Value j) {
      Value outside = orOf(cmp(P::slt, j, off), cmp(P::sge, j, end));
      Value same = eq(create<mlir::smt::ArraySelectOp>(elem, r, j),
                      create<mlir::smt::ArraySelectOp>(elem, root, j));
      return implies(outside, same);
    }));
    return r;
  }

  // A lambda wrote the slice `buffer` in place, and its closure's field,
  // the slice `now`, says what it holds after the call (#1735): the
  // elements and the length of `now`, with the rest of the storage
  // `buffer` views as it was.
  void writtenByLambda(Value buffer, Value now) {
    Value root = rootOf(buffer), from = rootOf(now);
    if (!arrays_.count(root))
      return;
    Value off = views_.lookup(buffer), len = lengths_.lookup(buffer);
    Value arr = from == now ? arrays_.lookup(from) : Value();
    if (arr && arr.getType() != arrays_[root].getType())
      arr = Value();
    if (Value held = lengths_.lookup(now); held && len)
      assume(eq(held, len));
    bool faced = faces_.count(root) || facesOfBytes_.count(root);
    if (faced || (buffer != root && !(off && len))) {
      havocArray(root);
      return;
    }
    Value inner = arr ? innerLengths_.lookup(from) : Value();
    if (buffer == root) {
      havocArray(root);
      if (arr)
        setArray(root, arr);
      if (inner && innerLengths_.count(root))
        innerLengths_[root] = inner;
      return;
    }
    Value after = writtenThrough(arrays_[root], off, len);
    if (arr) {
      using P = mlir::smt::BVCmpPredicate;
      Type elem =
          mlir::cast<mlir::smt::ArrayType>(arr.getType()).getRangeType();
      assume(forallIndex([&](Value j) {
        Value in = andOf(cmp(P::sge, j, bv(0)), cmp(P::slt, j, len));
        return implies(in, eq(create<mlir::smt::ArraySelectOp>(
                                  elem, after, bvBin("add", off, j)),
                              create<mlir::smt::ArraySelectOp>(elem, arr, j)));
      }));
    }
    setArray(root, after);
    if (innerLengths_.count(root))
      innerLengths_[root] = declare(innerLengths_[root].getType(), "", false);
  }

  // The value semantics shared by the forward walk and demand encoding.
  // Returns false for ops it does not model.
  // f32 and f64 (M11) before ADR 0038's encoding: a float is its bit
  // pattern, so a literal is exact and negation, which flips the sign bit,
  // is too. IEEE equality and order are exact on the bits (floatOrder).
  // Arithmetic and the conversion from an integer are uninterpreted
  // functions of the bits: the same operands give the same result, as IEEE
  // 754 promises, and nothing else is known, so a goal that needs their
  // values fails rather than being proved wrongly. `to_bits` and
  // `from_bits` are the bits themselves.
  Value floatSemantics(Operation *op, llvm::ArrayRef<Value> in) {
    Value r = floatBits(op, in);
    if (r && mlir::isa<mlir::smt::BitVectorType>(r.getType()))
      floatFacts(op, in, r);
    return r;
  }

  Value floatBits(Operation *op, llvm::ArrayRef<Value> in) {
    bool device = deviceOp(op);
    auto name = [device](Type t, llvm::StringRef what) {
      return ((t.isF32() ? "f32." : "f64.") +
              llvm::Twine(device ? "gpu." : "") + what)
          .str();
    };
    if (auto c = mlir::dyn_cast<mlir::arith::ConstantOp>(op)) {
      auto f = mlir::dyn_cast<mlir::FloatAttr>(c.getValue());
      if (!f)
        return Value();
      return bvConst(f.getValue().bitcastToAPInt());
    }
    if (mlir::isa<mlir::arith::NegFOp>(op)) {
      unsigned w = op->getResult(0).getType().getIntOrFloatBitWidth();
      Type t = mlir::smt::BitVectorType::get(ctx_, w);
      // The device may flush a subnormal as it negates it.
      if (device)
        return apply(name(op->getResult(0).getType(), "neg"), {in[0]},
                     sortOf(op->getResult(0).getType()));
      Value sign = bvConst(APInt::getSignMask(w));
      return create<mlir::smt::BVXOrOp>(t, in[0], sign);
    }
    if (mlir::isa<mlir::arith::AddFOp, mlir::arith::SubFOp, mlir::arith::MulFOp,
                  mlir::arith::DivFOp>(op)) {
      Type t = op->getResult(0).getType();
      llvm::StringRef what = mlir::isa<mlir::arith::AddFOp>(op)   ? "add"
                             : mlir::isa<mlir::arith::SubFOp>(op) ? "sub"
                             : mlir::isa<mlir::arith::MulFOp>(op) ? "mul"
                                                                  : "div";
      // Under `@fp(reassoc)` or `@fp(contract)` (ADR 0012) codegen may
      // reorder this operation with its neighbours or fuse it into an FMA,
      // so the same operands need not give the same bits as the strict
      // operation a contract names: the result is any value of its type
      // until ADR 0038's error encoding bounds it.
      if (licensed(op))
        return declare(sortOf(t), "", false);
      return apply(name(t, what), {in[0], in[1]}, sortOf(t));
    }
    if (auto c = mlir::dyn_cast<mlir::arith::CmpFOp>(op)) {
      using P = mlir::arith::CmpFPredicate;
      using B = mlir::smt::BVCmpPredicate;
      if (device)
        return deviceOrder(c.getPredicate(), in[0], in[1]);
      switch (c.getPredicate()) {
      case P::OEQ:
        return floatOrder(std::nullopt, in[0], in[1]);
      case P::UNE:
        return notOf(floatOrder(std::nullopt, in[0], in[1]));
      case P::OLT:
        return floatOrder(B::slt, in[0], in[1]);
      case P::OLE:
        return floatOrder(B::sle, in[0], in[1]);
      case P::OGT:
        return floatOrder(B::slt, in[1], in[0]);
      case P::OGE:
        return floatOrder(B::sle, in[1], in[0]);
      default:
        return Value();
      }
    }
    // Widening is exact and narrowing rounds, but neither is modelled yet.
    if (mlir::isa<mlir::arith::ExtFOp, mlir::arith::TruncFOp>(op)) {
      Type t = op->getResult(0).getType();
      return apply(name(t, t.isF32() ? "of_f64" : "of_f32"), {in[0]},
                   sortOf(t));
    }
    if (mlir::isa<IntToFloatOp>(op)) {
      Type t = op->getResult(0).getType();
      return apply(name(t, "of_int"), {in[0]}, sortOf(t));
    }
    // The truncation is one function of the float, whatever the target;
    // its goal proved it lies in the target's range, which is assumed here
    // by reading any other value as the range's low end.
    if (auto c = mlir::dyn_cast<FloatToIntOp>(op)) {
      Type ft = c.getInput().getType();
      Value r = apply(name(ft, "trunc"), {in[0]}, bvType());
      return ite(inRange(r, c.getType()), r, bv(c.getType().getLo()));
    }
    // An unsigned integer of the float's width, held at the encoding's.
    if (mlir::isa<ToBitsOp>(op)) {
      unsigned w = op->getOperand(0).getType().getIntOrFloatBitWidth();
      Value zeros = bvConst(APInt(width_ - w, 0));
      return create<mlir::smt::ConcatOp>(zeros, in[0]);
    }
    if (mlir::isa<FromBitsOp>(op)) {
      unsigned w = op->getResult(0).getType().getIntOrFloatBitWidth();
      return create<mlir::smt::ExtractOp>(
          mlir::smt::BitVectorType::get(ctx_, w), 0u, in[0]);
    }
    return Value();
  }

  // IEEE 754 order on bits. A NaN, whose exponent is all ones and whose
  // fraction is not zero, is unordered. Every other float has a key, its
  // magnitude with the sign of the float, and the floats are ordered as
  // their keys are as signed integers: -0.0 and 0.0 both have key 0, and
  // the infinities are the keys past the largest finite magnitude. With
  // `p` empty, IEEE equality.
  Value floatOrder(std::optional<mlir::smt::BVCmpPredicate> p, Value a,
                   Value c) {
    unsigned w = mlir::cast<mlir::smt::BitVectorType>(a.getType()).getWidth();
    Value ordered = andOf(notOf(floatNaN(a, w)), notOf(floatNaN(c, w)));
    Value ka = floatKey(a, w), kc = floatKey(c, w);
    Value keys = p ? cmp(*p, ka, kc) : eq(ka, kc);
    // On finite floats, IEEE order is the order of their real values.
    if (floatReals_) {
      using B = mlir::smt::BVCmpPredicate;
      Value ra = floatToReal(a, w), rc = floatToReal(c, w);
      Value reals = !p             ? eq(ra, rc)
                    : *p == B::slt ? realLt(ra, rc)
                                   : realLe(ra, rc);
      define(implies(andOf(floatFinite(a, w), floatFinite(c, w)),
                     eq(keys, reals)));
    }
    return andOf(ordered, keys);
  }

  // A comparison that may run on the GPU, which may read a subnormal
  // operand as zero: a function of the bits that agrees with the order of
  // the real values wherever they are at least two smallest normals
  // apart, and is not known closer than that.
  Value deviceOrder(mlir::arith::CmpFPredicate pred, Value a, Value c) {
    using P = mlir::arith::CmpFPredicate;
    unsigned w = mlir::cast<mlir::smt::BitVectorType>(a.getType()).getWidth();
    const char *what;
    switch (pred) {
    case P::OEQ:
      what = "eq";
      break;
    case P::UNE:
      return notOf(deviceOrder(P::OEQ, a, c));
    case P::OLT:
      what = "lt";
      break;
    case P::OLE:
      what = "le";
      break;
    case P::OGT:
      return deviceOrder(P::OLT, c, a);
    case P::OGE:
      return deviceOrder(P::OLE, c, a);
    default:
      return Value();
    }
    Value r = apply((w == 32 ? "f32.gpu." : "f64.gpu.") + std::string(what),
                    {a, c}, boolType());
    if (!floatReals_)
      return r;
    Value ra = floatToReal(a, w), rc = floatToReal(c, w);
    Value gap = realMul(realConst("2"), floatNormal(w));
    Value pre = andOf(floatFinite(a, w), floatFinite(c, w));
    if (pred == P::OEQ) {
      define(implies(andOf(pre, r), realLt(realAbs(realSub(ra, rc)), gap)));
      return r;
    }
    define(implies(andOf(pre, r), realLt(ra, realAdd(rc, gap))));
    define(implies(andOf(pre, realLe(realAdd(ra, gap), rc)), r));
    return r;
  }

  Value floatMagnitude(Value x, unsigned w) {
    Type t = mlir::smt::BitVectorType::get(ctx_, w);
    Value mask = bvConst(APInt::getSignedMaxValue(w));
    return create<mlir::smt::BVAndOp>(t, x, mask);
  }

  Value floatNaN(Value x, unsigned w) {
    APInt inf =
        w == 32 ? APInt(32, 0x7f800000u) : APInt(64, 0x7ff0000000000000ull);
    return cmp(mlir::smt::BVCmpPredicate::ugt, floatMagnitude(x, w),
               bvConst(inf));
  }

  Value floatKey(Value x, unsigned w) {
    Type t = mlir::smt::BitVectorType::get(ctx_, w);
    Value mag = floatMagnitude(x, w);
    Value sign = bvConst(APInt::getSignMask(w));
    return ite(cmp(mlir::smt::BVCmpPredicate::uge, x, sign),
               create<mlir::smt::BVNegOp>(t, mag), mag);
  }

  // The goal of `i32 x` for a float x: not NaN, and lo - 1 < x < hi + 1 for
  // the target's range [lo, hi], so that truncation lands in it. Each bound
  // is a float: the nearest one inside the open interval when lo - 1 or
  // hi + 1 is not a float itself, compared inclusively, and the bound
  // itself, compared strictly, when it is.
  Value floatFits(Value x, Type ft, IntType rt) {
    const llvm::fltSemantics &sem =
        mlir::cast<mlir::FloatType>(ft).getFloatSemantics();
    APInt lo = bound(rt.getLo(), 192) - 1;
    APInt hi = bound(rt.getHi(), 192) + 1;
    llvm::APFloat flo(sem), fhi(sem);
    bool loExact = flo.convertFromAPInt(lo, /*IsSigned=*/true,
                                        llvm::APFloat::rmTowardPositive) ==
                   llvm::APFloat::opOK;
    bool hiExact = fhi.convertFromAPInt(hi, /*IsSigned=*/true,
                                        llvm::APFloat::rmTowardNegative) ==
                   llvm::APFloat::opOK;
    using B = mlir::smt::BVCmpPredicate;
    // IEEE order, which with floats as reals is also real order, so a
    // bound on `to_real x` proves the goal.
    Value kl = bvConst(flo.bitcastToAPInt());
    Value kh = bvConst(fhi.bitcastToAPInt());
    Value above = floatOrder(loExact ? B::slt : B::sle, kl, x);
    Value below = floatOrder(hiExact ? B::slt : B::sle, x, kh);
    return andOf(above, below);
  }

  // --- floats as reals (ADR 0038, steps 1 and 2) ------------------------
  //
  // A float is still its bits. Where a contract uses `to_real`, each float
  // term also has a real value, an uninterpreted function of its bits,
  // with facts that IEEE 754 guarantees: a finite float lies within the
  // largest finite magnitude and has the sign of its key, IEEE order on
  // finite floats is real order, and each correctly rounded operation
  // lands within a relative error `eps t` of the exact result, plus the
  // absolute error `tiny t` of the subnormal range. The error is written
  // as `|r - e| <= eps * |e| + tiny`, not with a fresh δ per operation:
  // the two say the same, and without products of δs a chain of
  // operations stays a query Z3 decides in milliseconds. Z3's own FP
  // theory would give to_real exactly, but a single order goal through it
  // did not finish in minutes.

  static unsigned floatPrecision(unsigned w) { return w == 32 ? 24 : 53; }
  static unsigned floatBias(unsigned w) { return w == 32 ? 127 : 1023; }

  // The rational a finite float's bits stand for, as `n` or `n/d`, or
  // nothing for an infinity or NaN.
  static std::optional<std::string> floatRational(const APInt &bits) {
    unsigned w = bits.getBitWidth();
    unsigned p = floatPrecision(w);
    unsigned expBits = w - p;
    APInt frac = bits.extractBits(p - 1, 0).zext(w + 1100);
    uint64_t e = bits.extractBits(expBits, p - 1).getZExtValue();
    bool negative = bits.isSignBitSet();
    if (e == (1u << expBits) - 1)
      return std::nullopt;
    // value = m * 2^k
    APInt m = frac;
    int64_t k = 1 - int64_t(floatBias(w)) - int64_t(p - 1);
    if (e != 0) {
      m.setBit(p - 1);
      k = int64_t(e) - int64_t(floatBias(w)) - int64_t(p - 1);
    }
    std::string sign = negative && !m.isZero() ? "-" : "";
    if (m.isZero())
      return std::string("0");
    if (k >= 0)
      return sign + llvm::toString(m.shl(unsigned(k)), 10, false);
    unsigned z = std::min<unsigned>(m.countr_zero(), unsigned(-k));
    m.lshrInPlace(z);
    k += z;
    if (k == 0)
      return sign + llvm::toString(m, 10, false);
    APInt d = APInt::getOneBitSet(m.getBitWidth(), unsigned(-k));
    return cat(sign, llvm::toString(m, 10, false), "/",
               llvm::toString(d, 10, false));
  }

  Value realConst(llvm::StringRef text) {
    if (text.consume_front("-"))
      return realSub(realConst("0"), realConst(text));
    return exactConst(text, /*real=*/true);
  }
  Value realAdd(Value a, Value c) { return apply("+", {a, c}, realType()); }
  Value realSub(Value a, Value c) { return apply("-", {a, c}, realType()); }
  Value realMul(Value a, Value c) { return apply("*", {a, c}, realType()); }
  Value realDiv(Value a, Value c) { return apply("/", {a, c}, realType()); }
  Value realLe(Value a, Value c) { return apply("<=", {a, c}, boolType()); }
  Value realLt(Value a, Value c) { return apply("<", {a, c}, boolType()); }
  Value realAbs(Value x) {
    Value zero = realConst("0");
    return ite(realLe(zero, x), x, realSub(zero, x));
  }

  // The unit roundoff 2^-p, half the smallest subnormal 2^-(bias + p - 1),
  // and the largest finite magnitude, of a float width (`eps`, `tiny`).
  Value floatEps(unsigned w) {
    return realConst(
        (cat("1/", llvm::toString(APInt::getOneBitSet(64, floatPrecision(w)),
                                  10, false))));
  }
  Value floatTiny(unsigned w) {
    unsigned k = floatBias(w) + floatPrecision(w) - 1;
    return realConst(
        cat("1/", llvm::toString(APInt::getOneBitSet(k + 1, k), 10, false)));
  }
  // The smallest normal magnitude, 2^(1 - bias): below it the GPU may
  // read a value as zero (deviceOp).
  Value floatNormal(unsigned w) {
    unsigned k = floatBias(w) - 1;
    return realConst(
        cat("1/", llvm::toString(APInt::getOneBitSet(k + 1, k), 10, false)));
  }
  // What flushing adds to the error of a sum or difference on the device:
  // each operand may be off by a smallest normal, and so may the result,
  // with room for the relative error of what the operands lost.
  Value deviceSumSlack(unsigned w) {
    return realMul(realConst("4"), floatNormal(w));
  }
  // And to a product of `a` and `c`: a flushed operand moves it by up to
  // the other's magnitude times a smallest normal.
  Value deviceProductSlack(Value a, Value c, unsigned w) {
    return realMul(floatNormal(w),
                   realAdd(realAdd(realAbs(a), realAbs(c)), realConst("2")));
  }
  Value floatMax(unsigned w) {
    APInt bits =
        w == 32 ? APInt(32, 0x7f7fffffu) : APInt(64, 0x7fefffffffffffffull);
    return realConst(*floatRational(bits));
  }

  // The least magnitude that rounds to an infinity, the largest finite
  // magnitude plus half its ulp: 2^128 - 2^103 for f32, 2^1024 - 2^970 for
  // f64. An exact result below it is finite.
  Value floatOverflow(unsigned w) {
    unsigned p = floatPrecision(w);
    unsigned shift = floatBias(w) - p;            // 103, 970
    APInt m = APInt::getLowBitsSet(p + 2, p + 1); // 2^(p+1) - 1
    return realConst(
        llvm::toString(m.zext(p + 2 + shift).shl(shift), 10, false));
  }

  Value floatFinite(Value x, unsigned w) {
    Type t = mlir::smt::BitVectorType::get(ctx_, w);
    Value mask = bvConst(w == 32 ? APInt(32, 0x7f800000u)
                                 : APInt(64, 0x7ff0000000000000ull));
    return notOf(eq(create<mlir::smt::BVAndOp>(t, x, mask), mask));
  }

  // `to_real x` of float bits `x` of width `w`.
  Value floatToReal(Value x, unsigned w) {
    if (quantifierDepth_ == 0)
      if (Value r = floatReal_.lookup(x))
        return r;
    Value r;
    if (auto c = x.getDefiningOp<mlir::smt::BVConstantOp>()) {
      if (std::optional<std::string> q = floatRational(c.getValue().getValue()))
        r = realConst(*q);
    } else if (auto i = x.getDefiningOp<mlir::smt::IteOp>()) {
      // A float chosen by a branch, `if v > 1.0 then 1.0 else v`, has the
      // value of the float chosen, so a constant arm keeps its value.
      r = ite(i.getCond(), floatToReal(i.getThenValue(), w),
              floatToReal(i.getElseValue(), w));
    } else if (auto n = x.getDefiningOp<mlir::smt::BVXOrOp>()) {
      // Negation flips the sign bit (floatSemantics), and is exact.
      auto k = n->getOperand(1).getDefiningOp<mlir::smt::BVConstantOp>();
      if (k && k.getValue().getValue().isSignMask())
        r = realSub(realConst("0"), floatToReal(n->getOperand(0), w));
    }
    if (!r) {
      r = apply(w == 32 ? "f32.to_real" : "f64.to_real", {x}, realType());
      using B = mlir::smt::BVCmpPredicate;
      Value zero = realConst("0");
      Value key = floatKey(x, w);
      Value kzero = bvConst(APInt(w, 0));
      Value max = floatMax(w);
      Value facts = andOf(realLe(realSub(zero, max), r), realLe(r, max));
      facts = andOf(facts, eq(cmp(B::slt, key, kzero), realLt(r, zero)));
      facts = andOf(facts, eq(eq(key, kzero), eq(r, zero)));
      define(implies(floatFinite(x, w), facts));
    }
    if (quantifierDepth_ == 0)
      floatReal_[x] = r;
    return r;
  }

  // The value of a float made from bits (`from_bits u`) whose fraction is
  // zero: a power of two, by its exponent field, so that code which builds
  // 2^k from its exponent can prove what it built (#650). One fact per
  // normal exponent, each a constant; other floats from bits keep the
  // uninterpreted value with floatToReal's range facts.
  void powerOfTwoFacts(Value x, unsigned w) {
    if (quantifierDepth_ != 0)
      return;
    unsigned p = floatPrecision(w);
    unsigned eb = w - p;
    auto bvT = [&](unsigned n) {
      return mlir::smt::BitVectorType::get(ctx_, n);
    };
    auto bvC = [&](unsigned n, uint64_t v) { return bvConst(APInt(n, v)); };
    Value rv = floatToReal(x, w);
    Value frac = create<mlir::smt::ExtractOp>(bvT(p - 1), 0u, x);
    Value expo = create<mlir::smt::ExtractOp>(bvT(eb), p - 1, x);
    Value sign = create<mlir::smt::ExtractOp>(bvT(1), w - 1, x);
    Value fracZero = eq(frac, bvC(p - 1, 0));
    Value negative = eq(sign, bvC(1, 1));
    Value zero = realConst("0");
    // 2^(E - bias) for a normal exponent field E: start from 2^-bias and
    // multiply by 2^(2^i) for each set bit i. Each step is a fresh real,
    // a constant times the last one, so the facts stay linear, and there
    // are eb of them rather than one per exponent.
    Value maxExp = bvC(eb, (uint64_t(1) << eb) - 1);
    Value normal = andOf(notOf(eq(expo, bvC(eb, 0))), notOf(eq(expo, maxExp)));
    auto pow2 = [](unsigned k) {
      return llvm::toString(APInt::getOneBitSet(k + 1, k), 10, false);
    };
    Value v = realConst(cat("1/", pow2(floatBias(w))));
    for (unsigned i = 0; i < eb; ++i) {
      Value bit = create<mlir::smt::ExtractOp>(bvT(1), i, expo);
      std::string q = pow2(1u << i);
      // Named pia_pow2_*, so canIntBlast can keep the goal off
      // int-blasting.
      Value next = create<mlir::smt::DeclareFunOp>(
          realType(), b_.getStringAttr(cat("pia_pow2_", nextName_++)));
      define(eq(next, ite(eq(bit, bvC(1, 1)), realMul(realConst(q), v), v)));
      v = next;
    }
    define(implies(andOf(fracZero, normal),
                   eq(rv, ite(negative, realSub(zero, v), v))));
  }

  // A correctly rounded result `r` of the exact real `e`, given `pre`,
  // which says the operands are finite: within the error bound when `r`
  // is finite, and finite when `|e|` is below the overflow threshold.
  // On the device (deviceOp), `slack` is the absolute error in place of
  // `tiny t`, and the operands it flushed may have moved the exact result
  // by two smallest normals before it was rounded.
  void roundingFacts(Value pre, Value e, Value r, unsigned w,
                     bool subnormal = true, Value slack = Value()) {
    Value err = realMul(floatEps(w), realAbs(e));
    if (slack)
      err = realAdd(err, slack);
    else if (subnormal)
      err = realAdd(err, floatTiny(w));
    Value rr = floatToReal(r, w);
    define(implies(andOf(pre, floatFinite(r, w)),
                   realLe(realAbs(realSub(rr, e)), err)));
    Value mag = realAbs(e);
    if (slack)
      mag = realAdd(mag, realMul(realConst("2"), floatNormal(w)));
    define(
        implies(andOf(pre, realLt(mag, floatOverflow(w))), floatFinite(r, w)));
  }

  // The facts of a float operation `op` with operands `in` and result
  // `r`, when floats have real values.
  // An operation under `@fp(reassoc)` or `@fp(contract)` (ADR 0012).
  static mlir::arith::FastMathFlags fastMath(Operation *op) {
    auto fm = op->getAttrOfType<mlir::arith::FastMathFlagsAttr>("fastmath");
    return fm ? fm.getValue() : mlir::arith::FastMathFlags::none;
  }
  static bool licensed(Operation *op) {
    return fastMath(op) != mlir::arith::FastMathFlags::none;
  }
  static bool hasReassoc(Operation *op) {
    return mlir::arith::bitEnumContainsAll(fastMath(op),
                                           mlir::arith::FastMathFlags::reassoc);
  }
  static bool hasContract(Operation *op) {
    return mlir::arith::bitEnumContainsAll(
        fastMath(op), mlir::arith::FastMathFlags::contract);
  }

  // Whether `op` is erased at runtime (contracts, spec-only real/int ops,
  // lemma/spec calls, or pure ops feeding only ghost ops).
  bool isGhostOp(Operation *op, unsigned depth = 6) {
    if (!op)
      return false;
    if (isContractSink(op) || insideQuantifier(op))
      return true;
    if (op->getParentOfType<contract::InvariantOp>() ||
        op->getParentOfType<contract::RequiresOp>() ||
        op->getParentOfType<contract::EnsuresOp>() ||
        op->getParentOfType<contract::AssertOp>() ||
        op->getParentOfType<contract::AssumeOp>() ||
        op->getParentOfType<contract::DecreasesOp>())
      return true;
    if (mlir::isa<ExactConvertOp, ExactAddOp, ExactSubOp, ExactMulOp,
                  ExactDivOp, ExactCmpOp>(op))
      return true;
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op)) {
      if (auto callee = calleeOf(call))
        if (callee->hasAttr("pia.lemma") || callee->hasAttr("pia.spec") ||
            callee->hasAttr("pia.spec_from"))
          return true;
      return false;
    }
    if (depth == 0 || op->getNumResults() == 0)
      return false;
    // Pure value-only ops (e.g. ToBitsOp, pia.band/cmp in `finite`) whose every
    // user is ghost are themselves ghost.
    if (!mlir::isa<ToBitsOp, BAndOp, BOrOp, BXorOp, CmpOp, mlir::arith::AndIOp,
                   mlir::arith::OrIOp, mlir::arith::CmpIOp,
                   mlir::arith::XOrIOp>(op))
      return false;
    bool anyUse = false;
    for (Value res : op->getResults()) {
      for (Operation *user : res.getUsers()) {
        anyUse = true;
        if (!isGhostOp(user, depth - 1))
          return false;
      }
    }
    return anyUse;
  }

  // Whether `v` has at most one non-ghost user (`only`).
  bool hasOnlyRuntimeUser(Value v, Operation *only) {
    for (Operation *user : v.getUsers()) {
      if (user == only || isGhostOp(user))
        continue;
      return false;
    }
    return true;
  }

  // Whether `mulOp` is isolated from other MulFOp/DivFOp ops so `@fp(reassoc)`
  // cannot reassociate it across a product chain.
  bool isIsolatedProduct(Operation *op) {
    for (Value operand : op->getOperands())
      if (Operation *def = operand.getDefiningOp())
        if (mlir::isa<mlir::arith::MulFOp, mlir::arith::DivFOp>(def))
          return false;
    for (Operation *user : op->getResult(0).getUsers()) {
      if (isGhostOp(user))
        continue;
      if (mlir::isa<mlir::arith::MulFOp, mlir::arith::DivFOp>(user))
        return false;
    }
    return true;
  }

  void floatFacts(Operation *op, llvm::ArrayRef<Value> in, Value r) {
    if (!floatReals_)
      return;
    if (mlir::isa<FromBitsOp>(op)) {
      powerOfTwoFacts(r, op->getResult(0).getType().getIntOrFloatBitWidth());
      return;
    }
    if (mlir::isa<mlir::arith::AddFOp, mlir::arith::SubFOp, mlir::arith::MulFOp,
                  mlir::arith::DivFOp>(op)) {
      unsigned w = op->getResult(0).getType().getIntOrFloatBitWidth();
      bool device = deviceOp(op);
      // 1. Order-free `@fp(reassoc)` loop reduction (ADR 0038, step 4):
      // Higham's order-free decomposition perturbs each term by up to
      // gamma_k = 1.01 * k * eps (valid for 101 * k * eps <= 1) and checks
      // finiteness via `n * |term|` so no reassociation can overflow.
      if (auto it = reassocReductions_.find(op);
          it != reassocReductions_.end() && quantifierDepth_ == 0) {
        const ReassocReduction &red = it->second;
        Value accVal = in[red.accIdx];
        unsigned otherIdx = 1 - red.accIdx;
        Value otherVal = in[otherIdx];
        Value otherMlir = op->getOperand(otherIdx);
        Value eTerm;
        Value pre;
        Value k = red.count;
        Value tinyCoeff = realConst("1");
        // The absolute error of one step: `tiny t` for each rounding, or
        // on the device what flushing adds to the sum and to the product.
        Value stepAbs = device ? deviceSumSlack(w) : floatTiny(w);
        if (auto mulOp = otherMlir.getDefiningOp<mlir::arith::MulFOp>();
            mulOp && hasContract(op) && hasContract(mulOp)) {
          Value lhsT = env_.lookup(mulOp.getLhs());
          Value rhsT = env_.lookup(mulOp.getRhs());
          if (lhsT && rhsT) {
            eTerm = realMul(floatToReal(lhsT, w), floatToReal(rhsT, w));
            pre = andOf(floatFinite(accVal, w),
                        andOf(floatFinite(lhsT, w), floatFinite(rhsT, w)));
            k = realAdd(red.count, realConst("1"));
            if (device)
              stepAbs =
                  realAdd(stepAbs, deviceProductSlack(floatToReal(lhsT, w),
                                                      floatToReal(rhsT, w), w));
            else
              tinyCoeff = realConst("2");
          }
        }
        if (!eTerm) {
          eTerm = floatToReal(otherVal, w);
          pre = andOf(floatFinite(accVal, w), floatFinite(otherVal, w));
        }
        Value eps = floatEps(w);
        Value tiny = stepAbs;
        Value g = realMul(realMul(realConst("101/100"), k), eps);
        Value valid = realLe(g, realConst("1/100"));
        Value onePlusG = realAdd(realConst("1"), g);
        Value absTerm = realAbs(eTerm);
        Value stepErr = realAdd(realMul(g, absTerm),
                                realMul(tinyCoeff, realMul(onePlusG, tiny)));
        Value exact = red.isSub ? realSub(floatToReal(accVal, w), eTerm)
                                : realAdd(floatToReal(accVal, w), eTerm);
        Value rr = floatToReal(r, w);
        define(implies(andOf(pre, andOf(valid, floatFinite(r, w))),
                       realLe(realAbs(realSub(rr, exact)), stepErr)));
        Value totalBound = realAdd(
            realMul(onePlusG, realMul(red.count, absTerm)),
            realMul(tinyCoeff, realMul(red.count, realMul(onePlusG, tiny))));
        define(implies(
            andOf(pre, andOf(valid, realLt(totalBound, floatOverflow(w)))),
            floatFinite(r, w)));
        return;
      }
      // 2. Straight-line `@fp(reassoc)` ops:
      if (hasReassoc(op)) {
        if (mlir::isa<mlir::arith::AddFOp, mlir::arith::SubFOp>(op) &&
            quantifierDepth_ == 0) {
          // Collect leaves of the maximal straight-line `@fp(reassoc)`
          // additive tree rooted at `op`, counting `k` additions/subtractions.
          struct Leaf {
            Value smt;
            bool neg;
          };
          llvm::SmallVector<Leaf> leaves;
          unsigned kOps = 0;
          bool ok = true;
          std::function<void(Value, bool)> collect = [&](Value v, bool neg) {
            if (!ok || leaves.size() > 64) {
              ok = false;
              return;
            }
            Operation *def = v.getDefiningOp();
            if (def && def->getBlock() == op->getBlock() && hasReassoc(def) &&
                !reassocReductions_.count(def) &&
                mlir::isa<mlir::arith::AddFOp, mlir::arith::SubFOp>(def)) {
              ++kOps;
              collect(def->getOperand(0), neg);
              bool rhsNeg = mlir::isa<mlir::arith::SubFOp>(def) ? !neg : neg;
              collect(def->getOperand(1), rhsNeg);
              return;
            }
            Value smt = env_.lookup(v);
            if (!smt) {
              ok = false;
              return;
            }
            leaves.push_back({smt, neg});
          };
          kOps = 1;
          collect(op->getOperand(0), false);
          collect(op->getOperand(1), mlir::isa<mlir::arith::SubFOp>(op));
          if (ok && !leaves.empty() && kOps <= 64) {
            Value pre = boolConst(true);
            Value exact = realConst("0");
            Value absSum = realConst("0");
            for (const Leaf &lf : leaves) {
              pre = andOf(pre, floatFinite(lf.smt, w));
              Value rv = floatToReal(lf.smt, w);
              exact = lf.neg ? realSub(exact, rv) : realAdd(exact, rv);
              absSum = realAdd(absSum, realAbs(rv));
            }
            Value kReal = realConst(std::to_string(kOps));
            Value g =
                realMul(realConst("101/100"), realMul(kReal, floatEps(w)));
            Value tiny = device ? deviceSumSlack(w) : floatTiny(w);
            Value err =
                realAdd(realMul(g, absSum),
                        realMul(realConst("101/100"), realMul(kReal, tiny)));
            Value rr = floatToReal(r, w);
            define(implies(andOf(pre, floatFinite(r, w)),
                           realLe(realAbs(realSub(rr, exact)), err)));
            Value bound =
                realAdd(realMul(realConst("101/100"), absSum),
                        realMul(realConst(std::to_string(kOps + 1)), tiny));
            define(implies(andOf(pre, realLt(bound, floatOverflow(w))),
                           floatFinite(r, w)));
          }
          return;
        }
        if (mlir::isa<mlir::arith::MulFOp, mlir::arith::DivFOp>(op)) {
          if (!isIsolatedProduct(op))
            return;
          // Fall through to single-op rounding below.
        } else {
          return;
        }
      }
      // 3. `@fp(contract)` (FMA contraction without `reassoc`):
      // When an operand of `+/-` is a contracted `MulFOp` that also has other
      // runtime uses, its FMA-fused value may differ from the separately
      // rounded product, so model the fused-or-unfused product with a fresh
      // effective real `q_eff` within `eps * |a*b| + tiny` of `a*b`.
      if (hasContract(op) && !hasReassoc(op) &&
          mlir::isa<mlir::arith::AddFOp, mlir::arith::SubFOp>(op) &&
          quantifierDepth_ == 0) {
        bool isSub = mlir::isa<mlir::arith::SubFOp>(op);
        Value pre = andOf(floatFinite(in[0], w), floatFinite(in[1], w));
        Value vals[2] = {floatToReal(in[0], w), floatToReal(in[1], w)};
        for (unsigned idx = 0; idx < 2; ++idx) {
          auto mulOp = op->getOperand(idx).getDefiningOp<mlir::arith::MulFOp>();
          if (!mulOp || !hasContract(mulOp) ||
              hasOnlyRuntimeUser(mulOp.getResult(), op))
            continue;
          Value lhsT = env_.lookup(mulOp.getLhs());
          Value rhsT = env_.lookup(mulOp.getRhs());
          if (!lhsT || !rhsT)
            return;
          Value prod = realMul(floatToReal(lhsT, w), floatToReal(rhsT, w));
          Value qEff = declare(realType(), "", false);
          Value pPre = andOf(floatFinite(lhsT, w), floatFinite(rhsT, w));
          Value pErr =
              realAdd(realMul(floatEps(w), realAbs(prod)),
                      device ? deviceProductSlack(floatToReal(lhsT, w),
                                                  floatToReal(rhsT, w), w)
                             : floatTiny(w));
          define(implies(pPre, realLe(realAbs(realSub(qEff, prod)), pErr)));
          vals[idx] = qEff;
          pre = andOf(pre, pPre);
        }
        Value e = isSub ? realSub(vals[0], vals[1]) : realAdd(vals[0], vals[1]);
        roundingFacts(pre, e, r, w, true, device ? deviceSumSlack(w) : Value());
        return;
      }
      Value a = floatToReal(in[0], w), c = floatToReal(in[1], w);
      Value pre = andOf(floatFinite(in[0], w), floatFinite(in[1], w));
      Value e;
      Value slack;
      if (mlir::isa<mlir::arith::AddFOp>(op)) {
        e = realAdd(a, c);
        slack = deviceSumSlack(w);
      } else if (mlir::isa<mlir::arith::SubFOp>(op)) {
        e = realSub(a, c);
        slack = deviceSumSlack(w);
      } else if (mlir::isa<mlir::arith::MulFOp>(op)) {
        e = realMul(a, c);
        slack = deviceProductSlack(a, c, w);
      } else {
        // The device's float model has no division (ADR 0068, section 7),
        // so nothing is known of one that may run there.
        if (device)
          return;
        pre = andOf(pre, notOf(eq(c, realConst("0"))));
        e = realDiv(a, c);
      }
      roundingFacts(pre, e, r, w, true, device ? slack : Value());
      return;
    }
    // Negation on the device is exact but for a flushed subnormal.
    if (mlir::isa<mlir::arith::NegFOp>(op) && deviceOp(op)) {
      unsigned w = op->getResult(0).getType().getIntOrFloatBitWidth();
      Value e = realSub(realConst("0"), floatToReal(in[0], w));
      Value rr = floatToReal(r, w);
      define(implies(floatFinite(in[0], w),
                     andOf(floatFinite(r, w),
                           realLe(realAbs(realSub(rr, e)), floatNormal(w)))));
      return;
    }
    // An integer is always finite as a float (2^127 is below f32's
    // largest), exact up to 2^p, and otherwise rounded like any result,
    // with no subnormal term since it is 0 or at least 1.
    if (mlir::isa<IntToFloatOp>(op)) {
      unsigned w = op->getResult(0).getType().getIntOrFloatBitWidth();
      Value e = toReal(bvToInt(in[0]));
      Value rr = floatToReal(r, w);
      define(floatFinite(r, w));
      roundingFacts(boolConst(true), e, r, w, /*subnormal=*/false);
      APInt exact = APInt::getOneBitSet(64, floatPrecision(w));
      define(implies(
          realLe(realAbs(e), realConst(llvm::toString(exact, 10, false))),
          eq(rr, e)));
      return;
    }
    if (mlir::isa<mlir::arith::ExtFOp>(op)) {
      Value x = in[0];
      define(implies(floatFinite(x, 32),
                     andOf(floatFinite(r, 64),
                           eq(floatToReal(r, 64), floatToReal(x, 32)))));
      return;
    }
    if (mlir::isa<mlir::arith::TruncFOp>(op)) {
      Value x = in[0];
      roundingFacts(floatFinite(x, 64), floatToReal(x, 64), r, 32);
      return;
    }
    // Truncation toward zero: the integer is within 1 of the float, on
    // the same side of 0, and no further from 0. Its goal kept it in the
    // target's range, where `r` is the truncation itself (floatBits);
    // outside it the fact says nothing, so it stays sound after a failed
    // goal.
    if (auto c = mlir::dyn_cast<FloatToIntOp>(op)) {
      unsigned w = c.getInput().getType().getIntOrFloatBitWidth();
      Value t = r;
      if (auto i = r.getDefiningOp<mlir::smt::IteOp>())
        t = i.getThenValue();
      Value x = floatToReal(in[0], w), n = toReal(bvToInt(t));
      Value zero = realConst("0"), one = realConst("1");
      Value up = andOf(realLe(n, x), realLt(x, realAdd(n, one)));
      Value down = andOf(realLe(x, n), realLt(n, realAdd(x, one)));
      define(implies(andOf(floatFinite(in[0], w), inRange(t, c.getType())),
                     ite(realLe(zero, x), up, down)));
      // A float strictly between lo - 1 and hi + 1 truncates into the
      // range, as IEEE 754 says: the conversion goal proves that, and
      // without this the truncation, an uninterpreted function, would be
      // in range only when the goal had already said so in its terms.
      define(
          implies(andOf(floatFinite(in[0], w),
                        floatFits(in[0], c.getInput().getType(), c.getType())),
                  inRange(t, c.getType())));
      return;
    }
  }

  bool semantics(Operation *op, llvm::ArrayRef<Value> in,
                 llvm::DenseMap<Value, Value> &arrays,
                 llvm::DenseMap<Value, Value> &lengths,
                 llvm::DenseMap<Value, Value> &views,
                 llvm::SmallVectorImpl<Value> &out,
                 llvm::DenseMap<Value, Value> *inner = nullptr) {
    using P = mlir::smt::BVCmpPredicate;
    // Buffers are tracked in `arrays` and `lengths`, not as operand terms.
    for (auto [v, operand] : llvm::zip(in, op->getOperands()))
      if (!v && !mlir::isa<ArrayType, SliceType>(operand.getType()))
        return false;
    if (auto c = mlir::dyn_cast<ConstantOp>(op)) {
      out.push_back(bv(c.getValue()));
      return true;
    }
    // Recursive values (ADR 0047): a constructor applied to the payload's
    // fields, a buffer as its contents and length; the tag; a payload's
    // fields, read with the constructor's selectors.
    if (auto mk = mlir::dyn_cast<RecMakeOp>(op)) {
      unsigned tag = 0;
      const RecCtor *c = recCtor(mk.getType(), mk.getCtor(), tag);
      if (!c) return false;
      llvm::SmallVector<Value> args;
      for (auto [v, operand] : llvm::zip(in, op->getOperands())) {
        Type t = operand.getType();
        if (!mlir::isa<ArrayType, SliceType>(t)) {
          auto it = mlir::dyn_cast<IntType>(t);
          args.push_back(it ? heldTo(v, operand, it) : v);
          continue;
        }
        // A view of a buffer has no contents of its own to hold.
        if (rootOf(operand) != operand)
          return false;
        Value arr = arrays.lookup(operand), len = lengths.lookup(operand);
        if (!arr || !len) return false;
        args.push_back(arr);
        args.push_back(len);
        if (holdsSlices(t)) {
          Value lens = inner ? inner->lookup(operand) : Value();
          if (!lens) lens = innerLengths_.lookup(operand);
          if (!lens) return false;
          args.push_back(lens);
        }
      }
      if (args.size() != c->sorts.size()) return false;
      for (unsigned k = 0; k < args.size(); ++k) {
        if (c->wide[k]) {
          if (args[k].getType() != c->wide[k]) return false;
          args[k] =
              recApply(cat(bufSort(c->wide[k]), ".of"), {args[k]}, c->sorts[k]);
        }
        if (args[k].getType() != c->sorts[k]) return false;
      }
      out.push_back(recApply(c->name, args, sortOf(mk.getType())));
      return true;
    }
    if (auto tg = mlir::dyn_cast<RecTagOp>(op)) {
      out.push_back(
          recApply(cat(recSort(tg.getInput().getType().getName()), ".tag"),
                   {in[0]}, bvType()));
      return true;
    }
    if (auto pl = mlir::dyn_cast<RecPayloadOp>(op)) {
      unsigned tag = 0;
      const RecCtor *c = recCtor(pl.getInput().getType(), pl.getCtor(), tag);
      if (!c || c->leaves.size() != pl.getNumResults()) return false;
      unsigned k = 0;
      auto field = [&](unsigned i) {
        std::string sel = cat(c->name, ".", i);
        Value f = recApply(sel, {in[0]}, c->sorts[i]);
        return c->wide[i]
                   ? recApply(cat(bufSort(c->wide[i]), ".at"), {f}, c->wide[i])
                   : f;
      };
      for (auto [r, leaf] : llvm::zip(pl.getResults(), c->leaves)) {
        if (mlir::isa<ArrayType, SliceType>(leaf)) {
          arrays[r] = field(k);
          lengths[r] = field(k + 1);
          // A payload's buffer of slices keeps its element lengths, in
          // code and in a contract, which reads `d.slot.[j].slot` of a
          // result's `Ok d` through them.
          if (holdsSlices(leaf) && &arrays == &arrays_)
            innerLengths_[r] = field(k + 2);
          else if (holdsSlices(leaf) && inner)
            (*inner)[r] = field(k + 2);
          k += holdsSlices(leaf) ? 3 : 2;
          out.push_back(bv(0));  // a placeholder: buffers are not terms
          continue;
        }
        out.push_back(field(k++));
      }
      return true;
    }
    if (mlir::isa<RecEqOp>(op)) {
      out.push_back(eq(in[0], in[1]));
      return true;
    }
    if (auto m = mlir::dyn_cast<RecMeasureOp>(op)) {
      out.push_back(recMeasure(m.getKind(), in[0], m.getInput().getType()));
      return true;
    }
    if (op->hasAttr("pia.cost_sadd") && mlir::isa<AddOp>(op) && in.size() == 2)
      if (Value sum = costSum(in[0], in[1])) {
        out.push_back(sum);
        return true;
      }
    if (auto m = arithMode(op)) {
      Value exact = exactArith(op, in[0], in[1]);
      divisionLemma(op, in[0], in[1], exact);
      // Each op is read in its own mode. IRGen gives a contract's
      // arithmetic `proof`, which is exact, so `ensures result = a * b` in
      // an @overflow(wrap) function means the mathematical product. Code
      // whose value only reaches a contract, such as a cost counter's
      // saturating add, still computes in its mode (#1235). A bitwise
      // and, or or xor of two values of a whole-width type, such as `u32`,
      // is one of that type, so its mode changes nothing, and reducing it
      // only slows the query (float_reals' bit tests took minutes).
      auto rt = mlir::cast<IntType>(op->getResult(0).getType());
      // An op IRGen marks `pia.exact` cannot wrap, by the facts or goals
      // it is made with, so where only contracts read it, it is read
      // exactly, as they read it; code keeps the reduction, which the
      // solver searches faster beside the code it guards (Par.pia's
      // collectives took 1.6 times the cost read exactly everywhere).
      if ((mlir::isa<BAndOp, BOrOp, BXorOp>(op) && wholeWidth(rt)) ||
          (op->hasAttr("pia.exact") && isSpecOp(op))) {
        out.push_back(exact);
        return true;
      }
      out.push_back(applyMode(exact, rt, *m, sumRange(op)));
      return true;
    }
    if (Value r = bitSemantics(op, in)) {
      out.push_back(r);
      return true;
    }
    if (auto c = mlir::dyn_cast<CmpOp>(op)) {
      Value r;
      switch (c.getPredicate()) {
        case CmpPredicate::eq: r = eq(in[0], in[1]); break;
        case CmpPredicate::ne: r = notOf(eq(in[0], in[1])); break;
        case CmpPredicate::lt: r = cmp(P::slt, in[0], in[1]); break;
        case CmpPredicate::le: r = cmp(P::sle, in[0], in[1]); break;
        case CmpPredicate::gt: r = cmp(P::sgt, in[0], in[1]); break;
        case CmpPredicate::ge: r = cmp(P::sge, in[0], in[1]); break;
      }
      out.push_back(r);
      return true;
    }
    if (auto c = mlir::dyn_cast<ConvertOp>(op)) {
      out.push_back(applyMode(in[0], c.getType(), c.getOverflow()));
      return true;
    }
    if (auto c = mlir::dyn_cast<ExactConstantOp>(op)) {
      out.push_back(exactConst(c.getValue(), mlir::isa<RealType>(c.getType())));
      return true;
    }
    if (mlir::isa<ExactAddOp, ExactSubOp, ExactMulOp, ExactDivOp>(op)) {
      out.push_back(exactArith(op, in[0], in[1],
                               mlir::isa<RealType>(op->getResult(0).getType())));
      return true;
    }
    if (auto c = mlir::dyn_cast<ExactCmpOp>(op)) {
      out.push_back(exactCmp(c.getPredicate(), in[0], in[1],
                             mlir::isa<RealType>(c.getLhs().getType())));
      return true;
    }
    if (auto c = mlir::dyn_cast<ExactConvertOp>(op)) {
      if (auto ft = mlir::dyn_cast<mlir::FloatType>(c.getInput().getType())) {
        out.push_back(floatToReal(in[0], ft.getWidth()));
        return true;
      }
      Value x = in[0];
      // In code, a load assumes its element's range (verifyOp). In a spec
      // function's body, an element made exact is read through its range:
      // the same value for any buffer a program can hold, and the solver
      // learns that an element of a [u32] is not negative. Only here, where
      // the bit-vector meets the integers, so other proofs pay nothing.
      if (auto it = mlir::dyn_cast<IntType>(c.getInput().getType()))
        if (&arrays != &arrays_ && c.getInput().getDefiningOp<LoadOp>())
          x = ite(inRange(x, it), x, bv(it.getLo()));
      if (mlir::isa<IntType>(c.getInput().getType())) x = bvToInt(x);
      if (mlir::isa<RealType>(c.getType())) x = toReal(x);
      out.push_back(x);
      return true;
    }
    if (mlir::isa<ToIndexOp, FromIndexOp>(op)) {
      out.push_back(in[0]);
      return true;
    }
    // `moved xs.[i]` (#1227): the slot's state, which the walk makes when
    // it is first asked for.
    if (auto m = mlir::dyn_cast<MovedOp>(op)) {
      Value root = rootOf(m.getBuffer());
      Value at = elementIndex(m.getBuffer(), in[1], views);
      Value held = inner ? inner->lookup(root) : Value();
      // The function's own buffer: its state is made when first asked
      // for, inside a quantifier of a contract too (#1141).
      if (!held && (&arrays == &arrays_ ||
                    (root.getParentRegion() &&
                     fn_->isAncestor(root.getParentRegion()->getParentOp()))))
        held = heldOf(root);
      if (!held)
        held = innerLengths_.lookup(root);
      if (!held || !at)
        return false;
      out.push_back(eq(create<mlir::smt::ArraySelectOp>(held, at), bv(0)));
      return true;
    }
    if (auto l = mlir::dyn_cast<LenOp>(op)) {
      Value len = lengths.lookup(l.getBuffer());
      // `len (old xs)`: a slice keeps its length.
      if (!len)
        if (auto o = l.getBuffer().getDefiningOp<contract::OldOp>()) {
          len = lengths.lookup(o.getValue());
          if (!len) len = lengths_.lookup(o.getValue());
        }
      if (!len) return false;
      out.push_back(len);
      return true;
    }
    if (auto ld = mlir::dyn_cast<LoadOp>(op)) {
      // A slice with an array of its own, a callee's `result` (#1287), is
      // indexed from its own start.
      bool own = ld.getBuffer().getDefiningOp<SliceOp>() &&
                 anchoredBuffer(ld.getBuffer(), arrays) == ld.getBuffer();
      Value root = own ? ld.getBuffer() : rootOf(ld.getBuffer());
      Value arr = arrays.lookup(root);
      Value at = own ? in[1] : elementIndex(ld.getBuffer(), in[1], views);
      Type sort = sortOf(ld.getType());
      if (!arr || !at || !sort) return false;
      // An element of a buffer of slices is a slice: its contents and its
      // length come from the buffer's (ADR 0048).
      if (mlir::isa<SliceType>(ld.getType())) {
        Value lens = inner ? inner->lookup(root) : Value();
        if (!lens) lens = innerLengths_.lookup(root);
        if (!lens) return false;
        arrays[ld.getResult()] = selectElement(sort, arr, at);
        Value len = create<mlir::smt::ArraySelectOp>(bvType(), lens, at);
        lengths[ld.getResult()] = len;
        if (&arrays == &arrays_) {
          // A slice the element only shares is never written through, and
          // is not the element: it keeps what it views when the buffer's
          // element is replaced (#1715).
          if (!ld->hasAttr("pia.shared")) {
            parent_[ld.getResult()] = {root, at};
            children_[root].push_back(ld.getResult());
          }
          // An element is a slice, whose length is an index, 0 to the
          // usize max: the element lengths array does not say so itself
          // (#962). Only on the walk, where `at` names no bound variable,
          // and only for an element something reads. The upper bound is
          // what `o + 8 <= len d.[s]` needs to show `o + 8` fits (#1155).
          if (!ld.getResult().use_empty())
            assertTerm(inRange(len, indexRange()));
        }
        out.push_back(bv(0));  // a placeholder: buffers are not terms
        return true;
      }
      // An element of a buffer of fixed arrays is an array, a value: its
      // contents are the buffer's at that index, and its length its type's.
      if (auto a = mlir::dyn_cast<ArrayType>(ld.getType())) {
        arrays[ld.getResult()] =
            create<mlir::smt::ArraySelectOp>(sort, arr, at);
        lengths[ld.getResult()] = bv(static_cast<int64_t>(a.getLength()));
        out.push_back(bv(0)); // a placeholder: buffers are not terms
        return true;
      }
      Value x = create<mlir::smt::ArraySelectOp>(sort, arr, at);
      // An axiom's buffer is any SMT array, but its model proved it only
      // of buffers a program can hold, whose elements are in range: the
      // axiom reads each element through its range, as a spec function's
      // body does, so an array that holds one out of range satisfies it as
      // the in-range buffer it reads as.
      if (auto it = mlir::dyn_cast<IntType>(ld.getType());
          it && axiomArrays_.contains(arr))
        x = ite(inRange(x, it), x, bv(it.getLo()));
      if (auto it = mlir::dyn_cast<IntType>(ld.getType());
          it && clampLoads_ && quantifierDepth_ == clampDepth_ &&
          &arrays != &arrays_)
        loadRanges_.push_back(inRange(x, it));
      if (auto it = mlir::dyn_cast<IntType>(ld.getType());
          it && bodyLoadBlock_ && b_.getInsertionBlock() == bodyLoadBlock_ &&
          (!afterIteration_ || feedsCall(ld)))
        if (Value r = elementRange(ld, x, it)) {
          bodyLoadRanges_.push_back(r);
          if (feedsIndex(ld))
            ++indexLoads_;
        }
      out.push_back(x);
      return true;
    }
    // An empty slice: no element can be read or written.
    if (auto e = mlir::dyn_cast<EmptyOp>(op)) {
      Type sort = sortOf(e.getType());
      if (!sort) return false;
      arrays[e.getResult()] = declare(sort, "", false);
      lengths[e.getResult()] = bv(0);
      out.push_back(bv(0));  // a placeholder: buffers are not terms
      return true;
    }
    // What it means for the proof is its `havoc_others`.
    if (mlir::isa<ShareOp>(op))
      return true;
    // `unsafe view addr n`: foreign memory, trusted to be there and to
    // overlap no other buffer; its contents are unknown.
    if (auto v = mlir::dyn_cast<ViewOp>(op)) {
      Type sort = sortOf(v.getType());
      if (!sort || !in[1]) return false;
      // A cast view of bytes reads its type's face from the view's first
      // byte (ADR 0130): only a non-empty view, which the cast's run-time
      // check gives only on aligned bytes, has elements to read.
      if (Value key = faceKey(v.getResult())) {
        const Face &f = faces_[key];
        Value src = castSource(v.getResult());
        Value off = elementIndex(src, bv(0), views);
        if (!off)
          return false;
        if (cur_)
          if (auto a = cur_->alias.find(rootBuf(src)); a != cur_->alias.end())
            off = bvBin("add", a->second.second, off);
        if (!arrays.count(key))
          arrays[key] =
              &arrays == &arrays_ ? newFace(key, sort) : faceArray(key, sort);
        views[v.getResult()] = off;
        // The run-time check gives every element on aligned bytes and none
        // on others, so two casts of the same bytes have the same length.
        Value got = in[1];
        if (f.size > 1)
          got = ite(eq(bvBin("and", bvBin("add", alignOf(f.bytes), off),
                             bv(f.size - 1)),
                       bv(0)),
                    in[1], bv(0));
        lengths[v.getResult()] = got;
        // A cast holds nothing live: every element comes out moved out of
        // its slot (#1141). A face is of integers or floats, which are
        // copied, so its slot states are ghost state, and a new cast may
        // start them afresh.
        if (&arrays == &arrays_)
          innerLengths_[key] = emptyLengths();
        out.push_back(bv(0)); // a placeholder: buffers are not terms
        return true;
      }
      arrays[v.getResult()] = declare(sort, "", false);
      lengths[v.getResult()] = in[1];
      // A foreign `@length(n)` result: `n` elements, or none when C failed.
      // So is `cast b` (pia.align): bytes not aligned for its elements.
      if (v->hasAttr("pia.may_fail") || v->hasAttr("pia.align")) {
        Value got = declare(bvType(), "", false);
        assertTerm(orOf(eq(got, in[1]), eq(got, bv(0))));
        lengths[v.getResult()] = got;
      }
      // A cast to a buffer of leases fills it: every element's slice is
      // empty, so it owns nothing (ADR 0116, step 1).
      if (holdsSlices(v.getType()) && v->hasAttr("pia.fill"))
        innerLengths_[v.getResult()] = emptyLengths();
      // A cast holds nothing live: its slots start moved out (#1141).
      else if (&arrays == &arrays_ &&
               (v->hasAttr("pia.fill") || v->hasAttr("pia.align")))
        innerLengths_[v.getResult()] = emptyLengths();
      out.push_back(bv(0));  // a placeholder: buffers are not terms
      return true;
    }
    // A `with_arena`'s memory: a new array, every element zero.
    if (auto r = mlir::dyn_cast<RegionOp>(op)) {
      auto sort = mlir::dyn_cast_or_null<mlir::smt::ArrayType>(
          sortOf(r.getType()));
      if (!sort)
        return false;
      Type es = sort.getRangeType();
      Value zero = zeroOf(es);
      arrays[r.getResult()] = create<mlir::smt::ArrayBroadcastOp>(sort, zero);
      lengths[r.getResult()] =
          bv(static_cast<int64_t>(r.getType().getLength()));
      // Its elements are zero, so each slice in them is empty: without
      // lengths, a store into it would forget the slice it stores.
      if (holdsSlices(r.getType()))
        innerLengths_[r.getResult()] = emptyLengths();
      out.push_back(bv(0));  // a placeholder: buffers are not terms
      return true;
    }
    // A specification's computed array (ADR 0088, section 5): its
    // elements stored into an array of zeros.
    if (auto a = mlir::dyn_cast<ArrayOfOp>(op)) {
      auto sort =
          mlir::dyn_cast_or_null<mlir::smt::ArrayType>(sortOf(a.getType()));
      if (!sort)
        return false;
      Type es = sort.getRangeType();
      Value zero = zeroOf(es);
      Value arr = create<mlir::smt::ArrayBroadcastOp>(sort, zero);
      for (size_t i = 0; i < a.getElements().size(); ++i) {
        if (i >= in.size() || !in[i])
          return false;
        Value e = a.getElements()[i], v = in[i];
        if (auto it = mlir::dyn_cast<IntType>(e.getType()))
          v = heldTo(v, e, it);
        arr = create<mlir::smt::ArrayStoreOp>(sort, arr,
                                              bv(static_cast<int64_t>(i)), v);
      }
      arrays[a.getResult()] = arr;
      lengths[a.getResult()] =
          bv(static_cast<int64_t>(a.getType().getLength()));
      out.push_back(bv(0)); // a placeholder: buffers are not terms
      return true;
    }
    // Constant data: an array of its values, all known.
    if (auto k = mlir::dyn_cast<ConstArrayOp>(op)) {
      auto sort = mlir::dyn_cast_or_null<mlir::smt::ArrayType>(
          sortOf(k.getType()));
      if (!sort) return false;
      Value arr = create<mlir::smt::ArrayBroadcastOp>(sort, bv(0));
      for (auto [i, v] : llvm::enumerate(k.getValues()))
        arr = create<mlir::smt::ArrayStoreOp>(
            sort, arr, bv(static_cast<int64_t>(i)),
            bv(mlir::cast<mlir::IntegerAttr>(v).getValue()));
      arrays[k.getResult()] = arr;
      lengths[k.getResult()] =
          bv(static_cast<int64_t>(k.getType().getLength()));
      out.push_back(bv(0));  // a placeholder: buffers are not terms
      return true;
    }
    // Embedded binary blob (ADR 0070): exact constant length, opaque u8
    // contents. Every use of the same symbol shares one top-level SMT array
    // so repeated reads at equal indices are equal, with zero per-byte axioms.
    if (auto emb = mlir::dyn_cast<EmbedOp>(op)) {
      Type sort = sortOf(emb.getType());
      if (!sort)
        return false;
      llvm::StringRef sym = emb.getSymbol();
      auto it = embedArrays_.find(sym);
      Value arr;
      if (it != embedArrays_.end()) {
        arr = it->second;
      } else {
        OpBuilder::InsertionGuard guard(b_);
        b_.setInsertionPointToStart(solverBlock_);
        arr = declare(sort, "", false);
        embedArrays_[sym] = arr;
      }
      arrays[emb.getResult()] = arr;
      lengths[emb.getResult()] = bv(emb.getLength());
      out.push_back(bv(0)); // a placeholder: buffers are not terms
      return true;
    }
    // Module state (ADR 0120): an entry wrapper's state is whatever the
    // last call into the module left, an unknown array of one element,
    // which the wrapper then assumes meets the state's invariant.
    if (auto st = mlir::dyn_cast<StateOp>(op)) {
      auto sort =
          mlir::dyn_cast_or_null<mlir::smt::ArrayType>(sortOf(st.getType()));
      if (!sort)
        return false;
      arrays[st.getResult()] = declare(sort, "", false);
      lengths[st.getResult()] = bv(1);
      // A state that holds slices, such as a record of them, holds what
      // lengths the last call left too (#1254).
      if (holdsSlices(st.getType()))
        innerLengths_[st.getResult()] = declare(
            mlir::smt::ArrayType::get(ctx_, bvType(), bvType()), "", false);
      out.push_back(bv(0)); // a placeholder: buffers are not terms
      return true;
    }
    // A slice is its buffer's storage from an offset: its length and that
    // offset are tracked, and its elements are read and written in the
    // root buffer. The result term is a placeholder; buffers are not terms.
    if (auto sl = mlir::dyn_cast<SliceOp>(op)) {
      Value lo = in[1], hi = in[2];
      if (!lo || !hi) return false;
      Value base = sl.getBuffer().getDefiningOp<SliceOp>() &&
                           arrays.lookup(sl.getBuffer())
                       ? lo
                       : elementIndex(sl.getBuffer(), lo, views);
      if (!base) return false;
      views[sl.getResult()] = base;
      lengths[sl.getResult()] = bvBin("sub", hi, lo);
      out.push_back(lo);
      return true;
    }
    if (Value r = floatSemantics(op, in)) {
      out.push_back(r);
      return true;
    }
    if (auto c = mlir::dyn_cast<mlir::arith::ConstantOp>(op)) {
      if (auto b = mlir::dyn_cast<mlir::BoolAttr>(c.getValue())) {
        out.push_back(boolConst(b.getValue()));
        return true;
      }
      if (auto i = mlir::dyn_cast<mlir::IntegerAttr>(c.getValue())) {
        if (i.getType().isInteger(1)) {
          out.push_back(boolConst(i.getValue().getBoolValue()));
          return true;
        }
        if (mlir::isa<mlir::IndexType>(i.getType())) {
          out.push_back(bv(i.getValue()));
          return true;
        }
      }
      return false;
    }
    if (op->getNumResults() == 1 && op->getResult(0).getType().isInteger(1)) {
      if (mlir::isa<mlir::arith::AndIOp>(op)) {
        out.push_back(andOf(in[0], in[1]));
        return true;
      }
      if (mlir::isa<mlir::arith::OrIOp>(op)) {
        out.push_back(orOf(in[0], in[1]));
        return true;
      }
      if (mlir::isa<mlir::arith::XOrIOp>(op)) {
        out.push_back(notOf(eq(in[0], in[1])));
        return true;
      }
      if (auto c = mlir::dyn_cast<mlir::arith::CmpIOp>(op)) {
        if (!c.getLhs().getType().isInteger(1)) return false;
        if (c.getPredicate() == mlir::arith::CmpIPredicate::eq) {
          out.push_back(eq(in[0], in[1]));
          return true;
        }
        if (c.getPredicate() == mlir::arith::CmpIPredicate::ne) {
          out.push_back(notOf(eq(in[0], in[1])));
          return true;
        }
      }
    }
    return false;
  }

  // Whether `c` tests a variant's tag, as a `match` arm or an error
  // handler does (`#is v C`, which IRGen marks).
  static bool isTagTest(Value c) {
    Operation *op = c.getDefiningOp();
    return op && op->hasAttr("pia.tag_test");
  }

  // A probe at the start of an arm (#685): the goal `false` under the
  // arm's path condition, proved exactly when the arm cannot run.
  void probeArm(mlir::scf::IfOp ifOp, int arm) {
    goal(ObligationKind::assert_, ifOp.getOperation(), "the arm can run",
         boolConst(false), false, {}, arm);
  }

  // Whether a branch yields, as another result than `i`, a buffer kept in
  // `root`.
  bool yieldedTwice(mlir::scf::YieldOp y, unsigned i, Value root) {
    for (auto [j, v] : llvm::enumerate(y.getOperands()))
      if (j != i && mlir::isa<ArrayType, SliceType>(v.getType()) &&
          rootOf(v) == root)
        return true;
    return false;
  }

  bool stepIf(mlir::scf::IfOp ifOp) {
    Value c = term(ifOp.getCondition());
    if (!c) {
      for (Value r : ifOp.getResults())
        if (auto v = havoc(r.getType())) env_[r] = *v;
      return true;
    }
    auto before = arrays_;
    auto innerBefore = innerLengths_;
    auto writtenBefore = heldWritten_;
    llvm::SmallVector<Value> thenYields, elseYields;
    // A buffer result: each branch's elements and length.
    llvm::SmallVector<std::pair<Value, Value>> thenBufs, elseBufs;
    auto buffers = [&](mlir::Region &r,
                       llvm::SmallVectorImpl<std::pair<Value, Value>> &out) {
      if (r.empty()) return;
      auto y = mlir::cast<mlir::scf::YieldOp>(r.front().getTerminator());
      for (Value v : y.getOperands())
        out.push_back(mlir::isa<ArrayType, SliceType>(v.getType())
                          ? std::pair{calleeArray(v), lengths_.lookup(v)}
                          : std::pair{Value(), Value()});
    };
    // A statement `if` guards what its branches do; an `if` that yields a
    // value is an expression, whose calls are terms on every path.
    unsigned statement = ifOp.getNumResults() == 0 ? 1 : 0;
    // An `if` in a contract whose branches are code, since one calls a
    // function or compares at a type parameter, is read only under the
    // guards of the `==>`, `&&` and `||` it is the right operand of, as a
    // guarded call is (contractGuard). So its branches' goals, such as an
    // index's bounds, and their facts hold only there (#1346).
    Value guard = ifOp->hasAttr("pia.in_contract") && !spec_.contains(ifOp)
                      ? contractGuard(ifOp.getOperation())
                      : Value();
    struct PopGuard {
      std::vector<Value> &pc;
      bool held;
      ~PopGuard() {
        if (held)
          pc.pop_back();
      }
    } popGuard{pc_, bool(guard)};
    if (guard)
      pc_.push_back(guard);
    statementGuards_ += statement;
    bool arms = probes_ && isTagTest(ifOp.getCondition());
    pc_.push_back(c);
    if (arms)
      probeArm(ifOp, 0);
    bool ok = walkBlock(ifOp.getThenRegion().front(), &thenYields);
    pc_.pop_back();
    statementGuards_ -= statement;
    if (!ok) return false;
    buffers(ifOp.getThenRegion(), thenBufs);
    auto thenArrays = arrays_;
    auto thenInner = innerLengths_;
    arrays_ = before;
    innerLengths_ = innerBefore;
    // The else branch starts from the buffers as they were (#1227).
    auto thenWritten = std::move(heldWritten_);
    heldWritten_ = writtenBefore;
    if (!ifOp.getElseRegion().empty()) {
      statementGuards_ += statement;
      pc_.push_back(notOf(c));
      if (arms)
        probeArm(ifOp, 1);
      ok = walkBlock(ifOp.getElseRegion().front(), &elseYields);
      pc_.pop_back();
      statementGuards_ -= statement;
      if (!ok) return false;
      buffers(ifOp.getElseRegion(), elseBufs);
    }
    for (auto &[buffer, array] : arrays_) {
      Value t = thenArrays.lookup(buffer);
      if (t && t != array) array = ite(c, t, array);
    }
    // A buffer of slices' element lengths, which replacing an element in
    // one branch changes (ADR 0048).
    heldWritten_.insert(thenWritten.begin(), thenWritten.end());
    // A buffer whose slots' state one branch first asked for (#1227) was
    // in its state before the `if` on the other.
    auto heldOnly = [&](Value buffer) {
      return !holdsSlices(buffer.getType()) && !innerBefore.count(buffer);
    };
    for (Value buffer : inProgramOrder(innerLengths_)) {
      Value &lens = innerLengths_[buffer];
      Value t = thenInner.lookup(buffer);
      if (!t && heldOnly(buffer))
        t = heldBaseline(buffer, writtenBefore);
      if (t && t != lens) lens = ite(c, t, lens);
    }
    // A buffer the then branch made, such as a cast's view or an `out`
    // result, keeps its element lengths, which only that branch reaches,
    // so the branch's yield still says its elements are empty.
    for (Value buffer : inProgramOrder(thenInner))
      if (Value t = thenInner.lookup(buffer);
          !innerBefore.count(buffer) && !innerLengths_.count(buffer))
        innerLengths_[buffer] =
            heldOnly(buffer) ? ite(c, t, heldBaseline(buffer, writtenBefore))
                             : t;
    for (unsigned i = 0; i < ifOp.getNumResults(); ++i) {
      Value r = ifOp.getResult(i);
      if (mlir::isa<ArrayType, SliceType>(r.getType())) {
        // Both branches yield the same bytes: the result is those bytes,
        // with the faces they have (ADR 0130). Other buffers keep their
        // own root, which proofs that pass through such `if`s rely on.
        auto sl = mlir::dyn_cast<SliceType>(r.getType());
        auto byte =
            sl ? mlir::dyn_cast<IntType>(sl.getElementType()) : IntType();
        if (byte && byte.getStorageWidth() == 8 &&
            !ifOp.getElseRegion().empty()) {
          Value ty = ifOp.thenYield().getOperand(i);
          Value ey = ifOp.elseYield().getOperand(i);
          if (ty == rootBuffer(ty) && ey == rootBuffer(ey) &&
              rootBuf(ty) == rootBuf(ey) && !chosen_.contains(rootBuf(ty))) {
            Value root = rootBuf(ty);
            sameAs_[r] = root;
            if (Value len = lengths_.lookup(root))
              lengths_[r] = len;
            if (Value lens = innerLengths_.lookup(root))
              innerLengths_[r] = lens;
            env_[r] = bv(0); // a placeholder: buffers are not terms
            continue;
          }
        }
        // Either branch's buffer: its own root, whose elements are those of
        // the branch taken. A write through it would not reach the buffer
        // it views, so writes are refused (`chosen_`).
        auto [ta, tl] = i < thenBufs.size() ? thenBufs[i] : std::pair<Value, Value>{};
        auto [ea, el] = i < elseBufs.size() ? elseBufs[i] : std::pair<Value, Value>{};
        Type sort = sortOf(r.getType());
        // A branch that yields a buffer it does not know, such as the
        // payload leaves of an `Err` where the other branch builds an
        // `Ok`, yields any buffer, but the other branch's stays known
        // under its condition (#957).
        auto anyBuffer = [&](Value &a, Value &l) {
          a = declare(sort, "", false);
          l = declare(bvType(), "", false);
          assertTerm(inRange(l, indexRange()));
        };
        if (sort && ta && tl && !(ea && el))
          anyBuffer(ea, el);
        else if (sort && ea && el && !(ta && tl))
          anyBuffer(ta, tl);
        if (ta && tl && ea && el) {
          arrays_[r] = ite(c, ta, ea);
          lengths_[r] = ite(c, tl, el);
        } else if (sort) {
          arrays_[r] = declare(sort, "", false);
          Value len = declare(bvType(), "", false);
          assertTerm(inRange(len, indexRange()));
          lengths_[r] = len;
        }
        if (holdsSlices(r.getType())) {
          Value tn = i < thenBufs.size() && thenBufs[i].first
                         ? calleeInner(ifOp.thenYield().getOperand(i))
                         : Value();
          Value en = i < elseBufs.size() && elseBufs[i].first
                         ? calleeInner(ifOp.elseYield().getOperand(i))
                         : Value();
          auto anyLens = [&] {
            return declare(mlir::smt::ArrayType::get(ctx_, bvType(), bvType()),
                           "", false);
          };
          innerLengths_[r] =
              tn || en ? ite(c, tn ? tn : anyLens(), en ? en : anyLens())
                       : anyLens();
        } else if (i < thenBufs.size() && thenBufs[i].first &&
                   i < elseBufs.size() && elseBufs[i].first) {
          // Which slots of linear elements are full, from the branch taken,
          // when either branch knows (#1227).
          Value ty = ifOp.thenYield().getOperand(i);
          Value ey = ifOp.elseYield().getOperand(i);
          if (innerLengths_.count(rootOf(ty)) ||
              innerLengths_.count(rootOf(ey)))
            innerLengths_[r] = ite(c, calleeHeld(ty), calleeHeld(ey));
        }
        // A fixed array is written as the branch's own, which it may still
        // be (#1769).
        if (mlir::isa<SliceType>(r.getType()) || holdsSlices(r.getType()))
          chosen_.insert(r);
        env_[r] = bv(0); // a placeholder: buffers are not terms
        aliasOf_.erase(r);
        if (!ifOp.getElseRegion().empty()) {
          Value notC = notOf(c);
          for (bool then : {true, false}) {
            Value from =
                (then ? ifOp.thenYield() : ifOp.elseYield()).getOperand(i);
            Value root = rootOf(from);
            // Two results of one buffer are one, though nothing else is
            // it; one that only the then branch knows is kept for them.
            bool twice = yieldedTwice(
                then ? ifOp.thenYield() : ifOp.elseYield(), i, root);
            if (twice && !arrays_.count(root))
              if (Value arr = thenArrays.lookup(root))
                arrays_[root] = arr;
            noteAlias(r, then ? c : notC, from, /*exact=*/true, ifOp, twice);
          }
        }
        continue;
      }
      Value t = i < thenYields.size() ? thenYields[i] : Value();
      Value e = i < elseYields.size() ? elseYields[i] : Value();
      if (t && e)
        env_[ifOp.getResult(i)] = ite(c, t, e);
      else if (auto v = havoc(ifOp.getResult(i).getType()))
        env_[ifOp.getResult(i)] = *v;
    }
    return true;
  }

  // Encodes a value from its definition, under substitutions. Used for a
  // callee's contract at a call, for `old`, and for quantifier bodies.
  struct Demand {
    llvm::DenseMap<Value, Value> values;
    llvm::DenseMap<Value, Value> arrays;
    llvm::DenseMap<Value, Value> lengths;
    llvm::DenseMap<Value, Value> views;  // a slice's offset in its root
    std::optional<llvm::DenseMap<Value, Value>> oldArrays;
    // The element lengths of buffers of slices (ADR 0048) that differ from
    // the walk's: a callee's parameters, or the memory `old` reads. Each
    // falls back to innerLengths_.
    llvm::DenseMap<Value, Value> inner;
    std::optional<llvm::DenseMap<Value, Value>> oldInner;
    llvm::DenseMap<Value, Value> memo;
    // `values` maps a callee's parameters to a call's arguments.
    bool call = false;
    // Those of its parameters whose computed arguments are in their types
    // where `path` holds, the path the walk makes the call on.
    llvm::DenseSet<Value> onPath;
    Value path;
    bool envForBlockArgs = false;
    Operation *envOutside = nullptr;  // values defined outside it use env_
    // A spec call's parameters whose arguments are computed, so may be
    // outside the parameter's type (argsInRange).
    llvm::DenseSet<Value> computed;
    // Those parameters held to a type (demandSpecCall), one term each.
    llvm::DenseMap<std::pair<Value, Type>, Value> held;
    // Computed parameters passed on to a call whose own facts cannot
    // contradict (demandSpecCall): kept out of its guard, but passed on as
    // computed to the calls inside it.
    llvm::DenseSet<Value> loose;
    // A callee's byte buffer parameter, as the caller's byte root and the
    // byte where the argument starts in it: a cast of the parameter reads
    // the caller's faces (ADR 0130, decision 4).
    llvm::DenseMap<Value, std::pair<Value, Value>> alias;
    // A spec call whose result is a cast view (inlineFacedView): the face
    // it reads; its byte offset is in `views`.
    llvm::DenseMap<Value, Value> faced;
    // The arrays are memory before a call (`old`): a face not among them
    // is unknown, not the walk's current one.
    bool before = false;
    // A spec call's parameters whose arguments are elements read from a
    // buffer, which meet their type's invariant (#1504).
    llvm::DenseSet<Value> loaded;
  };
  llvm::SmallVector<Value> made_;
  Demand *cur_ = nullptr; // the demand being encoded, for faceKey and rootOf

  // --- loops -------------------------------------------------------------
  //
  // A loop is cut at its invariants (docs/verifier.md, "Loops"). The
  // invariant is proved on entry. One arbitrary iteration is then walked
  // from any state where the invariant holds, so the goals inside are
  // proved for every iteration, and the invariant is proved again at its
  // end. After the loop, what it computes and writes is unknown except for
  // the invariant, and for a while loop the negated condition.

  template <typename OpTy>
  static llvm::SmallVector<OpTy> loopOps(mlir::Block &block) {
    llvm::SmallVector<OpTy> out;
    for (OpTy op : block.getOps<OpTy>()) out.push_back(op);
    return out;
  }

  static std::optional<contract::DecreasesOp> measureOf(mlir::func::FuncOp f) {
    for (auto m : f.getBody().front().getOps<contract::DecreasesOp>()) return m;
    return std::nullopt;
  }

  // Whether two functions are in one cycle of calls (markRecursiveGroups).
  static bool sameRecursiveGroup(mlir::func::FuncOp a, mlir::func::FuncOp b) {
    auto ga = a->getAttrOfType<mlir::IntegerAttr>("pia.recursive_group");
    auto gb = b->getAttrOfType<mlir::IntegerAttr>("pia.recursive_group");
    return ga && gb && ga.getInt() == gb.getInt();
  }

  // A measure that is not negative now and smaller next time.
  Value decreasesTerm(Value now, Value next) {
    using P = mlir::smt::BVCmpPredicate;
    if (!now || !next) return declare(boolType(), "", false);
    // A measure of the spec-only `int` is an SMT Int (#187); a bit-vector
    // one against it is read as the Int it stands for.
    bool intNow = mlir::isa<mlir::smt::IntType>(now.getType());
    bool intNext = mlir::isa<mlir::smt::IntType>(next.getType());
    if (intNow || intNext) {
      if (!intNow) now = bvToInt(now);
      if (!intNext) next = bvToInt(next);
      using IP = mlir::smt::IntPredicate;
      return andOf(create<mlir::smt::IntCmpOp>(boolType(), IP::ge, now,
                                               intConst(APInt(64, 0))),
                   create<mlir::smt::IntCmpOp>(boolType(), IP::lt, next, now));
    }
    // Nothing else, such as a `real`, is well-founded: the goal fails.
    if (!mlir::isa<mlir::smt::BitVectorType>(now.getType()) ||
        !mlir::isa<mlir::smt::BitVectorType>(next.getType()))
      return boolConst(false);
    return andOf(cmp(P::sge, now, bv(0)), cmp(P::slt, next, now));
  }

  // Whether a call may write the buffer it passes as operand `i`.
  bool callWrites(mlir::func::CallOp call, unsigned i) {
    if (!mlir::isa<ArrayType, SliceType>(call.getOperand(i).getType()))
      return false;
    auto callee = calleeOf(call);
    if (!callee)
      return true;
    // A theory's abstract function has no body, and reads its arguments.
    if (callee.isExternal() && !isAbstract(callee))
      return true;
    // An `unsafe` call may have written any buffer it was given (#55).
    if (call->hasAttr("pia.unsafe")) return true;
    auto mods = callee.getArgAttrOfType<mlir::StringAttr>(
        i, PiaDialect::getModifiersAttrName());
    return mods && (sema::hasModifier(mods.getValue(), "out") ||
                    sema::hasModifier(mods.getValue(), "inout"));
  }

  // The tracked buffers that the ops inside `loop` store to or pass to a
  // call that may write them.
  // The buffers a loop writes. With `heldOnly`, a buffer whose only
  // stores move linear elements out of their slots goes there instead:
  // such a store is of the value read, so only its slots' states change.
  llvm::SmallVector<Value>
  writtenBuffers(Operation *loop, llvm::DenseSet<Value> *heldOnly = nullptr) {
    llvm::SetVector<Value> out;
    llvm::SetVector<Value> movedOut;
    llvm::DenseSet<Value> stored;
    loop->walk([&](Operation *op) {
      if (auto st = mlir::dyn_cast<StoreOp>(op)) {
        if (heldOnly && movesOwner(st) && st->hasAttr("pia.moved_out"))
          movedOut.insert(rootOf(st.getBuffer()));
        else
          out.insert(rootOf(st.getBuffer()));
        stored.insert(rootOf(st.getBuffer()));
      }
      if (auto cp = mlir::dyn_cast<CopyOp>(op)) {
        out.insert(rootOf(cp.getDst()));
        stored.insert(rootOf(cp.getDst()));
      }
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
        for (unsigned i = 0; i < call.getNumOperands(); ++i)
          if (callWrites(call, i)) {
            out.insert(rootOf(call.getOperand(i)));
            if (callStores(call, i))
              stored.insert(rootOf(call.getOperand(i)));
          }
      // A collective in a loop of a spread's body lets the other
      // iterations' writes in (ADR 0086), so the loop changes the buffer.
      if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op);
          h && !h->hasAttr("pia.from_start") && !passedOn(h)) {
        out.insert(rootOf(h.getBuffer()));
        if (!h->hasAttr("pia.lent") || h->hasAttr("pia.cells"))
          stored.insert(rootOf(h.getBuffer()));
      }
    });
    addSources(loop, out, stored);
    // A write to bytes or through a face writes the others too (ADR 0130).
    for (Value b : llvm::SmallVector<Value>(out.begin(), out.end())) {
      Value bytes = b;
      if (auto f = faces_.find(b); f != faces_.end())
        bytes = f->second.bytes;
      out.insert(bytes);
      for (Value key : facesOfBytes_.lookup(bytes))
        out.insert(key);
    }
    llvm::SmallVector<Value> tracked;
    for (Value b : out)
      if (arrays_.count(b)) tracked.push_back(b);
    for (Value b : movedOut)
      if (!out.contains(b) && arrays_.count(b))
        heldOnly->insert(b);
    return tracked;
  }

  // Whether a call may store to the memory of its operand `i`, as far as
  // the callee's own code says. An `inout` record is handed back with new
  // contents (callWrites) whether or not the callee stores to the slices in
  // it: a step of an iterator moves its cursor and only reads its source,
  // so another name for that source reads what it did. A callee whose code
  // is not here, or is only a contract, may store to it.
  bool callStores(mlir::func::CallOp call, unsigned i) {
    if (!callWrites(call, i))
      return false;
    mlir::func::FuncOp f = calleeOf(call);
    if (f && f.getArgAttr(i, "pia.stores_nothing") &&
        mlir::isa<SliceType>(call.getOperand(i).getType()))
      return false;
    if (!f || call->hasAttr("pia.unsafe") || f.isExternal() ||
        f->hasAttr(PiaDialect::getImportAttrName()) ||
        f->hasAttr("pia.extern") || f->hasAttr("pia.proxy") ||
        f->hasAttr("pia.reference") || f->hasAttr("pia.requirement"))
      return true;
    // A recursive call, met while its callee is being read, may store. The
    // answers found on the way depend on where the search began, so only
    // the first question's is shared: it is the same in every run.
    bool first = stores_.empty();
    if (first)
      if (std::optional<bool> known = scan_.stores.find({f, i}))
        return *known;
    auto [it, fresh] = stores_.try_emplace({f, i}, true);
    if (!fresh)
      return it->second;
    bool stores = storesTo(f.getArgument(i));
    stores_[{f, i}] = stores;
    if (first) {
      scan_.stores.add({f, i}, stores);
      stores_.clear();
    }
    return stores;
  }
  // The answers of the search under way.
  llvm::DenseMap<std::pair<Operation *, unsigned>, bool> stores_;

  // Whether the code that reads `b`, or a view of it, may store to it.
  bool storesTo(Value b) {
    llvm::DenseSet<Value> seen;
    llvm::SmallVector<Value> todo{b};
    auto follow = [&](mlir::ValueRange values) {
      llvm::copy_if(values, std::back_inserter(todo), [](Value v) {
        return mlir::isa<ArrayType, SliceType>(v.getType());
      });
    };
    while (!todo.empty()) {
      Value v = todo.pop_back_val();
      if (!seen.insert(v).second)
        continue;
      for (mlir::OpOperand &use : v.getUses()) {
        Operation *u = use.getOwner();
        if (auto call = mlir::dyn_cast<mlir::func::CallOp>(u)) {
          if (callStores(call, use.getOperandNumber()))
            return true;
          follow(call.getResults());
        } else if (u->hasTrait<mlir::OpTrait::IsTerminator>()) {
          if (Operation *outer = u->getParentOp();
              !mlir::isa<mlir::func::FuncOp>(outer)) {
            follow(outer->getResults());
            for (mlir::Region &region : outer->getRegions())
              follow(region.getArguments());
          }
        } else if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(u)) {
          follow(u->getResults());
          for (mlir::Region &region : u->getRegions())
            follow(region.getArguments());
        } else if (mlir::isa<SliceOp>(u)) {
          follow(u->getResults());
        } else if (auto copy = mlir::dyn_cast<CopyOp>(u);
                   copy && copy.getDst() != v) {
          continue; // read
        } else if (!mlir::isa<LoadOp, LenOp, contract::OldOp>(u)) {
          return true; // a store, an address, or an op not known here
        }
      }
    }
    return false;
  }

  // Adds the buffers from before `loop` that a buffer written in it may be:
  // what a loop carries started as one, an `if` yields one of its
  // branches', and a call may hand back the slice it was given.
  // Only for a buffer in `stored`: one a call hands back without a store to it
  // is new, but its memory is as it was (callStores).
  void addSources(Operation *loop, llvm::SetVector<Value> &out,
                  const llvm::DenseSet<Value> &stored) {
    llvm::SmallVector<Value> todo;
    llvm::copy_if(out, std::back_inserter(todo),
                  [&](Value b) { return stored.contains(b); });
    llvm::DenseSet<Value> seen;
    auto add = [&](mlir::ValueRange from) {
      for (Value v : from)
        if (mlir::isa<ArrayType, SliceType>(v.getType()))
          todo.push_back(rootOf(v));
    };
    while (!todo.empty()) {
      Value b = todo.pop_back_val();
      if (!seen.insert(b).second)
        continue;
      if (arrays_.count(b) && !out.contains(b) &&
          (faces_.count(b) || usedAfter(b, loop)))
        out.insert(b);
      if (auto f = faces_.find(b); f != faces_.end()) {
        todo.push_back(f->second.bytes);
        continue;
      }
      if (auto it = aliasOf_.find(b); it != aliasOf_.end())
        for (const Alias &a : it->second)
          todo.append(a.roots.begin(), a.roots.end());
      Operation *def = b.getDefiningOp();
      if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(b))
        def = arg.getOwner()->getParentOp();
      if (auto f = mlir::dyn_cast_or_null<mlir::scf::ForOp>(def)) {
        add(f.getInitArgs());
        add(f.getBody()->getTerminator()->getOperands());
      } else if (auto w = mlir::dyn_cast_or_null<mlir::scf::WhileOp>(def)) {
        add(w.getInits());
        add(w.getConditionOp().getArgs());
        add(w.getYieldOp()->getOperands());
      } else if (auto i = mlir::dyn_cast_or_null<mlir::scf::IfOp>(def)) {
        unsigned k = mlir::cast<mlir::OpResult>(b).getResultNumber();
        add(i.thenYield().getOperand(k));
        if (!i.getElseRegion().empty())
          add(i.elseYield().getOperand(k));
      } else if (auto call = mlir::dyn_cast_or_null<mlir::func::CallOp>(def)) {
        if (mlir::isa<SliceType>(b.getType()))
          if (Value from = threadedFrom(
                  call, mlir::cast<mlir::OpResult>(b).getResultNumber()))
            add(from);
      }
    }
  }

  // Records that each buffer in `now`, which `loop` carries or hands on,
  // may be one the loop started from.
  void noteCarried(mlir::ValueRange now, mlir::ValueRange inits,
                   Operation *loop) {
    for (Value b : now)
      if (mlir::isa<ArrayType, SliceType>(b.getType()))
        aliasOf_.erase(b);
    for (auto [j, init] : llvm::enumerate(inits)) {
      if (!mlir::isa<ArrayType, SliceType>(init.getType()))
        continue;
      Value root = rootOf(init);
      bool twice = false;
      for (auto [k, other] : llvm::enumerate(inits))
        twice |= k != j && mlir::isa<ArrayType, SliceType>(other.getType()) &&
                 rootOf(other) == root;
      for (Value b : now)
        if (b.getType() == init.getType())
          noteAlias(b, Value(), init, mlir::isa<ArrayType>(b.getType()), loop,
                    twice);
    }
  }

  void havocBuffers(llvm::ArrayRef<Value> buffers,
                    const llvm::DenseSet<Value> &heldOnly = {}) {
    for (Value b : buffers) havocArray(b);
    // Their contents stay; which slots are full is any.
    for (Value b : inProgramOrder(heldOnly)) {
      Value held = heldOf(b);
      innerLengths_[b] = declare(held.getType(), "", false);
      slotsChanged(b);
    }
  }

  // A predicate that cannot be encoded is an unknown bool, so a goal on it
  // fails and assuming it assumes nothing.
  Value demandPredicate(Value p, Demand &d) {
    if (Value t = demand(p, d)) return t;
    return declare(boolType(), "", false);
  }

  // A loop invariant to prove on entry. Its loads are terms of their own,
  // with no range fact as a load in code has, so the goal assumes each
  // element it reads is in its type's range, as any buffer a program can
  // hold is: `wave.[0] >= 0` holds for a [u32]. Only outside quantifiers,
  // where the read names no bound variable; the goal gains facts and loses
  // none, so no invariant that proved stops proving. After an iteration
  // the invariant assumed before it already bounds what it reads, and the
  // extra facts made those goals cost more (Huffman.pia, +46%).
  bool clampLoads_ = false;
  // The arrays an axiom's quantifier binds for its buffer parameters.
  llvm::DenseSet<Value> axiomArrays_;
  int clampDepth_ = 0;
  llvm::SmallVector<Value> loadRanges_;

  // A load in a quantifier's body names a bound variable, so it gets no
  // range fact where it is read, as a load in code does: `forall (k in
  // 0..n). 0 <= pos.[k]` failed for a [usize] (#330). Every element a
  // buffer holds is in its type's range, so a `forall` that is the goal
  // assumes it of each element its body reads. Only as the goal: an
  // assumed `forall` with those hypotheses would say nothing of an element
  // whose range the query never states, and a fact for every element of
  // every array read made some proofs four times as costly. So each
  // `forall` has a second encoding, its goal version (goalVersion_), which
  // goal() negates in place of the plain one. bodyLoadBlock_ is the body
  // of the quantifier collecting the loads read in it; a nested one
  // collects its own.
  mlir::Block *bodyLoadBlock_ = nullptr;
  // How much of its range an element needs: none where it is only tested
  // for equality, whose answer its range cannot change; only its lower
  // bound, 0, where it is unsigned and only compared, since its upper
  // bound matters where arithmetic on it could pass the bit-vector's
  // width, as `pos.[k] + 1` can. With both bounds on every element, a B+
  // tree precondition (BtreeInsert.pia's routes_by) timed out, and with
  // them on equalities Linalg's matmul cost 5x as much.
  Value elementRange(LoadOp ld, Value x, IntType it) {
    auto compared = [&](bool equality) {
      return llvm::all_of(ld->getUsers(), [&](Operation *u) {
        auto c = mlir::dyn_cast<CmpOp>(u);
        return c && (!equality || c.getPredicate() == CmpPredicate::eq ||
                     c.getPredicate() == CmpPredicate::ne);
      });
    };
    if (compared(true))
      return Value();
    if (it.getLo().isZero() && compared(false))
      return cmp(mlir::smt::BVCmpPredicate::sle, bv(0), x);
    return inRange(x, it);
  }
  // Whether a load is an argument of a call. A callee's postcondition
  // quantifies over its parameter's type, `forall (x : usize). p a x = old
  // (p a x)`, so it says nothing of an element out of that range: after an
  // iteration, such an element needs its range to meet the frame, where
  // one only compared or computed with is bounded by the invariant assumed
  // before the iteration (#1111).
  static bool feedsCall(LoadOp ld) {
    return llvm::any_of(ld->getUsers(), [](Operation *u) {
      return mlir::isa<mlir::func::CallOp>(u);
    });
  }
  // Whether a load is an index of another access, as `es.[i]` is in
  // `turn.[es.[i]]`, through arithmetic too.
  static bool feedsIndex(LoadOp ld) {
    llvm::SmallVector<Operation *> work{ld};
    llvm::DenseSet<Operation *> seen;
    while (!work.empty())
      for (Operation *u : work.pop_back_val()->getUsers()) {
        if (mlir::isa<ToIndexOp>(u))
          return true;
        if (mlir::isa<AddOp, SubOp, MulOp, ConvertOp>(u) &&
            seen.insert(u).second)
          work.push_back(u);
      }
    return false;
  }
  // The loads under a quantifier that are indices, counted as they are
  // encoded: showByBody is for a spec whose body has one.
  unsigned indexLoads_ = 0;
  llvm::SmallVector<Value> bodyLoadRanges_;
  llvm::DenseMap<Value, Value> goalVersion_;
  llvm::DenseMap<Value, Value> plainVersion_; // goalVersion_ reversed
  // Whether a goal shows its specs by their bodies (showByBody). Where it
  // does not, the bools whose goal versions would have, and whether the
  // goal is one of them.
  bool showBodies_ = true;
  llvm::DenseSet<Value> unshown_;
  bool leftUnshown_ = false;

  // Erases an op of the query, and forgets the goal versions in it or of
  // it, so that no later op at the same address finds a stale one.
  void eraseTerm(Operation *op) {
    op->walk([&](Operation *in) {
      for (Value r : in->getResults()) {
        if (Value g = goalVersion_.lookup(r)) {
          plainVersion_.erase(g);
          goalVersion_.erase(r);
        }
        if (Value q = plainVersion_.lookup(r)) {
          goalVersion_.erase(q);
          plainVersion_.erase(r);
        }
        unshown_.erase(r);
      }
    });
    op->erase();
  }
  // An invariant after an iteration is a goal version that assumes the
  // range only of the elements it passes to calls (feedsCall), as it keeps
  // its loads unclamped (demandInvariant): the invariant assumed before the
  // iteration already says what it needs of the elements it compares or
  // computes with, and their ranges made those goals cost ten times as
  // much (sediment_order.pia's offsets).
  bool afterIteration_ = false;
  // Walking a block a second time, as a loop's condition after the loop:
  // its goals are assumed, not asked again.
  bool replay_ = false;

  // `t` as a goal: each `forall` in it where it is not negated is its goal
  // version, and so is each application of a spec function with one in its
  // body (showByBody).
  Value goalTerm(Value t) {
    if (Value g = goalVersion_.lookup(t))
      return g;
    Operation *def = t.getDefiningOp();
    if (auto i = mlir::dyn_cast_or_null<mlir::smt::ImpliesOp>(def)) {
      Value c = goalTerm(i.getRhs());
      return c == i.getRhs() ? t : implies(i.getLhs(), c);
    }
    if (mlir::isa_and_nonnull<mlir::smt::AndOp, mlir::smt::OrOp>(def)) {
      llvm::SmallVector<Value> parts;
      bool changed = false;
      for (Value o : def->getOperands()) {
        parts.push_back(goalTerm(o));
        changed = changed || parts.back() != o;
      }
      if (!changed)
        return t;
      if (mlir::isa<mlir::smt::AndOp>(def))
        return create<mlir::smt::AndOp>(boolType(), parts);
      return create<mlir::smt::OrOp>(boolType(), parts);
    }
    return t;
  }

  // Whether goalTerm visits a term of `t` that `is` holds of.
  static bool goalHas(Value t, llvm::function_ref<bool(Value)> is) {
    if (is(t))
      return true;
    Operation *def = t.getDefiningOp();
    if (auto i = mlir::dyn_cast_or_null<mlir::smt::ImpliesOp>(def))
      return goalHas(i.getRhs(), is);
    if (mlir::isa_and_nonnull<mlir::smt::AndOp, mlir::smt::OrOp>(def))
      return llvm::any_of(def->getOperands(),
                          [&](Value o) { return goalHas(o, is); });
    return false;
  }
  bool hasUnshown(Value t) const {
    return !unshown_.empty() &&
           goalHas(t, [&](Value v) { return unshown_.contains(v); });
  }

  // Erases `root`, which nothing uses, and each op of the same block that
  // nothing uses once it is gone: the goal version's terms in the plain
  // encoding, and the plain ones in the goal version.
  void dropFrom(Value root) {
    Operation *top = root.getDefiningOp();
    mlir::Block *block = top->getBlock();
    llvm::SmallVector<Operation *> work{top};
    while (!work.empty()) {
      Operation *o = work.pop_back_val();
      if (!o->use_empty())
        continue;
      llvm::SmallVector<Operation *> operands;
      for (Value v : o->getOperands())
        if (Operation *def = v.getDefiningOp();
            def && def->getBlock() == block && !llvm::is_contained(work, def) &&
            !llvm::is_contained(operands, def))
          operands.push_back(def);
      eraseTerm(o);
      work.append(operands);
    }
  }
  Value demandInvariant(Value p, Demand &d, Value &plain) {
    bool saved = clampLoads_;
    int savedDepth = clampDepth_;
    auto savedRanges = std::move(loadRanges_);
    loadRanges_.clear();
    clampLoads_ = true;
    clampDepth_ = quantifierDepth_;
    Value t = demandPredicate(p, d);
    clampLoads_ = saved;
    clampDepth_ = savedDepth;
    plain = t;
    if (t)
      for (Value r : loadRanges_)
        t = implies(r, t);
    loadRanges_ = std::move(savedRanges);
    return t;
  }

  // How a HavocOthersOp shares a buffer's cells between a spread's
  // iterations, in terms of the cells of its root: the buffer may be a
  // view, whose cell `k` is the root's cell `start + k`, and so may the
  // owner array (#1688). A whole buffer has no `start`.
  struct Shares {
    Value start, len;        // the view's first cell in its root, its length
    Value owner, ownerStart; // the owner array's contents, and its view
    // A tile's (#76): where the first starts, its size, and what is added
    // to a cell to give its iteration; each null when it changes nothing.
    Value base, size, lead;
    Value first, end; // of the tile nameTile names

    // Whether iteration `i` owns cell `i`, or `owner.[i]`, of the root.
    bool whole() const {
      return !start && !ownerStart && !base && !size && !lead;
    }

    // Whether an iteration owns a tile (#76).
    bool tiled() const { return base || size || lead; }

    // Whether the root's cell `c` is in the view; null when it always is.
    Value inView(Encoder &v, Value c) const {
      using P = mlir::smt::BVCmpPredicate;
      if (!start)
        return {};
      Value k = v.bvBin("sub", c, start);
      return v.andOf(v.cmp(P::sge, k, v.bv(0)), v.cmp(P::slt, k, len));
    }

    // Whether an iteration of `from .. to` owns the root's cell `c`. The
    // products are exact: a tile's size is multiplied by the loop variable
    // in the body too, so the encoding is wide enough (encodingWidth).
    Value ownedIn(Encoder &v, Value c, Value from, Value to) const {
      using P = mlir::smt::BVCmpPredicate;
      Value k = size ? v.fromView(*this, c) : iterationOf(v, c);
      // The number of a tile of a constant size is a term that a goal about
      // one cell needs, to use what the spread says of each tile.
      if (size && size.getDefiningOp<mlir::smt::BVConstantOp>()) {
        k = v.bvBin("sdiv", k, size);
        return v.andOf(v.cmp(P::sge, v.fromView(*this, c), v.bv(0)),
                       v.andOf(v.cmp(P::sle, from, k), v.cmp(P::slt, k, to)));
      }
      if (size) {
        from = v.bvBin("mul", size, from);
        to = v.bvBin("mul", size, to);
      }
      return v.andOf(v.cmp(P::sle, from, k), v.cmp(P::slt, k, to));
    }

    // Names the ends of the tile of iteration `iv`, for `owns`: a product
    // under a quantifier makes every goal beside it slow, and a size that is
    // not a constant makes it a nonlinear one.
    void nameTile(Encoder &v, Value iv) {
      if (!size)
        return;
      Value from = v.bvBin("mul", size, iv);
      Value to = v.bvBin("add", from, size);
      if (!size.getDefiningOp<mlir::smt::BVConstantOp>())
        for (Value *end : {&from, &to}) {
          Value named = v.declare(v.bvType(), "", false);
          v.definitions_.emplace_back(named, v.assertTerm(v.eq(named, *end)));
          *end = named;
        }
      first = from;
      end = to;
    }

    // Whether iteration `iv`, that of nameTile, owns the root's cell `c`.
    Value owns(Encoder &v, Value c, Value iv) const {
      using P = mlir::smt::BVCmpPredicate;
      if (!size)
        return v.eq(iterationOf(v, c), iv);
      Value k = v.fromView(*this, c);
      return v.andOf(v.cmp(P::sle, first, k), v.cmp(P::slt, k, end));
    }

    // The iteration that owns the root's cell `c`, without a tile's size.
    Value iterationOf(Encoder &v, Value c) const {
      Value k = v.fromView(*this, c);
      if (lead)
        k = v.bvBin("add", k, lead);
      if (!owner)
        return k;
      if (ownerStart)
        k = v.bvBin("add", ownerStart, k);
      auto ot = mlir::cast<mlir::smt::ArrayType>(owner.getType());
      return v.create<mlir::smt::ArraySelectOp>(ot.getRangeType(), owner, k);
    }
  };

  // The root's cell `c` counted from the view's start and the first tile's.
  Value fromView(const Shares &s, Value c) {
    for (Value from : {s.start, s.base})
      if (from)
        c = bvBin("sub", c, from);
    return c;
  }

  // Null when a buffer is not tracked cell by cell, as a cast view is not.
  std::optional<Shares> sharesOf(contract::HavocOthersOp h) {
    Shares out;
    // Where a view starts in its root; null for a whole buffer.
    auto startOf = [&](Value b, Value &start) {
      Value root = rootOf(b);
      if (same(b) == root)
        return true;
      if (!arrays_.count(root) || faces_.count(root))
        return false;
      start = elementIndex(b, bv(0), views_);
      return bool(start);
    };
    if (!startOf(h.getBuffer(), out.start))
      return std::nullopt;
    if (out.start && !(out.len = lengths_.lookup(h.getBuffer())))
      return std::nullopt;
    if (h.getOwner()) {
      out.owner = arrays_.lookup(rootOf(h.getOwner()));
      if (!out.owner || !startOf(h.getOwner(), out.ownerStart))
        return std::nullopt;
    }
    for (auto [given, into] :
         {std::pair{h.getBase(), &out.base}, std::pair{h.getSize(), &out.size},
          std::pair{h.getLead(), &out.lead}})
      if (given && !(*into = term(given)))
        return std::nullopt;
    return out;
  }

  // After a spread over lo .. hi: an iteration writes only the cells it
  // owns, so every cell of a written buffer that no iteration of the range
  // owns holds what it held before the loop. Without this, a spread over
  // part of a buffer would lose the rest of it (ADR 0068, section 9). The
  // spread's own HavocOthersOps at the start of the body name each written
  // buffer, or view of one, and its owner array. A buffer written through
  // several views keeps the cells that no view gives to an iteration.
  void keepUnowned(mlir::Block &body, Value lb, Value ub,
                   const llvm::DenseMap<Value, Value> &before) {
    using P = mlir::smt::BVCmpPredicate;
    llvm::MapVector<Value, llvm::SmallVector<std::optional<Shares>>> written;
    for (Operation &op : body) {
      auto h = mlir::dyn_cast<contract::HavocOthersOp>(op);
      if (h && h->hasAttr("pia.from_start"))
        written[rootOf(h.getBuffer())].push_back(sharesOf(h));
    }
    for (const auto &entry : written) {
      Value root = entry.first;
      const auto &views = entry.second;
      Value cur = arrays_.lookup(root), old = before.lookup(root);
      Value len = lengths_.lookup(root);
      if (!cur || !old || !len || llvm::is_contained(views, std::nullopt))
        continue;
      auto at = mlir::cast<mlir::smt::ArrayType>(cur.getType());
      assume(forallIndex([&](Value c) {
        Value in = andOf(cmp(P::sge, c, bv(0)), cmp(P::slt, c, len));
        Value kept = in;
        for (const std::optional<Shares> &view : views) {
          Value owned = view->ownedIn(*this, c, lb, ub);
          kept = andOf(kept, notOf(andIf(view->inView(*this, c), owned)));
        }
        return implies(
            kept,
            eq(create<mlir::smt::ArraySelectOp>(at.getRangeType(), cur, c),
               create<mlir::smt::ArraySelectOp>(at.getRangeType(), old, c)));
      }));
    }
  }

  // `a && b`, where a null `a` says nothing.
  Value andIf(Value a, Value b) { return a ? andOf(a, b) : b; }

  // Whether a loop bound can be negative: only a signed `for` bound can.
  static bool mayBeNegative(Value bound) {
    auto t = bound.getDefiningOp<ToIndexOp>();
    if (!t)
      return false;
    return valueRange(t.getInput()).first.isNegative();
  }

  // A buffer a loop carries is a new one in an arbitrary iteration, whose
  // contents and length the invariants say what they know of. A fixed
  // array's length is its type's, whatever the body did to it (#1756).
  void freshBuffer(Value b) {
    Type sort = sortOf(b.getType());
    if (!sort)
      return;
    arrays_[b] = declare(sort, "", false);
    if (auto a = mlir::dyn_cast<ArrayType>(b.getType())) {
      lengths_[b] = bv(APInt(64, a.getLength()));
    } else {
      Value len = declare(bvType(), "", false);
      assertTerm(inRange(len, indexRange()));
      lengths_[b] = len;
    }
    if (holdsSlices(b.getType()))
      innerLengths_[b] = declare(
          mlir::smt::ArrayType::get(ctx_, bvType(), bvType()), "", false);
  }

  bool stepFor(mlir::scf::ForOp forOp) {
    using P = mlir::smt::BVCmpPredicate;
    Value lb = term(forOp.getLowerBound()), ub = term(forOp.getUpperBound());
    Value st = term(forOp.getStep());
    llvm::SmallVector<Value> inits;
    // A buffer a loop carries, such as the memory of an allocator it
    // passes on from call to call, has no term: it is tracked by its
    // contents and length, which `at` reads from the value carried.
    auto isBuffer = [](Value v) {
      return mlir::isa<ArrayType, SliceType>(v.getType());
    };
    for (Value v : forOp.getInitArgs()) {
      inits.push_back(term(v));
      if (isBuffer(v) && arrays_.count(v) && lengths_.count(v))
        inits.back() = bv(0); // a placeholder: buffers are not terms
    }
    if (!lb || !ub || !st || llvm::is_contained(inits, Value()))
      return skipLoop(forOp);
    mlir::Block &body = *forOp.getBody();
    auto invariants = loopOps<contract::InvariantOp>(body);
    auto measures = loopOps<contract::DecreasesOp>(body);
    auto stepConst = forOp.getStep().getDefiningOp<mlir::arith::ConstantIndexOp>();
    if (!stepConst) {
      bool nonzero = false;
      if (auto t = forOp.getStep().getDefiningOp<ToIndexOp>()) {
        Interval r = valueRange(t.getInput());
        nonzero = r.first.sgt(APInt(192, 0)) || r.second.slt(APInt(192, 0));
      }
      goal(ObligationKind::nonzero, forOp, "the step is not zero",
           notOf(eq(st, bv(0))), nonzero);
      if (done_) return false;
    }
    // The values the body's arguments take at iteration `i`: `carried`
    // are their terms, and `from` the values they come from, whose
    // buffers' contents and lengths a carried buffer has.
    auto at = [&](Value i, llvm::ArrayRef<Value> carried,
                  mlir::ValueRange from) {
      Demand d;
      d.values[forOp.getInductionVar()] = i;
      if (maybeOutsideIndex(forOp.getLowerBound()) ||
          maybeOutsideIndex(forOp.getUpperBound()) ||
          maybeOutsideIndex(forOp.getStep()))
        d.computed.insert(forOp.getInductionVar());
      d.arrays = arrays_;
      d.lengths = lengths_;
      for (auto [arg, v, src] :
           llvm::zip(forOp.getRegionIterArgs(), carried, from)) {
        if (isBuffer(arg)) {
          if (Value a = arrays_.lookup(src))
            d.arrays[arg] = a;
          if (Value l = lengths_.lookup(src))
            d.lengths[arg] = l;
          // A buffer of slices brings its element lengths too, so a spec
          // of it is the same term on entry as before the loop (#965).
          if (Value l = innerLengths_.lookup(src))
            d.inner[arg] = l;
          else if (!holdsSlices(arg.getType()) && arrays_.count(src))
            // Its slots' states, so an invariant that tests them speaks
            // of the value carried, after the loop too (#1141).
            d.inner[arg] = heldOf(src);
          continue;
        }
        if (v) {
          d.values[arg] = v;
          // On a path that does not reach the loop, or its back edge, what
          // is carried may be outside its type (#1843).
          // The invariant is proved, and what it calls is unfolded, on that
          // path: guarded by it, a call of the invariant's is the term the
          // body's own calls are, where the value held to its type is
          // another (#1881). A spec function's proof has no such goals.
          if (maybeOutside(src)) {
            d.computed.insert(arg);
            if (Value path = isSpecFunction(fn_) ? Value() : typedOn(src)) {
              d.onPath.insert(arg);
              d.path = path;
            }
          }
        }
      }
      // `old` inside reads the memory on entry, as it does outside.
      d.oldArrays = entryArrays_;
      d.envOutside = forOp;
      return d;
    };

    for (auto inv : invariants) {
      Demand d = at(lb, inits, forOp.getInitArgs());
      Value plain;
      Value t = demandInvariant(inv.getPredicate(), d, plain);
      assumeAs_ = plain;
      goal(ObligationKind::invariant, inv, "the loop invariant holds on entry",
           t, false);
      assumeAs_ = {};
      if (done_) return false;
    }

    // One arbitrary iteration. Its assumptions hold under a fresh guard, so
    // they say nothing about the code after the loop.
    auto beforeArrays = arrays_;
    // A spread's iteration starts with its own cells as they were before
    // the loop (ADR 0060): no other iteration writes them.
    if (forOp->hasAttr("pia.spread"))
      spreadBefore_ = beforeArrays;
    llvm::DenseSet<Value> heldOnly;
    auto written = writtenBuffers(forOp, &heldOnly);
    Value i = declare(bvType(), "", false);
    if (forOp->hasAttr("pia.spread") && target_ >= 0)
      spreadStart_[i] = i.getDefiningOp();
    Value iteration = andOf(declare(boolType(), "", false),
                            andOf(cmp(P::sle, lb, i), cmp(P::slt, i, ub)));
    if (!stepConst || stepConst.value() != 1)
      iteration = andOf(iteration,
                        eq(bvBin("srem", bvBin("sub", i, lb), st), bv(0)));
    pc_.push_back(iteration);
    ++statementGuards_;
    env_[forOp.getInductionVar()] = i;
    for (Value arg : forOp.getRegionIterArgs())
      if (auto v = havoc(arg.getType()))
        env_[arg] = *v;
    for (Value arg : forOp.getRegionIterArgs())
      if (isBuffer(arg))
        freshBuffer(arg);
    noteCarried(forOp.getRegionIterArgs(), forOp.getInitArgs(), forOp);
    havocBuffers(written, heldOnly);
    // Recognize unit-step additive float reductions under `@fp(reassoc)`
    // (ADR 0038, step 4): an f32/f64 iter_arg initialized to 0.0 whose only
    // runtime use in the body is `s + term` (or `s - term`) yielded back.
    auto savedReductions = reassocReductions_;
    if (floatReals_ && stepConst && stepConst.value() == 1) {
      Operation *termOp = body.getTerminator();
      bool lbIsZero = false;
      if (auto c = lb.getDefiningOp<mlir::smt::BVConstantOp>())
        lbIsZero = c.getValue().getValue().isZero();
      Value tripCount;
      for (auto [idx, arg] : llvm::enumerate(forOp.getRegionIterArgs())) {
        if (!mlir::isa<mlir::FloatType>(arg.getType()))
          continue;
        auto initC =
            forOp.getInitArgs()[idx].getDefiningOp<mlir::arith::ConstantOp>();
        if (!initC)
          continue;
        auto initF = mlir::dyn_cast<mlir::FloatAttr>(initC.getValue());
        if (!initF || !initF.getValue().isZero())
          continue;
        if (idx >= termOp->getNumOperands())
          continue;
        Value yielded = termOp->getOperand(idx);
        Operation *redOp = yielded.getDefiningOp();
        if (!redOp || redOp->getBlock() != &body || !hasReassoc(redOp) ||
            !mlir::isa<mlir::arith::AddFOp, mlir::arith::SubFOp>(redOp))
          continue;
        unsigned accIdx = 2;
        bool isSub = mlir::isa<mlir::arith::SubFOp>(redOp);
        if (redOp->getOperand(0) == arg)
          accIdx = 0;
        else if (!isSub && redOp->getOperand(1) == arg)
          accIdx = 1;
        else
          continue;
        bool cleanArg = true;
        for (mlir::OpOperand &u : arg.getUses()) {
          if (u.getOwner() == redOp)
            continue;
          if (!isGhostOp(u.getOwner())) {
            cleanArg = false;
            break;
          }
        }
        bool cleanYield = true;
        for (mlir::OpOperand &u : yielded.getUses()) {
          if (u.getOwner() == termOp && u.getOperandNumber() == idx)
            continue;
          if (!isGhostOp(u.getOwner())) {
            cleanYield = false;
            break;
          }
        }
        if (cleanArg && cleanYield) {
          if (!tripCount)
            tripCount = toReal(bvToInt(lbIsZero ? ub : bvBin("sub", ub, lb)));
          reassocReductions_[redOp] = {tripCount, accIdx, isSub};
        }
      }
    }
    llvm::SmallVector<Value> yields;
    bool ok = walkBlock(body, &yields);
    reassocReductions_ = std::move(savedReductions);
    if (ok) {
      Value next = bvBin("add", i, st);
      for (auto inv : invariants) {
        Demand d = at(next, yields, body.getTerminator()->getOperands());
        afterIteration_ = true;
        goal(ObligationKind::invariant, inv,
             "the loop invariant holds after each iteration",
             demandPredicate(inv.getPredicate(), d), false);
        afterIteration_ = false;
        if (done_) break;
      }
      for (auto m : measures) {
        if (done_) break;
        Demand d = at(next, yields, body.getTerminator()->getOperands());
        goal(ObligationKind::decreases, m, "the measure decreases",
             decreasesTerm(term(m.getMeasure()), demand(m.getMeasure(), d)),
             false);
      }
    }
    pc_.pop_back();
    --statementGuards_;
    if (!ok || done_) return false;

    // After the loop: `i` has passed `ub` by less than one step, or the
    // loop never ran.
    arrays_ = beforeArrays;
    havocBuffers(written, heldOnly);
    if (forOp->hasAttr("pia.spread"))
      keepUnowned(body, lb, ub, beforeArrays);
    llvm::SmallVector<Value> results;
    for (Value r : forOp.getResults()) {
      if (isBuffer(r))
        freshBuffer(r);
      auto v = havoc(r.getType());
      if (v) env_[r] = *v;
      results.push_back(v ? *v : Value());
    }
    noteCarried(forOp.getResults(), forOp.getInitArgs(), forOp);
    Value exit = declare(bvType(), "", false);
    Value ran = cmp(P::slt, lb, ub);
    assume(implies(notOf(ran), eq(exit, lb)));
    // `exit - ub < st` wraps when `ub` is negative and `exit` large, which
    // leaves `exit` unbounded (#888), so a loop whose upper bound can be
    // negative says `exit < ub + st`, which cannot wrap since the bounds
    // fit in 64 bits. Other loops keep the query they had.
    Value past = mayBeNegative(forOp.getUpperBound())
                     ? cmp(P::slt, exit, bvBin("add", ub, st))
                     : cmp(P::slt, bvBin("sub", exit, ub), st);
    assume(implies(
        ran, andOf(andOf(cmp(P::sge, exit, ub), past),
                   eq(bvBin("srem", bvBin("sub", exit, lb), st), bv(0)))));
    // With a step of one that is `exit = ub`, said outright in a function
    // with a cost bound (ADR 0062): its bounds multiply loop variables, as
    // in `spent iterations <= i * m`, and Z3 bit-blasts two products it
    // cannot tell are equal rather than derive `exit = ub` first. Other
    // functions keep the query they had.
    if (stepConst && stepConst.value() == 1 &&
        (fn_->hasAttr("pia.costs") || floatReals_)) {
      // When the bounds' ranges say the loop cannot run backwards, as in
      // `0..n`, it is `exit = ub` whether or not the loop ran, which Z3
      // substitutes.
      auto range = [](Value index) -> std::optional<Interval> {
        if (auto t = index.getDefiningOp<ToIndexOp>())
          return valueRange(t.getInput());
        return std::nullopt;
      };
      auto lr = range(forOp.getLowerBound()), ur = range(forOp.getUpperBound());
      if (lr && ur && ur->first.sge(lr->second))
        assume(eq(exit, ub));
      else
        assume(implies(ran, eq(exit, ub)));
    }
    for (auto inv : invariants) {
      Demand d = at(exit, results, forOp.getResults());
      if (Value p = demand(inv.getPredicate(), d))
        assumeInvariant(inv, p);
    }
    return true;
  }

  bool stepWhile(mlir::scf::WhileOp w) {
    // A buffer the loop carries, such as a record's lease that the body
    // changes, has no term: it is tracked by its contents and lengths, as
    // in stepFor (#963).
    auto isBuffer = [](Value v) {
      return mlir::isa<ArrayType, SliceType>(v.getType());
    };
    llvm::SmallVector<Value> inits;
    for (Value v : w.getInits()) {
      inits.push_back(term(v));
      if (isBuffer(v) && arrays_.count(v) && lengths_.count(v))
        inits.back() = bv(0); // a placeholder: buffers are not terms
    }
    if (llvm::is_contained(inits, Value())) return skipLoop(w);
    mlir::Block &before = w.getBefore().front();
    mlir::Block &after = w.getAfter().front();
    auto cond = mlir::cast<mlir::scf::ConditionOp>(before.getTerminator());
    auto invariants = loopOps<contract::InvariantOp>(before);
    auto measures = loopOps<contract::DecreasesOp>(before);
    // The values of the condition region's arguments: `args` are their
    // terms, and `from` the values they come from, whose buffers'
    // contents and lengths a carried buffer has.
    auto at = [&](llvm::ArrayRef<Value> args, mlir::ValueRange from) {
      Demand d;
      d.arrays = arrays_;
      d.lengths = lengths_;
      for (auto [arg, v, src] : llvm::zip(before.getArguments(), args, from)) {
        if (isBuffer(arg)) {
          if (Value a = arrays_.lookup(src))
            d.arrays[arg] = a;
          if (Value l = lengths_.lookup(src))
            d.lengths[arg] = l;
          if (Value l = innerLengths_.lookup(src))
            d.inner[arg] = l;
          else if (!holdsSlices(arg.getType()) && arrays_.count(src))
            // Its slots' states, so an invariant that tests them speaks
            // of the value carried, after the loop too (#1141).
            d.inner[arg] = heldOf(src);
          continue;
        }
        if (v) {
          d.values[arg] = v;
          // On a path that does not reach the loop, or its back edge, what
          // is carried may be outside its type (#1843).
          // The invariant is proved, and what it calls is unfolded, on that
          // path: guarded by it, a call of the invariant's is the term the
          // body's own calls are, where the value held to its type is
          // another (#1881). A spec function's proof has no such goals.
          if (maybeOutside(src)) {
            d.computed.insert(arg);
            if (Value path = isSpecFunction(fn_) ? Value() : typedOn(src)) {
              d.onPath.insert(arg);
              d.path = path;
            }
          }
        }
      }
      // `old` inside reads the memory on entry, as it does outside.
      d.oldArrays = entryArrays_;
      d.envOutside = w;
      return d;
    };
    // A buffer passed on from `from` to `to` (the condition's arguments to
    // the body's, or to the loop's results) is the same memory.
    auto passOn = [&](Value to, Value from) {
      if (Value a = arrays_.lookup(from))
        arrays_[to] = a;
      if (Value l = lengths_.lookup(from))
        lengths_[to] = l;
      if (Value l = innerLengths_.lookup(from))
        innerLengths_[to] = l;
      else if (!holdsSlices(to.getType()) && arrays_.count(from))
        innerLengths_[to] = heldOf(from);
    };

    for (auto inv : invariants) {
      Demand d = at(inits, w.getInits());
      Value plain;
      Value t = demandInvariant(inv.getPredicate(), d, plain);
      assumeAs_ = plain;
      goal(ObligationKind::invariant, inv, "the loop invariant holds on entry",
           t, false);
      assumeAs_ = {};
      if (done_) return false;
    }

    // One arbitrary iteration: the condition from any state where the
    // invariant holds, then the body when the condition is true.
    auto beforeArrays = arrays_;
    llvm::DenseSet<Value> heldOnly;
    auto written = writtenBuffers(w, &heldOnly);
    pc_.push_back(declare(boolType(), "", false));
    ++statementGuards_;
    for (Value arg : before.getArguments())
      if (auto v = havoc(arg.getType())) env_[arg] = *v;
    for (Value arg : before.getArguments())
      if (isBuffer(arg))
        freshBuffer(arg);
    noteCarried(before.getArguments(), w.getInits(), w);
    noteCarried(after.getArguments(), w.getInits(), w);
    havocBuffers(written, heldOnly);
    llvm::SmallVector<Value> passed;
    bool ok = walkBlock(before, &passed);
    if (ok) {
      Value c = passed.empty() || !passed[0] ? declare(boolType(), "", false)
                                             : passed[0];
      llvm::SmallVector<Value> nows;
      for (auto m : measures) nows.push_back(term(m.getMeasure()));
      pc_.push_back(c);
      ++statementGuards_;
      for (auto [k, arg] : llvm::enumerate(after.getArguments())) {
        if (isBuffer(arg)) {
          passOn(arg, cond.getArgs()[k]);
          continue;
        }
        Value v = k + 1 < passed.size() ? passed[k + 1] : Value();
        if (v)
          env_[arg] = v;
        else if (auto h = havoc(arg.getType()))
          env_[arg] = *h;
      }
      llvm::SmallVector<Value> yields;
      ok = walkBlock(after, &yields);
      mlir::ValueRange yielded = after.getTerminator()->getOperands();
      if (ok) {
        for (auto inv : invariants) {
          Demand d = at(yields, yielded);
          afterIteration_ = true;
          goal(ObligationKind::invariant, inv,
               "the loop invariant holds after each iteration",
               demandPredicate(inv.getPredicate(), d), false);
          afterIteration_ = false;
          if (done_) break;
        }
        for (auto [m, now] : llvm::zip(measures, nows)) {
          if (done_) break;
          Demand d = at(yields, yielded);
          goal(ObligationKind::decreases, m, "the measure decreases",
               decreasesTerm(now, demand(m.getMeasure(), d)), false);
        }
        // Without a measure, nothing shows that the loop ends.
        if (measures.empty() && !done_)
          skipped(ObligationKind::decreases, w, "the loop terminates",
                  "it has no 'decreases' measure");
      }
      pc_.pop_back();
      --statementGuards_;
    }
    pc_.pop_back();
    --statementGuards_;
    if (!ok || done_) return false;

    // After the loop: the invariant holds and the condition is false, for
    // some final state.
    arrays_ = beforeArrays;
    havocBuffers(written, heldOnly);
    llvm::SmallVector<Value> finals;
    for (Value arg : before.getArguments()) {
      if (isBuffer(arg))
        freshBuffer(arg);
      auto v = havoc(arg.getType());
      finals.push_back(v ? *v : Value());
    }
    Demand d = at(finals, before.getArguments());
    // A condition that calls a function with effects, which `demand`
    // cannot apply as a term, is walked again in the final state, so that
    // the calls' postconditions hold of the values that end the loop
    // (#1201). Its goals were proved for any state where the invariant
    // holds, so here they are only assumed.
    llvm::SmallVector<Value> exit;
    if (needsReplay(before)) {
      for (auto [arg, v] : llvm::zip(before.getArguments(), finals))
        if (v && !isBuffer(arg))
          env_[arg] = v;
      bool wasReplay = replay_;
      replay_ = true;
      bool walked = walkBlock(before, &exit);
      replay_ = wasReplay;
      if (!walked)
        return false;
      if (!exit.empty() && exit[0])
        assume(notOf(exit[0]));
    } else {
      for (auto inv : invariants)
        if (Value p = demand(inv.getPredicate(), d))
          assumeInvariant(inv, p);
      if (Value c = demand(cond.getCondition(), d))
        assume(notOf(c));
    }
    for (auto [k, rv] :
         llvm::enumerate(llvm::zip(w.getResults(), cond.getArgs()))) {
      auto [r, v] = rv;
      if (isBuffer(r)) {
        // The condition passes a carried buffer on as it is; any other
        // buffer it computes is unknown.
        auto arg = mlir::dyn_cast<mlir::BlockArgument>(v);
        if (arg && arg.getOwner() == &before)
          passOn(r, v);
        else
          freshBuffer(r);
        continue;
      }
      Value t = k + 1 < exit.size() ? exit[k + 1] : demand(v, d);
      if (t)
        env_[r] = t;
      else if (auto h = havoc(r.getType()))
        env_[r] = *h;
    }
    noteCarried(w.getResults(), w.getInits(), w);
    return true;
  }

  // Whether a while loop's condition calls a function `demand` cannot
  // apply as a term: one with effects, whose result is a fresh value with
  // only its postcondition to say what it is.
  bool needsReplay(mlir::Block &before) {
    bool found = false;
    before.walk([&](mlir::func::CallOp call) {
      if (found || call.getNumResults() == 0 || isGhostOp(call))
        return;
      mlir::func::FuncOp callee = calleeOf(call);
      if (!callee || callee->hasAttr("pia.generic_eq") || isAbstract(callee))
        return;
      if (!call->hasAttr("pia.unsafe") &&
          (isSpecFunction(callee) || definesValue(callee) ||
           contractOnly(callee) || isPureFunction(callee)))
        return;
      found = true;
    });
    return found;
  }

  // The array a callee sees for a buffer argument: the root's own array, or
  // for a slice a fresh array of its elements.
  Value calleeArray(Value actual) {
    actual = same(actual);
    Value root = rootOf(actual);
    Value arr = arrays_.lookup(root);
    if (!arr || actual == root) return arr;
    Value off = views_.lookup(actual), len = lengths_.lookup(actual);
    if (!off || !len) return declare(arr.getType(), "", false);
    return viewArray(arr, off, len, false, strideOf(actual));
  }

  // The element lengths a callee sees for a buffer of slices (ADR 0048):
  // the root's own, or for a view of it, those of the elements it views.
  Value calleeInner(Value actual) {
    Value root = rootOf(actual);
    Value lens = innerLengths_.lookup(root);
    if (!lens || actual == root) return lens;
    Value off = views_.lookup(actual), len = lengths_.lookup(actual);
    if (!off || !len) return declare(lens.getType(), "", false);
    return viewArray(lens, off, len);
  }

  // The same for an argument of a call that a contract makes, whose length
  // is `len`: under `old`, the lengths on entry. Null when they are unknown.
  Value innerArg(Value actual, Demand &d, Value len) {
    if (auto o = actual.getDefiningOp<contract::OldOp>())
      if (d.oldArrays && o.getValue() == rootOf(o.getValue()))
        return d.oldInner ? d.oldInner->lookup(o.getValue())
                          : entryInner_.lookup(o.getValue());
    Value root = rootOf(actual);
    Value lens = d.inner.lookup(root);
    if (!lens)
      lens = innerLengths_.lookup(root);
    if (!lens || actual == root)
      return lens;
    Value off = d.views.lookup(actual);
    if (!off)
      off = views_.lookup(actual);
    return off && len ? viewArray(lens, off, len) : Value();
  }

  // Where the value of a call that only feeds contracts matters: the
  // guards of the short-circuit operators it is the right operand of, on
  // its way to the contract. `a ==> f x` is `not a || f x`, so f x is read
  // only where a holds; `a && f x` likewise, and `a || f x` where a does
  // not. The walk follows single uses only, and stops at a guard it cannot
  // encode yet, which only leaves the goal stronger (#282).
  // With `build` false it only says whether there is one: any non-null
  // value, with no term made for it.
  // A call with several results (one per field once ScalarizeRecords has
  // split a record) is read wherever any result it gives is read, so its
  // guard is the disjunction of its used results' guards, and it has none
  // if any of them has none (#1307).
  Value contractGuard(Operation *op, bool build = true) {
    if (op->getNumResults() == 1)
      return resultGuard(op->getResult(0), build);
    Value acc;
    for (Value r : op->getResults()) {
      if (r.use_empty())
        continue;
      Value g = resultGuard(r, build);
      if (!g)
        return Value();
      if (!acc)
        acc = g;
      else if (build)
        acc = orOf(acc, g);
    }
    return acc;
  }

  // The guard of one value on its way to a contract: see contractGuard.
  Value resultGuard(Value v, bool build) {
    Value acc;
    for (;;) {
      if (!v.hasOneUse()) break;
      Operation *u = *v.getUsers().begin();
      bool isOr = mlir::isa<mlir::arith::OrIOp>(u);
      if ((isOr || mlir::isa<mlir::arith::AndIOp>(u)) && u->getOperand(1) == v &&
          u->getOperand(0) != v) {
        // `a ==> b` negates a after the call is walked, so `not a` is
        // read through to a.
        Value l = u->getOperand(0);
        bool negated = false;
        if (auto x = l.getDefiningOp<mlir::arith::XOrIOp>())
          if (auto c = x.getRhs().getDefiningOp<mlir::arith::ConstantOp>())
            if (auto b = mlir::dyn_cast<mlir::BoolAttr>(c.getValue()); b && b.getValue()) {
              l = x.getLhs();
              negated = true;
            }
        Value left = env_.lookup(l);
        if (!left) break;
        if (!build)
          return left;
        Value g = isOr != negated ? notOf(left) : left;
        acc = acc ? andOf(acc, g) : g;
      }
      if (isContractSink(u) || u->getNumResults() != 1)
        break;
      v = u->getResult(0);
    }
    return acc;
  }

  // A call is checked against the callee's contract, not its body: its
  // preconditions are goals, and its postconditions are assumed about a
  // fresh result.
  bool stepCall(mlir::func::CallOp call) {
    auto callee = calleeOf(call);
    // `=` on a generic's type parameter is equality in its sort (ADR 0043).
    if (callee && callee->hasAttr("pia.generic_eq")) {
      Value a = term(call.getOperand(0)), b = term(call.getOperand(1));
      if (!a || !b) return false;
      env_[call.getResult(0)] = eq(a, b);
      return true;
    }
    // `size_of t` over sorts is a call of `pia.size_of<t>` (#1513): a
    // constant named `pia_sz…`, so that solve::sharedSizes can give the
    // bit-blaster the size itself at every use, which shares its dividers
    // and multipliers, while int-blasting keeps a copy per use (#1573).
    if (callee && callee->hasAttr("pia.generic_size") &&
        call.getNumOperands() == 0 && call.getNumResults() == 1)
      if (auto it = mlir::dyn_cast<IntType>(call.getResult(0).getType()))
        if (Value app = abstractCall(callee, {})) {
          Value v = create<mlir::smt::DeclareFunOp>(
              bvType(), b_.getStringAttr(cat("pia_sz", nextName_++)));
          assertTerm(inRange(v, it));
          env_[call.getResult(0)] = v;
          assume(eq(v, app));
          return true;
        }
    bool hasBody = callee && !callee.isExternal();
    // The views this call's arguments make are shared by its own
    // precondition and postcondition, and with contracts and spec
    // functions over the same slice (viewArray).
    struct ViewScope {
      Encoder &e;
      Operation *call;
      bool spec;
      ~ViewScope() {
        e.viewCall_ = call;
        e.viewSpec_ = spec;
      }
    } viewScope{*this, viewCall_, viewSpec_};
    viewCall_ = call.getOperation();
    viewSpec_ = spec_.contains(call.getOperation()) ||
                (callee && callee->hasAttr(PiaDialect::getSpecAttrName()));
    // A call in a contract is needed only under its guard, so its
    // precondition is a goal, and its postconditions facts, only there.
    // That holds for a call IRGen made for a contract even when it is not
    // specification, such as a call to an ordinary function with a
    // precondition: `ok m p && more m p` reads `more m p` only where
    // `ok m p` holds (#1367).
    // A spec function's body has its own guards (specBodyGuard, #973).
    auto encloser = call->getParentOfType<mlir::func::FuncOp>();
    bool inSpecBody =
        encloser && encloser->hasAttr(PiaDialect::getSpecAttrName());
    bool inContract = spec_.contains(call.getOperation()) ||
                      (call->hasAttr("pia.in_contract") && !inSpecBody);
    Value guard = inContract ? contractGuard(call.getOperation()) : Value();
    // A call that is code rather than specification, such as `n % d` once
    // it is lowered to a call, has its facts assumed where its
    // precondition holds rather than under the guard: the callee's
    // contract says as much, and it keeps the facts as strong as they were
    // before the guard, where the precondition was assumed everywhere
    // (#1367). The precondition must be known to stand in for the guard.
    bool byPre = guard && !spec_.contains(call.getOperation());
    Value preHolds;
    Demand pre;
    pre.call = true;
    if (hasBody) {
      mlir::Block &entry = callee.getBody().front();
      for (unsigned i = 0; i < call.getNumOperands(); ++i) {
        Value formal = entry.getArgument(i), actual = call.getOperand(i);
        if (mlir::isa<IntType, SliceType>(actual.getType()) &&
            maybeOutside(actual)) {
          pre.computed.insert(formal);
          if (cannotContradict(callee))
            pre.loose.insert(formal);
          // A spec function's callers unfold its calls by the ranges, and
          // so does its own proof.
          else if (Value path =
                       isSpecFunction(fn_) ? Value() : typedOn(actual)) {
            pre.onPath.insert(formal);
            pre.path = path;
          }
        }
        if (mlir::isa<ArrayType, SliceType>(actual.getType())) {
          pre.arrays[formal] = calleeArray(actual);
          pre.lengths[formal] = lengths_.lookup(actual);
          if (auto at = bytesAt(actual, views_); at.first)
            pre.alias[formal] = at;
          if (holdsSlices(actual.getType())) {
            if (Value lens = calleeInner(actual)) pre.inner[formal] = lens;
          } else if (testsMoved(callee, i)) {
            if (Value held = calleeHeld(actual))
              pre.inner[formal] = held;
          }
        } else {
          pre.values[formal] = term(actual);
        }
      }
      for (auto r : entry.getOps<contract::RequiresOp>()) {
        // A precondition the verifier cannot encode is an unknown bool:
        // the goal fails, and assuming it later assumes nothing.
        Value p = demand(r.getPredicate(), pre);
        if (!p) {
          p = declare(boolType(), "", false);
          byPre = false;
        } else if (byPre) {
          preHolds = preHolds ? andOf(preHolds, p) : p;
        }
        // A record's invariant (ADR 0074) of an element read from a
        // buffer: a buffer holds only values of its element type, each
        // proved to meet the invariant where it was built, as a load
        // assumes an element's range. Assumed, so a contract may apply a
        // spec function to `xs.[k]` (#1504).
        if (r->hasAttr("pia.invariant") && readsOnlyLoads(r, call, entry))
          assertTerm(guard ? implies(guard, p) : p);
        if (guard) p = implies(guard, p);
        goal(ObligationKind::requires_, call,
             cat("the precondition of '", shownCallee(call.getCallee()),
                 "' holds"),
             p, false);
        if (done_) return false;
      }
    }
    // Facts hold under the guard, or for a call that is code, where its
    // precondition does (byPre), which a call without one always does.
    Value factGuard = !hasBody ? guard : byPre ? preHolds : guard;
    // Neither says that the arguments are in their types, which the
    // callee's proof took from them. In code the path does, by the goals
    // of the arithmetic on it; a contract's has none (#1843).
    if (inContract && hasBody && !pre.computed.empty()) {
      Value in = argsInRange(callee.getBody().front(), pre);
      factGuard = factGuard ? andOf(factGuard, in) : in;
    }
    // Without a measure, recursion on a recursive value is structural
    // (ADR 0047, section 3): the call terminates when its first argument
    // of a recursive type is a component of the parameter, of smaller
    // depth, as a name a `match` binds below the top is.
    std::optional<unsigned> structural;
    if (hasBody && callee == fn_ && !measureOf(fn_))
      for (unsigned i = 0; i < fn_.getNumArguments(); ++i)
        if (mlir::isa<RecType>(fn_.getArgument(i).getType())) {
          structural = i;
          break;
        }
    if (structural) {
      auto rt = mlir::cast<RecType>(fn_.getArgument(*structural).getType());
      Value now = term(fn_.getArgument(*structural));
      Value next = term(call.getOperand(*structural));
      Value t = now && next ? decreasesTerm(recMeasure("depth", now, rt),
                                            recMeasure("depth", next, rt))
                            : Value();
      goal(ObligationKind::decreases, call,
           cat("the recursion terminates: '", argName(*structural),
               "' is smaller in each recursive call"),
           t ? t : declare(boolType(), "", false), false);
      if (done_) return false;
    } else if (hasBody && callee == fn_ && !measureOf(fn_)) {
      skipped(ObligationKind::decreases, call, "the recursion terminates",
              cat("'", call.getCallee().str(), "' has no 'decreases' measure"));
    }
    if (hasBody && callee == fn_)
      if (auto m = measureOf(fn_)) {
        // Recursion terminates when each recursive call makes the measure
        // smaller, and it never goes below zero.
        Value now = term(m->getMeasure());
        Value next = demand(m->getMeasure(), pre);
        goal(ObligationKind::decreases, call,
             cat("the measure of '", call.getCallee().str(), "' decreases"),
             decreasesTerm(now, next), false);
        if (done_) return false;
      }
    // Mutual recursion: the callee may call back into this function,
    // so its contract can be assumed here only if the cycle ends. It does
    // when every function in the cycle has a measure and each call within
    // the cycle lands on a smaller one: the callee's measure at the
    // arguments is below this function's at entry, and not negative.
    if (hasBody && callee != fn_ && sameRecursiveGroup(fn_, callee)) {
      auto mine = measureOf(fn_), theirs = measureOf(callee);
      bool steps = false;
      callee.walk([&](GeneratorOp) { steps = true; });
      if (steps) {
        // The frame would hold a frame of its own.
        skipped(ObligationKind::decreases, call, "the recursion terminates",
                cat("the generator '", callee.getSymName().str(),
                    "' runs itself, which a generator cannot"));
      } else if (!mine || !theirs) {
        std::string missing =
            (!mine ? fn_.getSymName() : callee.getSymName()).str();
        skipped(ObligationKind::decreases, call, "the recursion terminates",
                cat("'", fn_.getSymName().str(), "' and '",
                    callee.getSymName().str(), "' call each other, and '",
                    missing, "' has no 'decreases' measure"));
      } else {
        Value now = term(mine->getMeasure());
        Value next = demand(theirs->getMeasure(), pre);
        goal(ObligationKind::decreases, call,
             cat("the measure of '", callee.getSymName().str(),
                 "' at the call is below the measure of '",
                 fn_.getSymName().str(), "'"),
             decreasesTerm(now, next), false);
        if (done_)
          return false;
      }
    }
    for (Value r : call.getResults()) {
      // A buffer returned by value is a fresh array, with its length.
      if (mlir::isa<ArrayType, SliceType>(r.getType())) {
        Type sort = sortOf(r.getType());
        if (!sort) continue;
        arrays_[r] = declare(sort, "", false);
        // A buffer lent as `out` holds nothing yet.
        if (callee && callee->hasAttr("pia.out_result"))
          outFresh_.insert(r);
        if (holdsSlices(r.getType()))
          innerLengths_[r] =
              callee && callee->hasAttr("pia.out_result")
                  ? emptyLengths()
                  : declare(mlir::smt::ArrayType::get(ctx_, bvType(), bvType()),
                            "", false);
        if (auto a = mlir::dyn_cast<ArrayType>(r.getType())) {
          lengths_[r] = bv(APInt(64, a.getLength()));
        } else {
          Value len = declare(bvType(), "", false);
          assertTerm(inRange(len, indexRange()));
          lengths_[r] = len;
        }
        walkFacedView(call, r);
        continue;
      }
      if (auto v = havoc(r.getType())) env_[r] = *v;
    }
    // A theory's abstract function is uninterpreted; a record result is
    // one function per field (#1393).
    if (isAbstract(callee) && call.getNumResults() > 0) {
      llvm::SmallVector<Value> args;
      for (Value a : call.getOperands()) {
        if (mlir::isa<ArrayType, SliceType>(a.getType())) {
          args.push_back(calleeArray(a));
          args.push_back(lengths_.lookup(a));
          if (holdsSlices(a.getType()))
            args.push_back(calleeInner(a));
        } else {
          args.push_back(term(a));
        }
      }
      for (unsigned k = 0; k < call.getNumResults(); ++k) {
        Value res = call.getResult(k);
        // A fixed array in a record stays the fresh buffer it is.
        if (call.getNumResults() > 1 && mlir::isa<ArrayType>(res.getType()))
          continue;
        Value app = abstractCall(callee, args, k);
        Value r = env_.lookup(res);
        if (app && r && app.getType() == r.getType())
          assume(eq(r, app));
        // A slice is its fresh contents and length, each the function's.
        if (Value len = abstractLen(callee, args, k)) {
          Value arr = arrays_.lookup(res), held = lengths_.lookup(res);
          if (app && arr && app.getType() == arr.getType())
            assume(eq(arr, app));
          if (held)
            assume(eq(held, len));
        }
      }
    }
    // A spec function's result is its definition applied to the arguments,
    // and so is a pure function's, so a call in code and one in a contract
    // agree.
    if (hasBody && (isSpecFunction(callee) || definesValue(callee) ||
                    contractOnly(callee))) {
      for (unsigned k = 0; k < call.getNumResults(); ++k) {
        Demand args = pre;
        Value app = specCall(callee, k, args);
        Value r = env_.lookup(call.getResult(k));
        // A fixed array result is its fresh array (ADR 0088, section 5).
        if (mlir::isa<ArrayType>(call.getResult(k).getType()))
          r = arrays_.lookup(call.getResult(k));
        // Under `if`s that yield values only, on every path: the result is
        // a fresh value only code on the call's path reads, and the
        // application has its range everywhere. Guarded, a goal that adds
        // up calls under `if`s would split cases over every guard before
        // it saw that two such sums are the same terms. Under a statement
        // `if` or a loop it stays guarded, as the branch's other facts are.
        // So it does where an argument may be outside its type and the
        // application is the callee's body, a term with no range of its
        // own (#1843).
        if (app && r && app.getType() == r.getType()) {
          Value same = eq(r, app);
          bool body = !isSpecFunction(callee) && definesValue(callee);
          if (body && !pre.computed.empty())
            assume(factGuard ? implies(factGuard, same) : same);
          else if (statementGuards_ == 0)
            assertTerm(same);
          else
            assume(same);
          // A goal on the result may show what one on the application may.
          if (Value g = goalVersion_.lookup(app))
            setGoalVersion(r, orShown(r, andOf(same, g)));
          if (unshown_.contains(app))
            unshown_.insert(r);
        }
      }
    } else if (hasBody && !call->hasAttr("pia.unsafe") &&
               isPureFunction(callee)) {
      llvm::SmallVector<Value> results;
      for (Value r : call.getResults())
        results.push_back(env_.lookup(r));
      bindPureCall(callee, pre, results, factGuard);
    }
    for (unsigned i = 0; i < call.getNumOperands(); ++i) {
      Value actual = call.getOperand(i), root = rootOf(actual);
      if (callWrites(call, i) && chosen_.contains(root)) refuseChosenWrite(call);
      if (!callWrites(call, i) || !arrays_.count(root)) continue;
      Value before = arrays_[root];
      Value off = views_.lookup(actual), len = lengths_.lookup(actual);
      keepAliases_ = !aliasOf_.empty() && !callStores(call, i);
      if (actual != root && off && len) {
        // Through a face, or into bytes that have faces, only what overlaps
        // the bytes written is forgotten (ADR 0130).
        Value bytes = root;
        if (auto f = faces_.find(root); f != faces_.end()) {
          bytes = f->second.bytes;
          unsigned k = f->second.size;
          if (k > 1)
            len = bvBin("mul", len, bv(k));
        }
        bool faced = bytes != root || facesOfBytes_.count(root);
        preciseWrite_ = faced;
        setArray(root, writtenThrough(arrays_[root], off, len));
        preciseWrite_ = false;
        if (faced)
          forgetOverlapRange(bytes, root, off, len);
        if (innerLengths_.count(root))
          innerLengths_[root] = declare(innerLengths_[root].getType(), "", false);
      } else {
        havocArray(root);
      }
      keepAliases_ = false;
      // A spec function with a footprint keeps its value across the call
      // where the callee's ensures keep the footprint's cells.
      Derived d;
      d.old = before;
      d.byCall = true;
      derived_[arrays_[root]] = d;
    }
    noteReturned(call, callee);
    if (!hasBody) return true;
    Demand post = pre;
    post.memo.clear();
    post.oldArrays = pre.arrays;
    post.oldInner = pre.inner;
    // The faces the precondition read are memory before the call: after
    // it, a face is the walk's again.
    llvm::SmallVector<Value> stale;
    for (auto &[k, arr] : post.arrays)
      if (faces_.count(k))
        stale.push_back(k);
    for (Value k : stale)
      post.arrays.erase(k);
    mlir::Block &entry = callee.getBody().front();
    for (unsigned i = 0; i < call.getNumOperands(); ++i)
      if (mlir::isa<ArrayType, SliceType>(call.getOperand(i).getType())) {
        post.arrays[entry.getArgument(i)] = calleeArray(call.getOperand(i));
        if (holdsSlices(call.getOperand(i).getType())) {
          if (Value lens = calleeInner(call.getOperand(i)))
            post.inner[entry.getArgument(i)] = lens;
        } else if (testsMoved(callee, i)) {
          if (Value held = calleeHeld(call.getOperand(i)))
            post.inner[entry.getArgument(i)] = held;
        }
      }
    // The values the callee returns, each with the call's first result that
    // is it: one returned twice, as `{ b = n; c = n }` returns `n`, makes
    // two results that are equal (#1747).
    llvm::DenseMap<Value, Value> returned;
    callee.walk([&](mlir::func::ReturnOp ret) {
      for (auto [formal, actual] : llvm::zip(ret.getOperands(), call.getResults())) {
        if (Value first = returned.lookup(formal)) {
          sameResult(first, actual);
          continue;
        }
        if (mlir::isa<ArrayType, SliceType>(formal.getType())) {
          // A buffer parameter returned as it is: the result is the
          // argument's array. Otherwise the callee's `result` is the
          // fresh array.
          auto arg = mlir::dyn_cast<mlir::BlockArgument>(formal);
          if (arg && arg.getOwner() == &entry && post.arrays.lookup(formal)) {
            arrays_[actual] = post.arrays.lookup(formal);
            if (Value len = lengths_.lookup(call.getOperand(arg.getArgNumber())))
              lengths_[actual] = len;
            if (Value lens = post.inner.lookup(formal))
              innerLengths_[actual] = lens;
          } else {
            post.arrays[formal] = arrays_.lookup(actual);
            post.lengths[formal] = lengths_.lookup(actual);
            if (Value lens = innerLengths_.lookup(actual))
              post.inner[formal] = lens;
            else if (!holdsSlices(actual.getType()) && testsAnySlot(callee))
              // Its slot states are fresh, as its contents are, and the
              // callee's postconditions say what they are: a fresh
              // lease's slots moved out (#1141).
              post.inner[formal] = heldOf(actual);
            returned[formal] = actual;
            // Known, so the callee's body is not encoded for it: `result`
            // is the call's array, not what the body built. Buffers are
            // not terms, so the term is a placeholder.
            post.values[formal] = bv(0);
          }
          continue;
        }
        Value result = env_.lookup(actual);
        // A parameter returned as it is already stands for the argument,
        // which the result then equals.
        if (auto known = pre.values.find(formal); known != pre.values.end()) {
          if (result && known->second) {
            Value same = eq(result, known->second);
            assume(factGuard ? implies(factGuard, same) : same);
          }
          continue;
        }
        returned[formal] = actual;
        post.values[formal] = result;
      }
    });
    bool assumed = false;
    callee.walk([&](contract::EnsuresOp e) {
      if (Value p = demand(e.getPredicate(), post)) {
        labelPremise(assume(factGuard ? implies(factGuard, p) : p),
                     cat("contract ", callee.getSymName().str()));
        assumed = true;
      }
    });
    // What the query rests on beyond the function's own code (ADR 0098):
    // a callee's contract is as good as the callee's proof.
    if (assumed && !llvm::is_contained(sentContracts_, callee.getSymName()))
      sentContracts_.push_back(callee.getSymName().str());
    return true;
  }

  // --- spec functions ----------------------------------------------------
  //
  // A spec function `f` is an uninterpreted function `F` with one argument
  // per scalar parameter and two (the array and its length) per buffer. Each
  // call `f a` is `F a`, with its definition as a fact:
  // `pre(a) ==> F a = body(a)`, where a recursive call in the body is `F`
  // again, unfolded no further. `@fuel(n)` unfolds n levels. The
  // precondition guards the definition because termination is proved only
  // where it holds (docs/verifier.md, "Spec functions and lemmas").

  // The operand a call result is the new value of, for a slice in an
  // `inout` argument, or null. The results for `inout` parameters come
  // after the function's own, in the parameters' order.
  Value threadedFrom(mlir::func::CallOp call, unsigned result) {
    mlir::func::FuncOp callee = calleeOf(call);
    if (!callee)
      return {};
    unsigned after = call.getNumResults() - result;
    for (unsigned k = call.getNumOperands(); k-- > 0;)
      if (callee.getArgAttr(k, "pia.threaded") && --after == 0)
        return call.getOperand(k).getType() == call.getResult(result).getType()
                   ? call.getOperand(k)
                   : Value();
    return {};
  }

  // Records that a slice of an `inout` argument may be, after the call, the
  // one it was before. A slice lent from another argument is kept apart
  // from it by the loan's own rules (HavocOthersOp).
  void noteReturned(mlir::func::CallOp call, mlir::func::FuncOp callee) {
    for (auto [i, r] : llvm::enumerate(call.getResults())) {
      if (!mlir::isa<SliceType>(r.getType()))
        continue;
      aliasOf_.erase(r);
      Value from = threadedFrom(call, i);
      if (!from)
        continue;
      bool same = false;
      if (!callee.isExternal())
        if (auto ret = mlir::dyn_cast<mlir::func::ReturnOp>(
                callee.getBody().front().getTerminator()))
          if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(ret.getOperand(i)))
            same = call.getOperand(arg.getArgNumber()) == from;
      noteAlias(r, same ? boolConst(true) : Value(), from, /*exact=*/same,
                call);
    }
  }

  // Two results of a call that are one value the callee returned: equal
  // terms, or buffers with the same contents.
  void sameResult(Value first, Value second) {
    if (!mlir::isa<ArrayType, SliceType>(first.getType())) {
      Value a = env_.lookup(first), b = env_.lookup(second);
      if (a && b)
        assume(eq(b, a));
      return;
    }
    if (Value arr = arrays_.lookup(first))
      arrays_[second] = arr;
    if (Value len = lengths_.lookup(first))
      lengths_[second] = len;
    if (Value inner = innerLengths_.lookup(first))
      innerLengths_[second] = inner;
  }

  // Whether a postcondition of `f` reads a buffer's elements, or calls
  // something that might: only then does the memory a call to it sees
  // matter to what the walk assumed of its result.
  bool ensuresReadMemory(mlir::func::FuncOp f) {
    if (!f || f.isExternal()) return true;
    auto [it, fresh] = ensuresReadMemory_.try_emplace(f.getOperation(), false);
    if (!fresh) return it->second;
    bool reads = false;
    llvm::SmallPtrSet<Operation *, 16> seen;
    std::function<void(Value)> visit = [&](Value v) {
      Operation *def = v.getDefiningOp();
      if (!def || reads || !seen.insert(def).second) return;
      if (mlir::isa<LoadOp, mlir::func::CallOp>(def) || def->getNumRegions()) {
        reads = true;
        return;
      }
      for (Value o : def->getOperands()) visit(o);
    };
    f.walk([&](contract::EnsuresOp e) { visit(e.getPredicate()); });
    ensuresReadMemory_[f.getOperation()] = reads;
    return reads;
  }
  llvm::DenseMap<Operation *, bool> ensuresReadMemory_;

  // A module's lookupSymbol scans its operations, and a query asks for
  // the same callees again and again, so each encoder remembers them.
  mlir::func::FuncOp calleeOf(mlir::func::CallOp call) {
    return funcNamed(call.getCalleeAttr().getAttr());
  }
  mlir::func::FuncOp funcNamed(llvm::StringRef name) {
    return funcNamed(b_.getStringAttr(name));
  }
  mlir::func::FuncOp funcNamed(mlir::StringAttr name) {
    if (auto f = scan_.function(name))
      return f;
    // Not in the scan's index, which was made before this query: look in
    // the module itself, once per name.
    if (auto hit = callees_.find(name); hit != callees_.end())
      return hit->second;
    auto f = module_.lookupSymbol<mlir::func::FuncOp>(name);
    callees_[name] = f;
    return f;
  }
  llvm::DenseMap<mlir::StringAttr, mlir::func::FuncOp> callees_;

  // A named cost `cost of g` (ADR 0128, rung A) is opaque in a function
  // whose own bound names it, which reasons by the name alone; elsewhere
  // its definition, g's bound, is a fact.
  bool namesCost(mlir::func::FuncOp callee) {
    if (!fn_ || !callee->hasAttr("pia.cost_name"))
      return false;
    auto names = fn_->getAttrOfType<mlir::ArrayAttr>("pia.names_cost");
    return names && llvm::is_contained(names, callee.getSymNameAttr());
  }

  static bool isSpecFunction(mlir::func::FuncOp f) {
    return f && !f.isExternal() && f->hasAttr(PiaDialect::getSpecAttrName());
  }
  // A theory's spec function with no body (ADR 0036).
  static bool isAbstract(mlir::func::FuncOp f) {
    return f && f->hasAttr(PiaDialect::getAbstractAttrName());
  }
  bool hasSpecDecl(mlir::func::FuncOp f) {
    return isSpecFunction(f) || isAbstract(f) || definesValue(f) ||
           contractOnly(f);
  }

  // Side-effect-free check matching sortOf(), so checking purity does not
  // record unused sorts or datatypes in the query.
  static bool canEncodeType(Type t) {
    if (mlir::isa<IntType, mlir::IndexType, UnboundedIntType, RealType,
                  SortType, RecType, mlir::FloatType, mlir::FunctionType>(t) ||
        t.isInteger(1))
      return true;
    if (auto r = mlir::dyn_cast<RecordType>(t))
      return r.getFieldTypes().empty();
    if (auto a = mlir::dyn_cast<ArrayType>(t))
      return canEncodeType(a.getElementType());
    if (auto s = mlir::dyn_cast<SliceType>(t))
      return canEncodeType(s.getElementType());
    return false;
  }

  // An ordinary function in this module that takes no mutable, atomic or
  // dynamic parameters, returns no buffers, and transitively performs no
  // atomic, foreign, unsafe, address or imported side-effecting operations is
  // deterministic: repeated calls on equal arguments return equal values
  // (#375).
  bool isPureFunction(mlir::func::FuncOp f) {
    if (!f || f.isExternal() || f->hasAttr(PiaDialect::getLemmaAttrName()) ||
        f->hasAttr(PiaDialect::getImportAttrName()) ||
        f->hasAttr("pia.extern") || f->hasAttr("pia.proxy") ||
        f->hasAttr("pia.generic_eq") || f->hasAttr("pia.out_result") ||
        f.getNumResults() == 0)
      return false;
    if (f->hasAttr("pia.generic_proof") &&
        !(fn_ && fn_->hasAttr("pia.generic_proof")))
      return false;
    if (auto m = f->getAttrOfType<mlir::StringAttr>("pia.model")) {
      auto here = fn_->getAttrOfType<mlir::StringAttr>("pia.model");
      if (!here)
        here = fn_->getAttrOfType<mlir::StringAttr>("pia.target");
      if (!here || here != m)
        return false;
    }
    for (Type r : f.getFunctionType().getResults())
      if (mlir::isa<ArrayType, SliceType>(r) || !canEncodeType(r))
        return false;
    for (unsigned i = 0; i < f.getNumArguments(); ++i) {
      auto mods = f.getArgAttrOfType<mlir::StringAttr>(
          i, PiaDialect::getModifiersAttrName());
      if (mods && (sema::hasModifier(mods.getValue(), "out") ||
                   sema::hasModifier(mods.getValue(), "inout") ||
                   sema::hasModifier(mods.getValue(), "mutable")))
        return false;
      if (!canEncodeType(f.getFunctionType().getInput(i)))
        return false;
    }
    if (auto it = pureFunction_.find(f.getOperation());
        it != pureFunction_.end())
      return it->second;
    llvm::SmallVector<mlir::func::FuncOp> worklist{f};
    llvm::DenseSet<Operation *> visited;
    visited.insert(f.getOperation());
    bool ok = true;
    while (!worklist.empty() && ok) {
      mlir::func::FuncOp cur = worklist.pop_back_val();
      bool curTerminates =
          measureOf(cur).has_value() ||
          llvm::any_of(cur.getFunctionType().getInputs(),
                       [](Type t) { return mlir::isa<RecType>(t); });
      cur.walk([&](Operation *op) {
        if (!ok)
          return;
        if (isAtomicOp(op) || mlir::isa<ForeignOp, ViewOp, ShareOp, ArbitraryOp,
                                        AddressOp, AtAddressOp>(op)) {
          ok = false;
          return;
        }
        if (auto w = mlir::dyn_cast<mlir::scf::WhileOp>(op)) {
          bool hasMeasure = false;
          w.walk([&](contract::DecreasesOp) { hasMeasure = true; });
          if (!hasMeasure)
            ok = false;
          return;
        }
        auto c = mlir::dyn_cast<mlir::func::CallOp>(op);
        if (!c)
          return;
        if (c->hasAttr("pia.unsafe")) {
          ok = false;
          return;
        }
        mlir::func::FuncOp callee = calleeOf(c);
        if (!callee) {
          ok = false;
          return;
        }
        if (callee == cur) {
          if (!curTerminates)
            ok = false;
          return;
        }
        // An imported lemma or spec function (`pia.import_ghost`) has no
        // effect either, but its caller stays out: a pure function's calls
        // become applications of a function over all their arguments, and
        // over a record of buffers that costs far more than the facts it
        // adds (#1223). A loop condition that calls one is walked again
        // after the loop instead (stepWhile, #1201).
        if (callee->hasAttr(PiaDialect::getLemmaAttrName()) ||
            callee->hasAttr("pia.generic_eq") || isSpecFunction(callee) ||
            isAbstract(callee) || contractOnly(callee))
          return;
        if (callee.isExternal() || callee->hasAttr("pia.extern") ||
            callee->hasAttr("pia.proxy") ||
            callee->hasAttr(PiaDialect::getImportAttrName())) {
          ok = false;
          return;
        }
        if (visited.insert(callee.getOperation()).second)
          worklist.push_back(callee);
      });
    }
    pureFunction_[f.getOperation()] = ok;
    return ok;
  }

  bool flatSpecArgs(mlir::func::FuncOp callee, const Demand &args,
                    llvm::SmallVectorImpl<Value> &flat) {
    mlir::Block &entry = callee.getBody().front();
    for (mlir::BlockArgument a : entry.getArguments()) {
      if (mlir::isa<ArrayType, SliceType>(a.getType())) {
        Value arr = args.arrays.lookup(a), len = args.lengths.lookup(a);
        if (!arr || !len)
          return false;
        flat.append({arr, len});
        // A buffer of slices: its elements' lengths too (ADR 0048), so
        // calls with different ones are different applications.
        if (holdsSlices(a.getType())) {
          Value lens = args.inner.lookup(a);
          if (!lens)
            return false;
          flat.push_back(lens);
        } else if (testsMoved(callee, a.getArgNumber())) {
          // A buffer whose slots it tests: their states too, so a call
          // after a slot is moved out of is another application.
          Value held = args.inner.lookup(a);
          if (!held)
            return false;
          flat.push_back(held);
        }
        continue;
      }
      Value v = args.values.lookup(a);
      if (!v)
        return false;
      flat.push_back(v);
    }
    return true;
  }

  Value applySpecFun(mlir::func::FuncOp callee, unsigned k,
                     llvm::ArrayRef<Value> flat) {
    llvm::SmallVector<Value> *funs = specFunsOf(callee);
    if (!funs || k >= funs->size())
      return Value();
    Type rt = callee.getFunctionType().getResult(k);
    Value fun = (*funs)[k];
    return flat.empty() ? fun
                        : create<mlir::smt::ApplyFuncOp>(
                              sortOf(rt), fun, mlir::ValueRange(flat));
  }

  // Lazily declares one uninterpreted function per result for a pure function
  // and promotes its recorded first call, so single calls add no SMT overhead
  // (#375).
  bool ensurePureSpecFun(mlir::func::FuncOp callee) {
    if (specFunsOf(callee))
      return true;
    if (!isPureFunction(callee))
      return false;
    {
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointToStart(solverBlock_);
      llvm::SmallVector<Type> domain;
      for (auto [i, t] :
           llvm::enumerate(callee.getFunctionType().getInputs())) {
        Type sort = sortOf(t);
        if (!sort)
          return false;
        domain.push_back(sort);
        if (mlir::isa<ArrayType, SliceType>(t))
          domain.push_back(bvType());
        if (holdsSlices(t) ||
            (mlir::isa<ArrayType, SliceType>(t) && testsMoved(callee, i)))
          domain.push_back(mlir::smt::ArrayType::get(ctx_, bvType(), bvType()));
      }
      llvm::SmallVector<Value> funs;
      for (Type r : callee.getFunctionType().getResults()) {
        Type sort = sortOf(r);
        if (!sort)
          return false;
        Type ft = domain.empty()
                      ? sort
                      : mlir::smt::SMTFuncType::get(ctx_, domain, sort);
        funs.push_back(create<mlir::smt::DeclareFunOp>(
            ft, b_.getStringAttr(specSymbol(callee, funs.size()))));
      }
      if (funs.empty())
        return false;
      specFuns_[callee.getOperation()] = std::move(funs);
    }
    if (auto it = firstPureCall_.find(callee.getOperation());
        it != firstPureCall_.end()) {
      FirstPureCall first = std::move(it->second);
      firstPureCall_.erase(it);
      OpBuilder::InsertionGuard guard(b_);
      if (first.after)
        b_.setInsertionPointAfter(first.after);
      else
        b_.setInsertionPointToEnd(solverBlock_);
      emitPureCallEqs(callee, first.args, first.results, first.pc);
    }
    return true;
  }

  void emitPureCallEqs(mlir::func::FuncOp callee, const Demand &args,
                       llvm::ArrayRef<Value> results,
                       llvm::ArrayRef<Value> pc) {
    llvm::SmallVector<Value> flat;
    if (!flatSpecArgs(callee, args, flat))
      return;
    Value cond;
    if (!pc.empty()) {
      cond = pc[0];
      for (size_t i = 1; i < pc.size(); ++i)
        cond = andOf(cond, pc[i]);
    }
    for (unsigned k = 0; k < results.size(); ++k) {
      if (!results[k])
        continue;
      Value app = applySpecFun(callee, k, flat);
      if (!app)
        continue;
      Value fact = eq(results[k], app);
      assertTerm(cond ? implies(cond, fact) : fact);
    }
  }

  void bindPureCall(mlir::func::FuncOp callee, const Demand &args,
                    llvm::ArrayRef<Value> results, Value guard) {
    llvm::SmallVector<Value> pc(pc_.begin(), pc_.end());
    if (guard)
      pc.push_back(guard);
    if (specFunsOf(callee)) {
      emitPureCallEqs(callee, args, results, pc);
      return;
    }
    if (!firstPureCall_.count(callee.getOperation())) {
      FirstPureCall first;
      first.args = args;
      first.results.assign(results.begin(), results.end());
      first.pc = std::move(pc);
      first.after = solverBlock_->empty() ? nullptr : &solverBlock_->back();
      firstPureCall_[callee.getOperation()] = std::move(first);
      return;
    }
    if (!ensurePureSpecFun(callee))
      return;
    emitPureCallEqs(callee, args, results, pc);
  }

  // An ordinary function whose body is a definition: one scalar result,
  // scalar parameters, and a body of arithmetic, comparisons and pure
  // `if`s, with no call, loop, buffer or abort. It always returns, with
  // exactly the value its body computes, so a call to it in a contract may
  // be unfolded like a spec function's (guarded, as one is, by its
  // precondition). This is what lets a generic's contract, such as
  // `ensures result = (if less b a then b else a)`, mean something at its
  // callers once `less` is a concrete function.
  bool definesValue(mlir::func::FuncOp f) {
    // An imported function's body is only its contract (contractOnly).
    if (!f || f.isExternal() || isSpecFunction(f) || isAbstract(f) ||
        f->hasAttr("pia.lemma") || f.getNumResults() != 1 ||
        f->hasAttr(PiaDialect::getImportAttrName()))
      return false;
    auto scalar = [](Type t) {
      return mlir::isa<IntType>(t) || t.isInteger(1);
    };
    if (!scalar(f.getFunctionType().getResult(0))) {
      // A spec-only result, such as an allocator's `held m : Alloc.heap`
      // (ADR 0041), read from a record whose other fields may be buffers.
      if (!mlir::isa<UnboundedIntType, RealType, SortType>(
              f.getFunctionType().getResult(0)))
        return false;
      return projectsValue(f);
    }
    for (auto [i, t] : llvm::enumerate(f.getFunctionType().getInputs()))
      if (!scalar(t) && !mlir::isa<mlir::FloatType>(t) &&
          !(i == 0 && closureParam(f, t)))
        return false;
    return pureScalar(f, definesValue_, &scan_.functions);
  }

  // A function with a spec-only result whose body only computes on its
  // parameters, without a call, a loop, an abort or a memory access, as
  // `held (m : bump) : Alloc.heap = m.h` does.
  static bool projectsValue(mlir::func::FuncOp f) {
    for (Type t : f.getFunctionType().getInputs())
      if (!mlir::isa<IntType, UnboundedIntType, RealType, SortType, ArrayType,
                     SliceType>(t) &&
          !t.isInteger(1))
        return false;
    bool ok = true;
    f.walk([&](Operation *op) {
      if (mlir::isa<mlir::func::CallOp, mlir::scf::ForOp, mlir::scf::WhileOp,
                    AbortOp, LoadOp, StoreOp>(op) ||
          isAtomicOp(op))
        ok = false;
      for (Type t : op->getResultTypes())
        if (mlir::isa<ArrayType, SliceType>(t))
          ok = false;
    });
    return ok;
  }
  llvm::DenseMap<Operation *, bool> definesValue_;
  // The one value of each record type with no fields, by name.
  std::map<std::string, Value> unitValues_;

  // `f a` for an abstract `f`: the uninterpreted function applied, with
  // its result type's range, and nothing else. A record result is
  // scalarized into one result per field, each its own function of the
  // arguments, so two calls with the same arguments return the same
  // record (#1393).
  Value abstractCall(mlir::func::FuncOp callee, llvm::ArrayRef<Value> args,
                     unsigned k = 0) {
    llvm::SmallVector<Value> *funs = specFunsOf(callee);
    if (!funs || k >= callee.getNumResults() || k >= funs->size())
      return Value();
    for (Value a : args)
      if (!a) return Value();
    noteTheoryUse(callee);
    Type rt = callee.getFunctionType().getResult(k);
    Value fun = (*funs)[k];
    Value app = args.empty() ? fun
                             : create<mlir::smt::ApplyFuncOp>(
                                   sortOf(rt), fun, mlir::ValueRange(args));
    if (auto it2 = mlir::dyn_cast<IntType>(rt)) define(inRange(app, it2));
    // In an `@target(m)` function, a constant of the theory m models is
    // m's value (ADR 0049): the function is compiled only for m's target.
    if (auto m = targetModelOf(callee); !m.empty() && args.empty()) {
      std::string name = callee.getSymName().str();
      std::string member = name.substr(theoryOf(callee).size());
      if (auto def = module_.lookupSymbol<mlir::func::FuncOp>(m + member)) {
        Demand none;
        if (Value v = specCall(def, k, none))
          define(eq(app, v));
      }
    }
    return app;
  }

  // The length of the slice that is `f a`'s result k, for an abstract `f`,
  // or null for any other: like its contents, a function of the arguments.
  Value abstractLen(mlir::func::FuncOp callee, llvm::ArrayRef<Value> args,
                    unsigned k = 0) {
    if (!specFunsOf(callee))
      return Value();
    Value fun = abstractLens_.lookup({callee.getOperation(), k});
    if (!fun)
      return Value();
    for (Value a : args)
      if (!a)
        return Value();
    Value app = args.empty() ? fun
                             : create<mlir::smt::ApplyFuncOp>(
                                   bvType(), fun, mlir::ValueRange(args));
    define(inRange(app, indexRange()));
    return app;
  }

  // The model of `callee`'s theory that this `@target` function is
  // compiled for, or "" outside one. A model's witness copy of a lemma or
  // spec function (ADR 0036) stands in that model too: the contracts of
  // the ordinary functions it calls still name the theory's constants,
  // and a counterexample there must give them the model's values, or it
  // is no counterexample to the program (#974).
  std::string targetModelOf(mlir::func::FuncOp callee) {
    if (!fn_)
      return "";
    auto target = fn_->getAttrOfType<mlir::StringAttr>("pia.target");
    if (!target)
      target = fn_->getAttrOfType<mlir::StringAttr>("pia.model");
    auto modelled = callee->getAttrOfType<mlir::StringAttr>("pia.modelled");
    if (!target || !modelled || target != modelled)
      return "";
    return target.getValue().str();
  }

  void noteTheoryUse(mlir::func::FuncOp f) {
    if (!theoryOf(f).empty()) theoryFuns_.insert(f.getSymName().str());
  }

  static unsigned fuelOf(mlir::func::FuncOp f) {
    if (auto a = f->getAttrOfType<mlir::IntegerAttr>(PiaDialect::getFuelAttrName()))
      return static_cast<unsigned>(a.getInt());
    return 1;
  }

  // Marks where spec functions are declared, ahead of everything that may
  // apply one. Nothing uses the mark, so dropUnusedSpecFuns erases it.
  void declareSpecFunctions() {
    Value mark = create<mlir::smt::DeclareFunOp>(
        boolType(), b_.getStringAttr("spec.functions"));
    specMark_ = mark.getDefiningOp();
    specMark_->setAttr(kSpecFunAttr, b_.getUnitAttr());
  }

  // The uninterpreted functions that stand for `f`'s results, or null when
  // this query has none for it. Each is declared at its first use: declaring
  // every spec function of the module in every query made encoding a module
  // quadratic in its functions (#978, #334). They stand in the module's
  // order whatever order they are asked for in, since Z3's search depends on
  // the order of a query's declarations.
  llvm::SmallVector<Value> *specFunsOf(mlir::func::FuncOp f) {
    Operation *key = f.getOperation();
    if (auto it = specFuns_.find(key); it != specFuns_.end())
      return &it->second;
    if (!f || !specMark_ || !specAsked_.insert(key).second || !specVisible(f))
      return nullptr;
    size_t order = scan_.functions.order(f);
    auto next = specEnds_.lower_bound(order);
    OpBuilder::InsertionGuard guard(b_);
    Operation *before =
        next == specEnds_.begin() ? specMark_ : std::prev(next)->second;
    b_.setInsertionPointAfter(before);
    // Shared by every call, so not a symbol of the call that met it first
    // (specCall).
    unsigned declared = declared_;
    declareSpecFunction(f);
    declared_ = declared;
    // The builder stands after the last operation it made, if any.
    if (Operation *last = &*std::prev(b_.getInsertionPoint()); last != before)
      specEnds_[order] = last;
    auto it = specFuns_.find(key);
    return it == specFuns_.end() ? nullptr : &it->second;
  }

  // Whether a query of this function may see `f` as a spec function.
  bool specVisible(mlir::func::FuncOp f) {
    if (!hasSpecDecl(f))
      return false;
    // A generic's proof's functions are over its sorts (ADR 0043).
    if (f->hasAttr("pia.generic_proof") &&
        !(fn_ && fn_->hasAttr("pia.generic_proof")))
      return false;
    // A model is sealed: outside it, a query never sees its functions. An
    // `@target(m)` function sees m's functions too (ADR 0049).
    auto m = f->getAttrOfType<mlir::StringAttr>("pia.model");
    if (!m)
      return true;
    auto here = fn_->getAttrOfType<mlir::StringAttr>("pia.model");
    if (!here)
      here = fn_->getAttrOfType<mlir::StringAttr>("pia.target");
    return here && here == m;
  }

  void declareSpecFunction(mlir::func::FuncOp f) {
    llvm::SmallVector<Type> domain;
    bool ok = true;
    for (auto [i, t] : llvm::enumerate(f.getFunctionType().getInputs())) {
      Type sort = sortOf(t);
      if (!sort)
        ok = false;
      domain.push_back(sort);
      if (mlir::isa<ArrayType, SliceType>(t))
        domain.push_back(bvType());
      if (holdsSlices(t) ||
          (mlir::isa<ArrayType, SliceType>(t) && testsMoved(f, i)))
        domain.push_back(mlir::smt::ArrayType::get(ctx_, bvType(), bvType()));
    }
    llvm::SmallVector<Value> funs;
    for (Type r : f.getFunctionType().getResults()) {
      Type sort = sortOf(r);
      if (!sort)
        ok = false;
      if (!ok)
        break;
      Type ft = domain.empty()
                    ? sort
                    : mlir::smt::SMTFuncType::get(ctx_, domain, sort);
      // A theory's functions keep their names, `Lip.lip`, so queries
      // that combine theories never confuse them (ADR 0036).
      if (!theoryOf(f).empty())
        funs.push_back(create<mlir::smt::DeclareFunOp>(
            ft, b_.getStringAttr(smtSymbol(f.getSymName()))));
      else
        funs.push_back(create<mlir::smt::DeclareFunOp>(
            ft, b_.getStringAttr(specSymbol(f, funs.size()))));
      funs.back().getDefiningOp()->setAttr(kSpecFunAttr, b_.getUnitAttr());
    }
    if (ok && !funs.empty())
      specFuns_[f.getOperation()] = std::move(funs);
    // An abstract function's slice result is its contents and its
    // length, each a function of the arguments, so two calls with the
    // same arguments return the same slice (#1368). So is each slice of a
    // record it returns.
    if (!ok || !isAbstract(f))
      return;
    for (auto [k, t] : llvm::enumerate(f.getFunctionType().getResults())) {
      if (!mlir::isa<SliceType>(t) || holdsSlices(t))
        continue;
      Type ft = domain.empty()
                    ? bvType()
                    : mlir::smt::SMTFuncType::get(ctx_, domain, bvType());
      std::string name =
          theoryOf(f).empty() ? specSymbol(f, 0) : smtSymbol(f.getSymName());
      std::string suffix = f.getNumResults() == 1 ? "!len" : cat("!len", k);
      Value lenFun = create<mlir::smt::DeclareFunOp>(
          ft, b_.getStringAttr(cat(name, suffix)));
      lenFun.getDefiningOp()->setAttr(kSpecFunAttr, b_.getUnitAttr());
      abstractLens_[{f.getOperation(), static_cast<unsigned>(k)}] = lenFun;
    }
  }

  // A definition: asserted, or a hypothesis of the enclosing quantifier.
  void define(Value fact) {
    if (collectDefs_) {
      collectDefs_->push_back(fact);
      return;
    }
    if (quantifierDepth_ > 0) pendingDefs_.push_back(fact);
    else assertTerm(fact);
  }

  // Each integer argument of a call is in its parameter's type. A spec
  // body's terms are exact, so in a branch the body does not take an
  // argument can be outside it, as `cnt xs (k - 1)` is at k = 0; facts
  // about the function there, which its proof never covered, must not be
  // claimed (a precondition `k <= len xs` alone holds of k = -1).
  // So is each slice's length a length, which `a.[0 .. k - 1]`'s is not
  // there.
  // Code's are in their types where its path runs.
  Value argsInRange(mlir::Block &entry, Demand &args) {
    Value ok = args.onPath.empty() ? boolConst(true) : args.path;
    for (mlir::BlockArgument a : entry.getArguments()) {
      if (!args.computed.contains(a) || args.loose.contains(a) ||
          args.onPath.contains(a))
        continue;
      if (auto it = mlir::dyn_cast<IntType>(a.getType())) {
        if (Value v = args.values.lookup(a))
          ok = andOf(ok, inRange(v, it));
      } else if (mlir::isa<SliceType>(a.getType())) {
        if (Value len = args.lengths.lookup(a))
          ok = andOf(ok, inRange(len, indexRange()));
      }
    }
    return ok;
  }

  // `f a`, result `k`, where `args` maps f's parameters to the arguments.
  // How a buffer's contents came from earlier ones: a store at one index,
  // or a spread's forgetting of the cells other iterations own (owner and
  // iteration; no owner for the identity).
  struct Derived {
    Value old, at, owner, iv;
    // Written by a call, which says in its ensures which cells it kept:
    // the frame holds where the two contents agree on the footprint.
    bool byCall = false;
  };
  llvm::DenseMap<Value, Derived> derived_;
  // The buffers' contents before the spread being walked.
  llvm::DenseMap<Value, Value> spreadBefore_;

  // A call of a spec function that says what it reads (ADR 0060, section
  // 3), on contents that came from older ones by a change outside its
  // footprint, equals the call on the older contents: the frame lemma
  // `f'frame`, proved where f is, as a fact here. The older call gets its
  // own facts, and is linked to the contents before it in turn.
  void frameLink(mlir::func::FuncOp callee, unsigned k, Demand &args,
                 Value app) {
    using P = mlir::smt::BVCmpPredicate;
    mlir::Block &entry = callee.getBody().front();
    for (auto r : entry.getOps<contract::ReadsOp>()) {
      Value formal = r.getBuffer();
      Value arr = args.arrays.lookup(formal);
      auto d = derived_.find(arr);
      if (!arr || d == derived_.end())
        continue;
      Derived from = d->second;
      Demand bounds;
      bounds.call = true;
      bounds.computed = args.computed;
      bounds.onPath = args.onPath;
      bounds.path = args.path;
      bounds.values = args.values;
      bounds.arrays = args.arrays;
      bounds.lengths = args.lengths;
      bounds.inner = args.inner;
      Value lo = demand(r.getLo(), bounds), hi = demand(r.getHi(), bounds);
      if (!lo || !hi)
        continue;
      // The footprint: a range, or the cells an owner array gives to `lo`.
      Value fowner;
      if (r.getOwner()) {
        fowner = args.arrays.lookup(r.getOwner());
        if (!fowner)
          continue;
      }
      Value len = args.lengths.lookup(formal);
      auto inFoot = [&](Value c) -> Value {
        if (!fowner)
          return andOf(cmp(P::sge, c, lo), cmp(P::slt, c, hi));
        auto ft = mlir::cast<mlir::smt::ArrayType>(fowner.getType());
        Value inLen = len ? andOf(cmp(P::sge, c, bv(0)), cmp(P::slt, c, len))
                          : boolConst(true);
        return andOf(inLen, eq(create<mlir::smt::ArraySelectOp>(
                                   ft.getRangeType(), fowner, c),
                               lo));
      };
      Value outside;
      if (from.byCall) {
        auto at = mlir::cast<mlir::smt::ArrayType>(arr.getType());
        outside = forallIndex([&](Value c) {
          return implies(
              inFoot(c),
              eq(create<mlir::smt::ArraySelectOp>(at.getRangeType(), arr, c),
                 create<mlir::smt::ArraySelectOp>(at.getRangeType(), from.old,
                                                  c)));
        });
      } else if (from.at) {
        outside = notOf(inFoot(from.at));
      } else {
        outside = forallIndex([&](Value c) {
          Value in = inFoot(c);
          Value own;
          if (from.owner) {
            auto ot = mlir::cast<mlir::smt::ArrayType>(from.owner.getType());
            own = eq(create<mlir::smt::ArraySelectOp>(ot.getRangeType(),
                                                      from.owner, c),
                     from.iv);
          } else {
            own = eq(c, from.iv);
          }
          return implies(in, own);
        });
      }
      Demand older = args;
      older.arrays[formal] = from.old;
      Value prev = specCall(callee, k, older);
      if (prev)
        define(implies(outside, eq(app, prev)));
    }
  }

  // A cost counter's add, read as the `Pia.Math.Cost.sadd` that bounds are
  // written with. A counter adds `1 + bound` for each call, in call order,
  // and a bound sums the same terms in the same order, so the two are the
  // same term by congruence; read as two different saturating sums, Z3
  // bit-blasts both (#1441: NodeHash insert's goal 30.6M -> 1.8M). None
  // where the module does not import sadd.
  Value costSum(Value a, Value b) {
    if (!saddLooked_) {
      saddLooked_ = true;
      if (auto f =
              module_.lookupSymbol<mlir::func::FuncOp>("Pia.Math.Cost.sadd"))
        if (!f.getBody().empty() && f.getNumArguments() == 2 &&
            f.getNumResults() == 1)
          sadd_ = f;
    }
    if (!sadd_ || !specFunsOf(sadd_))
      return Value();
    mlir::Block &entry = sadd_.getBody().front();
    Demand d;
    d.values[entry.getArgument(0)] = a;
    d.values[entry.getArgument(1)] = b;
    // Its definitions are hypotheses of the cost goals alone: asserted for
    // the whole function, they slowed every other goal (Nodes +13%).
    std::vector<Value> *saved = collectDefs_;
    collectDefs_ = &costDefs_;
    Value sum = specCall(sadd_, 0, d);
    collectDefs_ = saved;
    return sum;
  }

  // A call's term, with the facts it brings asserted. A query meets the
  // same call hundreds of times, at terms made anew each time, and its
  // facts are then the same: they are asserted again as they are, since
  // Z3's search changes without them, but not built again (#1320). They
  // are facts this query already holds, so a call taken for another could
  // only leave facts out, never bring a wrong one.
  Value specCall(mlir::func::FuncOp callee, unsigned k, Demand &args) {
    llvm::SmallVector<Value> flat;
    if (!sameEachTime(callee, args) || !flatSpecArgs(callee, args, flat))
      return specCallAnew(callee, k, args);
    if (knownRevealed_ != revealed_) {
      knownCalls_.clear();
      knownRevealed_ = revealed_;
    }
    callKey_.clear();
    callKey_.add(callee.getOperation());
    callKey_.add(uintptr_t(k));
    for (const auto *stack : {&specStack_, &ensuresStack_}) {
      callKey_.add(uintptr_t(stack->size()));
      for (Operation *f : *stack)
        callKey_.add(f);
    }
    callKey_.add(uintptr_t(args.before));
    for (mlir::BlockArgument a : callee.getBody().front().getArguments())
      callKey_.add(uintptr_t(args.computed.contains(a)) |
                   uintptr_t(args.loose.contains(a)) << 1 |
                   uintptr_t(args.loaded.contains(a)) << 2 |
                   uintptr_t(args.onPath.contains(a)) << 3);
    if (!args.onPath.empty() && !callKey_.add(args.path))
      return specCallAnew(callee, k, args);
    for (Value v : flat)
      if (!callKey_.add(v))
        return specCallAnew(callee, k, args);
    auto key = callKey_.words(); // the calls inside this one use callKey_
    if (auto it = knownCalls_.find(key); it != knownCalls_.end()) {
      KnownCall &known = it->second;
      Value app = applySpecFun(callee, k, flat);
      for (size_t i = known.facts.first; i < known.facts.second; ++i) {
        Value fact = facts_[i];
        assertTerm(fact);
      }
      for (size_t i = known.hidden.first; i < known.hidden.second; ++i) {
        Hidden again = hiddenCalls_[i];
        hiddenCalls_.push_back(std::move(again));
      }
      return app;
    }
    size_t facts = facts_.size(), hidden = hiddenCalls_.size();
    int names = nextName_;
    unsigned declared = declared_, unknowns = unknowns_;
    Value app = specCallAnew(callee, k, args);
    // Only a call that is its application, and that made no constant or
    // function of its own, brings the same facts next time.
    auto apply = app ? app.getDefiningOp<mlir::smt::ApplyFuncOp>() : nullptr;
    if (apply && apply.getFunc() == (*specFunsOf(callee))[k] &&
        names == nextName_ && declared == declared_ && unknowns == unknowns_)
      knownCalls_.try_emplace(
          std::move(key),
          KnownCall{{facts, facts_.size()}, {hidden, hiddenCalls_.size()}});
    return app;
  }

  // Whether what a call states depends only on its arguments' terms and
  // what the walk has revealed: it is outside any quantifier, whose
  // definitions are hypotheses of its own, and passes no buffer that is
  // read another way or was made from an earlier one (frameLink). Nor is
  // it in a loop invariant to prove on entry, which assumes the range of
  // each element that encoding the call reads (loadRanges_).
  bool sameEachTime(mlir::func::FuncOp callee, const Demand &args) {
    if (quantifierDepth_ != 0 || clampLoads_ || collectDefs_ || forceUnfold_ ||
        !args.alias.empty() || !args.views.empty() || !args.faced.empty() ||
        !specFunsOf(callee))
      return false;
    return derived_.empty() || llvm::none_of(args.arrays, [&](const auto &a) {
             return derived_.count(a.second) != 0;
           });
  }

  // For runMeaning: `fact`, where `pre` holds.
  void stateMeaning(Value pre, Value fact) {
    auto mark = [&](Value p, llvm::StringRef what) {
      if (auto c = p.getDefiningOp<mlir::smt::BoolConstantOp>();
          c && c.getValue())
        return;
      assertTerm(p)->setAttr("pia.axiom", b_.getStringAttr(what));
    };
    llvm::SmallVector<Value> work;
    if (pre)
      work.push_back(pre);
    while (!work.empty()) {
      Value p = work.pop_back_val();
      if (auto both = p.getDefiningOp<mlir::smt::AndOp>())
        work.append(both.getInputs().begin(), both.getInputs().end());
      else
        mark(p, "requires");
    }
    mark(fact, pre ? "ensures" : "always");
  }

  Value specCallAnew(mlir::func::FuncOp callee, unsigned k, Demand &args) {
    // The call that runMeaning states, not one its body makes.
    const bool meaning =
        std::exchange(meaningOf_, nullptr) == callee.getOperation();
    llvm::SmallVector<Value> *funs = specFunsOf(callee);
    if (!funs)
      return Value();
    size_t numFuns = funs->size();
    noteTheoryUse(callee);
    mlir::Block &entry = callee.getBody().front();
    llvm::SmallVector<Value> flat;
    if (!flatSpecArgs(callee, args, flat))
      return Value();
    Type rt = callee.getFunctionType().getResult(k);
    Value app = applySpecFun(callee, k, flat);
    if (!app)
      return Value();
    frameLink(callee, k, args, app);
    // A pure function's call is its body, where its precondition holds:
    // it has no recursion, so the body is a term, and a fact inside a
    // quantifier about it needs no definition, which an assumed `forall`
    // could not use (ADR 0044: a lambda's body at its caller).
    if (!isSpecFunction(callee) && definesValue(callee)) {
      unsigned before = unknowns_;
      Demand body;
      body.call = true;
      body.values = args.values;
      body.computed = args.computed;
      body.onPath = args.onPath;
      body.path = args.path;
      Value def;
      callee.walk([&](mlir::func::ReturnOp ret) {
        if (k < ret.getNumOperands()) def = demand(ret.getOperand(k), body);
      });
      Value pre = boolConst(true);
      bool guarded = false;
      for (auto r : entry.getOps<contract::RequiresOp>()) {
        Value p = demand(r.getPredicate(), body);
        if (!p) def = Value();
        else pre = andOf(pre, p);
        guarded = true;
      }
      if (def && unknowns_ == before) {
        if (!guarded) return def;
        if (auto it2 = mlir::dyn_cast<IntType>(rt)) {
          if (meaning)
            stateMeaning(Value(), inRange(app, it2));
          else
            define(inRange(app, it2));
        }
        return ite(pre, def, app);
      }
    }
    // The body was proved to return a value of the result type, and to
    // meet the postconditions where the precondition holds.
    if (auto it2 = mlir::dyn_cast<IntType>(rt)) {
      if (meaning)
        stateMeaning(Value(), inRange(app, it2));
      else
        define(inRange(app, it2));
    }
    if (!llvm::is_contained(ensuresStack_, callee.getOperation())) {
      ensuresStack_.push_back(callee.getOperation());
      unsigned before = unknowns_;
      Demand post;
      post.call = true;
      post.values = args.values;
      post.computed = args.computed;
      post.onPath = args.onPath;
      post.path = args.path;
      post.arrays = args.arrays;
      post.lengths = args.lengths;
      post.inner = args.inner;
      post.oldArrays = args.arrays;
      post.oldInner = args.inner;
      Value pre = argsInRange(entry, args), facts = boolConst(true);
      callee.walk([&](mlir::func::ReturnOp ret) {
        for (unsigned j = 0; j < ret.getNumOperands(); ++j) {
          Value appJ = j == k ? app : applySpecFun(callee, j, flat);
          if (!appJ)
            continue;
          if (j != k)
            if (auto itJ = mlir::dyn_cast<IntType>(
                    callee.getFunctionType().getResult(j)))
              define(inRange(appJ, itJ));
          if (auto prev = post.values.find(ret.getOperand(j));
              prev != post.values.end()) {
            if (prev->second)
              facts = andOf(facts, eq(appJ, prev->second));
            continue;
          }
          post.values[ret.getOperand(j)] = appJ;
        }
      });
      bool ok =
          callee.getNumResults() >= 1 && numFuns == callee.getNumResults();
      for (auto r : entry.getOps<contract::RequiresOp>()) {
        Value p = demand(r.getPredicate(), post);
        if (!p) ok = false;
        else pre = andOf(pre, p);
      }
      callee.walk([&](contract::EnsuresOp e) {
        Value p = demand(e.getPredicate(), post);
        if (!p) ok = false;
        else facts = andOf(facts, p);
      });
      ensuresStack_.pop_back();
      if (ok && unknowns_ == before && meaning) {
        stateMeaning(pre, facts);
      } else if (ok && unknowns_ == before) {
        define(implies(pre, facts));
        // The query rests on the callee's contract (ADR 0098). The fact is
        // a definition, which may be asserted under a quantifier, so it is
        // never tracked: a narrowed proof keeps it as a premise (#758).
        std::string name = callee.getSymName().str();
        if (!llvm::is_contained(sentContracts_, name))
          sentContracts_.push_back(name);
        if (!llvm::is_contained(untrackedContracts_, name))
          untrackedContracts_.push_back(name);
      }
    }
    // Only spec functions unfold their body past here; an imported or
    // ordinary pure function is known only by its contract (#375).
    if (!isSpecFunction(callee))
      return app;
    // An @opaque function's definition is a fact only where a `reveal`
    // asks for it (ADR 0063). A call met before the reveal gets it then.
    if (((callee->hasAttr("pia.opaque") && !meaning &&
          !llvm::any_of(revealed_,
                        [&](llvm::StringRef r) {
                          return reveals(r, callee.getSymName());
                        })) ||
         namesCost(callee))) {
      opaqueHidden_.insert(callee.getSymName().str());
      if (quantifierDepth_ == 0)
        hiddenCalls_.push_back({callee, k, args, app});
      return app;
    }
    if (static_cast<unsigned>(llvm::count(specStack_, callee.getOperation())) >=
        std::max(fuelOf(callee), minFuel_)) {
      // Unfolded as far as the fuel allows: past here the function is
      // uninterpreted, so a model of the query need not be one of the
      // program (#188).
      truncated_ = true;
      return app;
    }

    if (auto apply = app.getDefiningOp<mlir::smt::ApplyFuncOp>())
      unfoldedFuns_.insert(apply.getFunc());
    // Inside a quantifier, the definition at the call's arguments is a
    // hypothesis over the quantifier's own variables, and a model that
    // refutes a false goal must satisfy it at every value of them, which
    // Z3 searched for minutes (#618). A non-recursive spec over scalars
    // is also defined once over its own parameters, triggered by its
    // application, which gives the model the function's table directly.
    bool forced = forceUnfold_ == callee.getOperation();
    forceUnfold_ = nullptr;
    if (forced)
      defsFrom_ = pendingDefs_.size();
    else if (quantifierDepth_ > 0 && llvm::any_of(flat, readsBound) &&
             definableOverParams(callee)) {
      if (paramDefs_)
        defineOverParams(callee, k);
      definedApps_.insert(app);
    }
    specStack_.push_back(callee.getOperation());
    unsigned before = unknowns_;
    Demand body;
    body.call = true;
    body.values = args.values;
    body.computed = args.computed;
    body.onPath = args.onPath;
    body.path = args.path;
    body.arrays = args.arrays;
    body.lengths = args.lengths;
    body.inner = args.inner;
    Value def;
    unsigned indexLoads = indexLoads_;
    // A spec that reads `cost of` outside a cost clause means the larger of
    // its costs on the two counters (IRGen genSpecBody), which is known
    // here only as at least each: a bound over it needs no case split, and
    // what holds for every such bound holds for the larger (ADR 0128).
    Value atLeast;
    callee.walk([&](mlir::func::ReturnOp ret) {
      if (k >= ret.getNumOperands())
        return;
      if (auto larger = ret.getOperand(k).getDefiningOp<mlir::scf::IfOp>();
          larger && larger->hasAttr("pia.cost_max") &&
          larger.getNumResults() == 1) {
        Value fact;
        llvm::SmallVector<Value, 2> parts;
        for (mlir::Region *arm :
             {&larger.getThenRegion(), &larger.getElseRegion()}) {
          auto y = mlir::cast<mlir::scf::YieldOp>(arm->front().getTerminator());
          Value part = demand(y.getOperand(0), body);
          if (!part) {
            fact = Value();
            break;
          }
          parts.push_back(part);
          Value le = boundAtMost(part, app);
          fact = fact ? andOf(fact, le) : le;
        }
        // And at most their sum, when it does not wrap, so a concrete
        // instance, whose costs are known, still has a known bound.
        if (fact && parts.size() == 2) {
          Value sum;
          if (mlir::isa<mlir::smt::IntType>(parts[0].getType()))
            sum = create<mlir::smt::IntAddOp>(
                intType(), mlir::ValueRange{parts[0], parts[1]});
          else
            sum = create<mlir::smt::BVAddOp>(parts[0].getType(), parts[0],
                                             parts[1]);
          fact = andOf(
              fact, implies(boundAtMost(parts[0], sum), boundAtMost(app, sum)));
        }
        atLeast = fact;
        return;
      }
      def = demand(ret.getOperand(k), body);
      // An array result is the array its body built, not the placeholder.
      if (def && mlir::isa<ArrayType>(rt))
        def = body.arrays.lookup(ret.getOperand(k));
    });
    Value pre = argsInRange(entry, args);
    for (auto r : entry.getOps<contract::RequiresOp>()) {
      // An invariant of an element read from a buffer holds: it does not
      // guard the definition (#1504).
      if (r->hasAttr("pia.invariant") && readsOnly(r, entry, args.loaded))
        continue;
      Value p = demand(r.getPredicate(), body);
      if (!p) def = Value();
      else pre = andOf(pre, p);
    }
    specStack_.pop_back();
    // A definition with a value the encoding could not model would claim
    // too much inside a quantifier; leave the call uninterpreted.
    if (meaning && (atLeast || def) && unknowns_ == before)
      stateMeaning(pre, atLeast ? atLeast : eq(app, def));
    else if (atLeast && unknowns_ == before)
      define(implies(pre, atLeast));
    else if (def && unknowns_ == before) {
      define(implies(pre, eq(app, def)));
      if (indexLoads_ != indexLoads)
        showByBody(app, pre, def);
    }
    return app;
  }

  // A goal that applies a spec function whose body has a `forall` that
  // indexes one buffer by an element of another may show that body instead,
  // with the elements it reads in their types' ranges, as one written out in
  // the goal has them: the application's goal version (goalTerm), so an element
  // of a `[u32]` that is an index is not negative
  // (#1752). Only the goal says so: as part of the definition, every query
  // that applies the function had the body twice, and one took 11 GB. Nor is
  // it for every element read: Pia.Mem.Nodes's proof cost a fifth more. And
  // a goal is asked without it first, and with it only when that fails
  // (encodeJobs): docs/streams.pia.md's proof cost a sixth more.
  void showByBody(Value app, Value pre, Value def) {
    if (def.getType() != boolType())
      return;
    if (!showBodies_) {
      if (goalHas(def, [&](Value v) {
            return goalVersion_.contains(v) || unshown_.contains(v);
          }))
        unshown_.insert(app);
      return;
    }
    Value shown = goalTerm(def);
    if (shown == def)
      return;
    setGoalVersion(app, orShown(app, andOf(pre, shown)));
  }
  Value orShown(Value app, Value shown) {
    return create<mlir::smt::OrOp>(boolType(),
                                   llvm::SmallVector<Value>{app, shown});
  }
  void setGoalVersion(Value plain, Value goal) {
    goalVersion_[plain] = goal;
    plainVersion_[goal] = plain;
  }

  // Whether a term reads one of `values`, inside its quantifiers too.
  static bool readsAny(Value v, const llvm::DenseSet<Value> &values) {
    llvm::SmallVector<Value> work{v};
    llvm::DenseSet<Value> seen;
    llvm::DenseSet<Operation *> walked;
    while (!work.empty()) {
      Value t = work.pop_back_val();
      if (!seen.insert(t).second)
        continue;
      if (values.contains(t))
        return true;
      Operation *op = t.getDefiningOp();
      if (!op || !walked.insert(op).second)
        continue;
      for (Value o : op->getOperands())
        work.push_back(o);
      bool found = false;
      op->walk([&](Operation *inner) {
        for (Value r : inner->getResults())
          if (values.contains(r))
            found = true;
        for (Value o : inner->getOperands())
          work.push_back(o);
      });
      if (found)
        return true;
    }
    return false;
  }

  // Whether a term reads a quantifier's variable. A call at ground
  // arguments inside a quantifier keeps its definition there alone.
  static bool readsBound(Value v) {
    llvm::SmallVector<Value> work{v};
    llvm::DenseSet<Value> seen;
    while (!work.empty()) {
      Value t = work.pop_back_val();
      if (!seen.insert(t).second)
        continue;
      if (mlir::isa<mlir::BlockArgument>(t))
        return true;
      Operation *op = t.getDefiningOp();
      if (!op)
        continue;
      if (op->getNumRegions() > 0)
        return true;
      for (Value o : op->getOperands())
        work.push_back(o);
    }
    return false;
  }

  // A spec function whose definition can be stated over its own
  // parameters: scalars only, outside any cycle of calls, and calling
  // nothing, so its trigger cannot match a term its own body makes.
  bool definableOverParams(mlir::func::FuncOp callee) {
    if (measureOf(callee) || callee->hasAttr("pia.recursive_group"))
      return false;
    mlir::Block &entry = callee.getBody().front();
    if (entry.getNumArguments() == 0)
      return false; // a constant: ground
    // Integers and Booleans: a float's definition, through its bits or a
    // real, costs the attempt more than it finds.
    auto scalar = [](Type t) {
      return mlir::isa<IntType>(t) || t.isInteger(1);
    };
    for (mlir::BlockArgument a : entry.getArguments())
      if (!scalar(a.getType()) || !sortOf(a.getType()))
        return false;
    for (Type t : callee.getFunctionType().getResults())
      if (!scalar(t) || !sortOf(t))
        return false;
    // A body of arithmetic alone: one that calls a function, as `equiv`
    // calls Ord's `less`, puts new terms under every application, which
    // the theory's axioms then match, and a BtreeNodePair assertion that
    // proved in 17 s timed out.
    bool plain = true;
    callee.walk([&](Operation *op) {
      if (mlir::isa<mlir::func::CallOp, contract::ForallOp, contract::ExistsOp>(
              op))
        plain = false;
    });
    return plain;
  }

  // Asserts, once per query, `forall params. f params = body` with the
  // application as its trigger, the facts the body's unfolding makes
  // joining the conclusion, as a theory axiom's do.
  void defineOverParams(mlir::func::FuncOp callee, unsigned k) {
    if (!definedOverParams_.insert({callee.getOperation(), k}).second)
      return;
    mlir::Block &entry = callee.getBody().front();
    llvm::SmallVector<Type> sorts;
    llvm::SmallVector<std::string> names;
    for (mlir::BlockArgument a : entry.getArguments()) {
      sorts.push_back(sortOf(a.getType()));
      names.push_back("p" + std::to_string(a.getArgNumber()));
    }
    llvm::SmallVector<llvm::StringRef> nameRefs(names.begin(), names.end());
    bool failed = false, stated = false;
    unsigned before = unknowns_;
    auto bindParams = [&](Demand &d, mlir::ValueRange vars) {
      for (mlir::BlockArgument a : entry.getArguments())
        d.values[a] = vars[a.getArgNumber()];
    };
    auto body = [&](OpBuilder &ob, Location, mlir::ValueRange vars) -> Value {
      OpBuilder::InsertionGuard g(b_);
      b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
      ++quantifierDepth_;
      Demand d;
      bindParams(d, vars);
      size_t mark = pendingDefs_.size();
      defsFrom_ = SIZE_MAX;
      forceUnfold_ = callee.getOperation();
      if (!specCall(callee, k, d))
        failed = true;
      forceUnfold_ = nullptr;
      // The result's range and the callee's ensures, which come before
      // the unfolding, are stated where it is called; repeated here they
      // made a false goal time out again (#618).
      if (defsFrom_ == SIZE_MAX)
        failed = true;
      Value facts = boolConst(true);
      for (size_t i = mark; i < pendingDefs_.size(); ++i) {
        nestedDefs_.erase(pendingDefs_[i]);
        if (i < defsFrom_)
          continue;
        facts = andOf(facts, pendingDefs_[i]);
        stated = true;
      }
      pendingDefs_.resize(mark);
      --quantifierDepth_;
      return facts;
    };
    llvm::SmallVector<Value> patternTerms;
    auto patterns = [&](OpBuilder &ob, Location,
                        mlir::ValueRange vars) -> mlir::ValueRange {
      OpBuilder::InsertionGuard g(b_);
      b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
      llvm::SmallVector<Value> flat(vars.begin(), vars.end());
      if (Value t = applySpecFun(callee, k, flat))
        patternTerms.push_back(t);
      else
        failed = true;
      return mlir::ValueRange(patternTerms);
    };
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToEnd(solverBlock_);
    auto q = create<mlir::smt::ForallOp>(
        mlir::TypeRange(sorts), body, llvm::ArrayRef<llvm::StringRef>(nameRefs),
        patterns);
    markOrigin(q, kFromSpec);
    if (failed || !stated || unknowns_ != before) {
      eraseTerm(q);
      return;
    }
    assertTerm(q.getResult());
  }

  // A spec call met while demanding a contract.
  // The contents and the length that a buffer argument passes to a spec
  // function, as its parameter takes them, or nulls.
  std::pair<Value, Value> bufferArg(Value actual, Demand &d) {
    // `old xs` passed to a spec function: xs as it was on entry, with its
    // length, which a slice keeps (ADR 0044, `permutation xs (old xs)`).
    if (auto o = actual.getDefiningOp<contract::OldOp>();
        o && d.oldArrays && o.getValue() == rootOf(o.getValue())) {
      Value inner = o.getValue();
      Value arr = d.oldArrays->lookup(inner);
      Value len = d.lengths.lookup(inner);
      if (!len)
        len = lengths_.lookup(inner);
      return {arr, len};
    }
    (void)demand(actual, d); // a view records its offset and length
    // A view the callee returns, seen from its caller: `result` is the
    // call's own array, not the view of the callee's argument the body
    // made it from, whose offset the caller never learns (#1290). A view
    // whose offset is known, such as a field of a static instance's
    // element, is read through its root below, as before.
    if (Value arr = d.arrays.lookup(actual))
      if (Value len = d.lengths.lookup(actual))
        if (actual == rootOf(actual) ||
            (!d.views.lookup(actual) && !views_.lookup(actual)))
          return {arr, len};
    actual = same(actual);
    Value root = rootOf(actual);
    Value arr = d.arrays.lookup(root);
    Value len = d.lengths.lookup(actual);
    if (!len)
      len = lengths_.lookup(actual);
    if (!arr || !len)
      return {};
    if (actual != root) {
      Value off = d.views.lookup(actual);
      if (!off)
        off = views_.lookup(actual);
      // A view needs a fact about a fresh array, which a quantifier cannot
      // hold, unless it starts at 0 and is its root.
      unsigned k = strideOf(actual);
      if (!off || (quantifierDepth_ > 0 && (!isZeroBV(off) || k != 1)))
        return {};
      arr = viewArray(arr, off, len, /*reuse=*/true, k);
    }
    return {arr, len};
  }

  // Whether `v`, as `d` reads it, may be outside its type (maybeOutside).
  bool outsideIn(Value v, Demand &d) {
    Demand *prev = cur_;
    cur_ = &d;
    bool outside = maybeOutside(v);
    cur_ = prev;
    return outside;
  }

  // A demand made inside another reads the faces that one reads: memory
  // before a call among them.
  void inheritFaces(Demand &from, Demand &to) {
    for (auto &[k, arr] : from.arrays)
      if (faces_.count(k))
        to.arrays[k] = arr;
  }

  // A spec function that returns a cast of its bytes, `carve b o n`, is its
  // body at the call: the view reads the caller's face (ADR 0130, decision
  // 4), which an uninterpreted function of the bytes' array could not.
  Value inlineFacedView(mlir::func::CallOp call, unsigned k, Demand &d) {
    mlir::func::FuncOp callee = calleeOf(call);
    if (!callee || callee.isExternal() || call->hasAttr("pia.unsafe") ||
        !mlir::isa<SliceType>(call.getResult(k).getType()))
      return Value();
    if (!isSpecFunction(callee) && !isPureFunction(callee))
      return Value();
    // Its precondition is a goal where it is called, as for any spec call.
    mlir::Block &entry = callee.getBody().front();
    Value ret;
    callee.walk([&](mlir::func::ReturnOp r) {
      if (k < r.getNumOperands())
        ret = r.getOperand(k);
    });
    if (!ret || !castSource(ret))
      return Value();
    Demand body;
    body.call = true;
    body.before = d.before;
    inheritFaces(d, body);
    for (unsigned i = 0; i < call.getNumOperands(); ++i) {
      Value formal = entry.getArgument(i), actual = call.getOperand(i);
      if (mlir::isa<ArrayType, SliceType>(actual.getType())) {
        if (holdsSlices(actual.getType()))
          return Value();
        auto [arr, len] = bufferArg(actual, d);
        if (!arr || !len)
          return Value();
        body.arrays[formal] = arr;
        body.lengths[formal] = len;
        if (auto at = bytesAt(actual, d.views); at.first)
          body.alias[formal] = at;
        continue;
      }
      Value t = demand(actual, d);
      if (!t)
        return Value();
      body.values[formal] = t;
      if (outsideIn(actual, d))
        body.computed.insert(formal);
    }
    if (!demand(ret, body))
      return Value();
    Value key;
    {
      Demand *prev = cur_;
      cur_ = &body;
      key = faceKey(ret);
      cur_ = prev;
    }
    Value off = body.views.lookup(ret), len = body.lengths.lookup(ret);
    Value arr = key ? body.arrays.lookup(key) : Value();
    if (!key || !off || !len || !arr)
      return Value();
    Value v = call.getResult(k);
    d.faced[v] = key;
    d.views[v] = off;
    d.lengths[v] = len;
    d.arrays[key] = arr;
    return bv(0); // a placeholder: buffers are not terms
  }

  // inlineFacedView where the walk meets the call: its result reads the
  // face, with its offset and length, instead of a fresh array.
  void walkFacedView(mlir::func::CallOp call, Value r) {
    Demand w;
    for (Value a : call.getOperands()) {
      if (mlir::isa<ArrayType, SliceType>(a.getType())) {
        a = same(a);
        Value root = rootOf(a);
        Value arr = arrays_.lookup(root), len = lengths_.lookup(a);
        if (!arr || !len)
          return;
        w.arrays[root] = arr;
        w.lengths[a] = len;
        continue;
      }
      Value t = term(a);
      if (!t)
        return;
      w.values[a] = t;
    }
    if (!inlineFacedView(call, mlir::cast<mlir::OpResult>(r).getResultNumber(),
                         w))
      return;
    Value key = w.faced.lookup(r);
    walkFaced_[r] = key;
    views_[r] = w.views.lookup(r);
    lengths_[r] = w.lengths.lookup(r);
  }
  llvm::DenseMap<Value, Value> walkFaced_; // walkFacedView's results

  // A call with effects that `demand` meets, such as one in a callee's
  // precondition at its call site: a fresh value that meets the callee's
  // postcondition where its precondition holds, as stepping the call in
  // the caller's own contract gives it. Without it the value was any
  // value at all, so `requires ok x && more x` could not meet a callee's
  // `requires ok x && more x` (#1390). Two such calls are not known
  // equal; only the contract says what each is.
  Value effectCall(mlir::func::CallOp call, unsigned k, Demand &d) {
    mlir::func::FuncOp callee = calleeOf(call);
    if (!callee || callee.isExternal() || callee.getBody().empty() ||
        call->hasAttr("pia.unsafe") || quantifierDepth_ > 0 ||
        k >= call.getNumResults() ||
        llvm::is_contained(ensuresStack_, callee.getOperation()))
      return Value();
    mlir::Block &entry = callee.getBody().front();
    if (entry.getNumArguments() != call.getNumOperands())
      return Value();
    unsigned before = unknowns_;
    Demand post;
    post.call = true;
    post.before = d.before;
    for (unsigned i = 0; i < call.getNumOperands(); ++i) {
      Value actual = call.getOperand(i);
      // Only calls that read: one that writes an argument keeps the call
      // an unknown. A buffer it reads is its contents and length here, as
      // for a pure call (demandSpecCall); `old` of one is left unknown.
      Value formal = entry.getArgument(i);
      if (callWrites(call, i))
        return Value();
      if (outsideIn(actual, d))
        post.computed.insert(formal);
      if (mlir::isa<ArrayType, SliceType>(actual.getType())) {
        if (actual.getDefiningOp<contract::OldOp>())
          return Value();
        auto [arr, len] = bufferArg(actual, d);
        if (!arr || !len)
          return Value();
        post.arrays[formal] = arr;
        post.lengths[formal] = len;
        if (auto at = bytesAt(actual, d.views); at.first)
          post.alias[formal] = at;
        if (holdsSlices(actual.getType())) {
          Value root = rootOf(actual);
          Value lens = d.inner.lookup(root);
          if (!lens)
            lens = innerLengths_.lookup(root);
          if (!lens)
            return Value();
          if (actual != root) {
            Value off = d.views.lookup(actual);
            if (!off)
              off = views_.lookup(actual);
            lens = viewArray(lens, off, len);
          }
          post.inner[formal] = lens;
        }
        continue;
      }
      Value t = demand(actual, d);
      if (!t)
        return Value();
      post.values[formal] = t;
    }
    post.oldArrays = post.arrays;
    post.oldInner = post.inner;
    llvm::SmallVector<Value> results;
    for (Type t : callee.getFunctionType().getResults()) {
      std::optional<Value> h = havoc(t);
      if (!h)
        return Value();
      results.push_back(*h);
    }
    Value facts = boolConst(true);
    callee.walk([&](mlir::func::ReturnOp ret) {
      for (unsigned j = 0; j < ret.getNumOperands() && j < results.size();
           ++j) {
        auto prev = post.values.find(ret.getOperand(j));
        if (prev != post.values.end()) {
          if (prev->second)
            facts = andOf(facts, eq(results[j], prev->second));
          continue;
        }
        post.values[ret.getOperand(j)] = results[j];
      }
    });
    ensuresStack_.push_back(callee.getOperation());
    Value pre = argsInRange(entry, post);
    bool ok = true;
    for (auto r : entry.getOps<contract::RequiresOp>()) {
      Value p = demand(r.getPredicate(), post);
      if (!p)
        ok = false;
      else
        pre = andOf(pre, p);
    }
    callee.walk([&](contract::EnsuresOp e) {
      Value p = demand(e.getPredicate(), post);
      if (!p)
        ok = false;
      else
        facts = andOf(facts, p);
    });
    ensuresStack_.pop_back();
    if (!ok || unknowns_ != before) {
      unknowns_ = before;
      return Value();
    }
    assume(implies(pre, facts));
    return results[k];
  }

  Value demandSpecCall(mlir::func::CallOp call, unsigned k, Demand &d) {
    mlir::func::FuncOp callee = calleeOf(call);
    if (!callee || callee.isExternal())
      return Value();
    if (!specFunsOf(callee) && !ensurePureSpecFun(callee))
      return Value();
    mlir::Block &entry = callee.getBody().front();
    Demand args;
    args.call = true;
    args.before = d.before;
    inheritFaces(d, args);
    struct Through {
      Value formal, param;
      IntType type;
    };
    llvm::SmallVector<Through> through;
    for (unsigned i = 0; i < call.getNumOperands(); ++i) {
      Value formal = entry.getArgument(i), actual = call.getOperand(i);
      if (mlir::isa<ArrayType, SliceType>(actual.getType())) {
        auto [arr, len] = bufferArg(actual, d);
        if (!arr || !len)
          return Value();
        args.arrays[formal] = arr;
        args.lengths[formal] = len;
        {
          Value a = actual;
          while (auto o = a.getDefiningOp<contract::OldOp>())
            a = o.getValue();
          if (a.getDefiningOp<SliceOp>() || d.computed.contains(a)) {
            args.computed.insert(formal);
            if (cannotContradict(callee)) {
              args.loose.insert(formal);
            } else if (d.onPath.contains(a)) {
              args.onPath.insert(formal);
              args.path = d.path;
            }
          }
          if (a.getDefiningOp<LoadOp>())
            args.loaded.insert(formal);
        }
        if (auto at = bytesAt(actual, d.views); at.first)
          args.alias[formal] = at;
        // `old xs` of a buffer of slices passes its elements' lengths as
        // they were too, or the call cannot be made and stands for an
        // unknown: `used (old g) z` after a call writing g did not meet
        // the callee's frame `old (used g z)` (#1130).
        if (auto o = actual.getDefiningOp<contract::OldOp>();
            o && d.oldArrays && o.getValue() == rootOf(o.getValue())) {
          if (holdsSlices(actual.getType())) {
            Value lens = d.oldInner ? d.oldInner->lookup(o.getValue())
                                    : entryInner_.lookup(o.getValue());
            if (!lens)
              return Value();
            args.inner[formal] = lens;
          } else if (testsMoved(callee, i)) {
            if (Value held = d.oldInner ? d.oldInner->lookup(o.getValue())
                                        : entryInner_.lookup(o.getValue()))
              args.inner[formal] = held;
          }
          continue;
        }
        Value root = rootOf(actual);
        // A buffer of slices passes its elements' lengths; one whose slots
        // the spec function tests, which are full (#1141).
        bool slots = !holdsSlices(actual.getType()) && testsMoved(callee, i);
        if (holdsSlices(actual.getType()) || slots) {
          Value lens = d.inner.lookup(root);
          if (!lens) lens = innerLengths_.lookup(root);
          // The function's own buffer, as it is now: the state is made
          // when first asked for.
          if (!lens && slots && !d.oldArrays &&
              fn_->isAncestor(root.getParentRegion()->getParentOp()))
            lens = heldOf(root);
          if (!lens) return Value();
          if (actual != root) {
            Value off = d.views.lookup(actual);
            if (!off) off = views_.lookup(actual);
            lens = viewArray(lens, off, len);
          }
          args.inner[formal] = lens;
        }
      } else {
        Value t = demand(actual, d);
        if (!t)
          return Value();
        // An argument the spec body computed, `k - 1`, is exact, and may
        // be outside the parameter's type; a parameter, a load, an imported
        // function's result or a constant is not.
        // `old` of one of those is the same value as it was on entry, and
        // one widened into the parameter's type is inside it.
        Value root = actual;
        for (;;) {
          if (auto o = root.getDefiningOp<contract::OldOp>()) {
            root = o.getOperand();
            continue;
          }
          auto c = root.getDefiningOp<ConvertOp>();
          if (c && c.isWidening() && c.getType() == formal.getType()) {
            root = c.getInput();
            continue;
          }
          break;
        }
        Operation *def = root.getDefiningOp();
        if (def && !mlir::isa<LoadOp, ArbitraryOp>(def) &&
            !def->hasTrait<mlir::OpTrait::ConstantLike>())
          args.computed.insert(formal);
        if (!def && d.computed.contains(root))
          if (auto it = mlir::dyn_cast<IntType>(formal.getType()))
            through.push_back({formal, root, it});
        args.values[formal] = t;
        {
          Value a = actual;
          while (auto o = a.getDefiningOp<contract::OldOp>())
            a = o.getValue();
          if (a.getDefiningOp<LoadOp>())
            args.loaded.insert(formal);
        }
      }
    }
    // A parameter of the call being unfolded whose own argument was
    // computed is outside its type where that call is (argsInRange), as `k`
    // is in `cap k` while unfolding `s (k - 1)` at k = 0. The facts this
    // call's unfolding states would be claimed of `cap (0 - 1)`, which no
    // proof covered: beside its result range `0 <= cap (0 - 1)`, a
    // definition `cap (0 - 1) = -2` contradicts, and proves any goal
    // (#958). A call already guarded, by a computed argument or a
    // precondition, takes the parameter's range into its guard, as the
    // call it came through did. One that is not gets the parameter held to
    // its type: itself where it is inside, so the call's facts are its own,
    // and the type's least value where not, where they are true facts of
    // another call. Its facts stay unguarded equations, which the solver
    // substitutes away; a guard on each would not let it, and the queries
    // grow tenfold (json_shape_route_run.pia).
    //
    // A callee whose facts cannot contradict each other at any argument
    // needs neither: one with no recursion, no postcondition and only
    // boolean results, whose only fact is a definition by a term. Its
    // parameters stay computed for the calls inside it, which are kept by these
    // same rules, but out of its guard. Holding the hundred fields of a map's
    // `valid` instead took SparseHash's goals past the solver's limit.
    if (!through.empty()) {
      bool guarded = !args.computed.empty() ||
                     !entry.getOps<contract::RequiresOp>().empty();
      bool consistent = !guarded && cannotContradict(callee);
      for (const Through &p : through) {
        // A call of code's passes its path down with its arguments.
        if (d.onPath.contains(p.param) && !consistent) {
          args.computed.insert(p.formal);
          args.onPath.insert(p.formal);
          args.path = d.path;
          continue;
        }
        if (guarded || consistent) {
          args.computed.insert(p.formal);
          if (consistent)
            args.loose.insert(p.formal);
          continue;
        }
        Value &h = d.held[{p.param, p.type}];
        if (!h) {
          Value t = args.values.lookup(p.formal);
          h = ite(inRange(t, p.type), t, bv(p.type.getLo()));
        }
        args.values[p.formal] = h;
      }
    }
    return specCall(callee, k, args);
  }

  // Whether a spec function's facts at any arguments, its definition and
  // its result's range, hold together: it is not recursive, so its
  // definition is a term; its results are booleans, with no range the
  // term might leave; and it has no postcondition.
  static bool cannotContradict(mlir::func::FuncOp f) {
    if (measureOf(f) || f->hasAttr("pia.recursive_group"))
      return false;
    if (!f.getBody().front().getOps<contract::EnsuresOp>().empty())
      return false;
    if (!llvm::all_of(f.getFunctionType().getResults(),
                      [](Type t) { return t.isInteger(1); }))
      return false;
    bool self = false;
    f.walk([&](mlir::func::CallOp c) {
      self = self || c.getCallee() == f.getSymName();
    });
    return !self;
  }

  // --- demand encoding ---------------------------------------------------

  // Under `old`, a call the walk has already stepped, with its contract
  // assumed, is already that value when its postconditions do not read
  // memory, so demanding it needs no uninterpreted function.
  bool steppedOldCall(mlir::func::CallOp call, Value v, const Demand &d) {
    if (!d.envForBlockArgs || !env_.lookup(v))
      return false;
    return llvm::none_of(
               call.getOperandTypes(),
               [](Type t) { return mlir::isa<ArrayType, SliceType>(t); }) ||
           !ensuresReadMemory(calleeOf(call));
  }

  Value demand(Value v, Demand &d) {
    struct Scope {
      Demand *&cur, *prev;
      ~Scope() { cur = prev; }
    } scope{cur_, cur_};
    cur_ = &d;
    if (Value t = d.values.lookup(v)) return t;
    if (Value t = d.memo.lookup(v)) return t;
    // A record with no fields has one value: the closure of a lambda that
    // captures nothing is the same whatever made it (ADR 0044).
    if (auto r = mlir::dyn_cast<RecordType>(v.getType()))
      if (r.getFieldTypes().empty() && !(fn_ && fn_->hasAttr("pia.generic_proof"))) {
        std::string key = r.getName().str();
        auto it = unitValues_.find(key);
        if (it == unitValues_.end())
          it = unitValues_.emplace(key, declare(sortOf(r), "", false)).first;
        return it->second;
      }
    if (d.envOutside) {
      Operation *def = v.getDefiningOp();
      mlir::Region *r = v.getParentRegion();
      bool inside = def ? d.envOutside->isAncestor(def)
                        : d.envOutside->isProperAncestor(r->getParentOp()) ||
                              r->getParentOp() == d.envOutside;
      if (!inside) return env_.lookup(v);
    }
    Operation *op = v.getDefiningOp();
    if (!op) return d.envForBlockArgs ? env_.lookup(v) : Value();
    Value result;
    if (auto old = mlir::dyn_cast<contract::OldOp>(op);
        old && d.oldArrays && mlir::isa<ArrayType, SliceType>(v.getType()) &&
        old.getValue() == rootOf(old.getValue()) &&
        d.oldArrays->lookup(old.getValue())) {
      // `old xs` of a whole buffer: its memory before, which a load through
      // it reads, with its length, which a slice keeps. A record's slice
      // field is a parameter of its own once records are scalarized, so
      // `old g.st.slot` in a callee's `ensures` is one of these, at a call
      // as in the callee's own proof (#1304).
      Value inner = old.getValue();
      d.arrays[v] = d.oldArrays->lookup(inner);
      Value len = d.lengths.lookup(inner);
      if (!len)
        len = lengths_.lookup(inner);
      if (len)
        d.lengths[v] = len;
      if (holdsSlices(v.getType()))
        if (Value lens = d.oldInner ? d.oldInner->lookup(inner)
                                    : entryInner_.lookup(inner))
          d.inner[v] = lens;
      result = bv(0); // a placeholder: buffers are not terms
    } else if (auto old = mlir::dyn_cast<contract::OldOp>(op)) {
      Demand inner = d;
      inner.memo.clear();
      if (d.oldArrays) {
        inner.arrays = *d.oldArrays;
        inner.inner = d.oldInner ? *d.oldInner : entryInner_;
        inner.before = true;
      }
      result = demand(old.getValue(), inner);
      // `old xs.[i]` of a slice element: its contents and length, as the
      // load found them in the entry memory, are the old value's. They
      // were recorded in `inner`, a copy, so without this the old slice
      // had none, and each read of it became an unknown that did not
      // depend on i (#1500).
      if (result && mlir::isa<ArrayType, SliceType>(v.getType())) {
        Value in = old.getValue();
        if (Value arr = inner.arrays.lookup(in))
          d.arrays[v] = arr;
        if (Value len = inner.lengths.lookup(in))
          d.lengths[v] = len;
        if (Value lens = inner.inner.lookup(in))
          d.inner[v] = lens;
        if (Value off = inner.views.lookup(in))
          d.views[v] = off;
      }
    } else if (mlir::isa<contract::ForallOp, contract::ExistsOp>(op)) {
      result = quantifier(op, d);
    } else if (auto ifOp = mlir::dyn_cast<mlir::scf::IfOp>(op)) {
      Value c = demand(ifOp.getCondition(), d);
      auto thenY = mlir::cast<mlir::scf::YieldOp>(
          ifOp.getThenRegion().front().getTerminator());
      auto elseY = mlir::cast<mlir::scf::YieldOp>(
          ifOp.getElseRegion().front().getTerminator());
      unsigned i = mlir::cast<mlir::OpResult>(v).getResultNumber();
      Value t = demand(thenY.getOperand(i), d);
      Value e = demand(elseY.getOperand(i), d);
      if (c && t && e) result = ite(c, t, e);
    } else if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
               call && calleeOf(call) &&
               calleeOf(call)->hasAttr("pia.generic_eq")) {
      Value a = demand(call.getOperand(0), d), b = demand(call.getOperand(1), d);
      if (a && b) result = eq(a, b);
    } else if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
               call && isAbstract(calleeOf(call))) {
      // A buffer is its contents and its length, as the abstract
      // function's domain has it.
      llvm::SmallVector<Value> args;
      for (Value a : call.getOperands()) {
        if (mlir::isa<ArrayType, SliceType>(a.getType())) {
          auto [arr, len] = bufferArg(a, d);
          args.push_back(arr);
          args.push_back(len);
          if (holdsSlices(a.getType()))
            args.push_back(innerArg(a, d, len));
        } else {
          args.push_back(demand(a, d));
        }
      }
      unsigned k = mlir::cast<mlir::OpResult>(v).getResultNumber();
      if (call.getNumResults() == 1 || !mlir::isa<ArrayType>(v.getType()))
        result = abstractCall(calleeOf(call), args, k);
      // A slice result is a buffer: its contents and its length, which
      // later reads and `len` find, with a placeholder value (#1368).
      if (Value len = abstractLen(calleeOf(call), args, k);
          len && result && mlir::isa<mlir::smt::ArrayType>(result.getType())) {
        d.arrays[v] = result;
        d.lengths[v] = len;
        result = bv(0);
      }
    } else if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
               call &&
               (result = inlineFacedView(
                    call, mlir::cast<mlir::OpResult>(v).getResultNumber(),
                    d))) {
    } else if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
               call && !call->hasAttr("pia.unsafe") &&
               (isSpecFunction(calleeOf(call)) ||
                definesValue(calleeOf(call)) || contractOnly(calleeOf(call)) ||
                (isPureFunction(calleeOf(call)) &&
                 !steppedOldCall(call, v, d)))) {
      result = demandSpecCall(call, mlir::cast<mlir::OpResult>(v).getResultNumber(), d);
      // A fixed array returned by a spec function (ADR 0088, section 5):
      // the call's term is the array, which indexing and later calls find
      // among the arrays; the value is a placeholder, as for any buffer.
      if (auto at = mlir::dyn_cast<ArrayType>(v.getType());
          result && at && mlir::isa<mlir::smt::ArrayType>(result.getType())) {
        d.arrays[v] = result;
        d.lengths[v] = bv(static_cast<int64_t>(at.getLength()));
        result = bv(0);
      }
    } else {
      llvm::SmallVector<Value> operands;
      for (Value o : op->getOperands()) operands.push_back(demand(o, d));
      llvm::SmallVector<Value> results;
      if (semantics(op, operands, d.arrays, d.lengths, d.views, results,
                    &d.inner))
        result = results[mlir::cast<mlir::OpResult>(v).getResultNumber()];
    }
    // Under `old`, a call the walk has already stepped, with its contract
    // assumed, is that value: its operands are the entry values there too,
    // unless it reads a buffer, whose memory `old` reads from entry.
    if (!result)
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
        if (steppedOldCall(call, v, d))
          result = env_.lookup(v);
    if (!result)
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
        result = effectCall(call,
                            mlir::cast<mlir::OpResult>(v).getResultNumber(), d);
    if (!result) {
      // A call or an op the verifier does not model: any value of its type,
      // or, inside a quantifier, of its type at each value of the bound
      // variables it reads.
      ++unknowns_;
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
          call && calleeOf(call) && isSpecFunction(calleeOf(call)))
        lostSpecCall_ = true;
      if (quantifierDepth_ > 0)
        result = boundUnknown(op, v, d);
      if (!result) {
        auto h = havoc(v.getType());
        if (!h)
          return Value();
        result = *h;
      }
    }
    // A call in a quantifier's body keeps its source text on its term, so
    // a counterexample to the quantifier can name its value (#1264).
    if (auto text = op->getAttrOfType<mlir::StringAttr>("pia.text"))
      if (Operation *t = result.getDefiningOp();
          t && quantifierDepth_ > 0 && t->getNumRegions() == 0 &&
          !t->hasTrait<mlir::OpTrait::ConstantLike>())
        t->setAttr("pia.text", text);
    d.memo[v] = result;
    return result;
  }

  // Whether every parameter that the precondition `r` reads is in
  // `loaded` (#1504).
  static bool readsOnly(contract::RequiresOp r, mlir::Block &entry,
                        const llvm::DenseSet<Value> &loaded) {
    llvm::SmallVector<Value> work{r.getPredicate()};
    llvm::SmallPtrSet<Operation *, 16> seen;
    bool any = false;
    while (!work.empty()) {
      Value v = work.pop_back_val();
      if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
        if (arg.getOwner() != &entry)
          continue;
        if (!loaded.contains(arg))
          return false;
        any = true;
        continue;
      }
      Operation *def = v.getDefiningOp();
      if (!def || !seen.insert(def).second)
        continue;
      for (Value o : def->getOperands())
        work.push_back(o);
    }
    return any;
  }

  // Whether every argument that the precondition `r` of the callee reads
  // is an element loaded from a buffer, now or on entry (`old`): the
  // values a record invariant may be assumed of (#1504).
  static bool readsOnlyLoads(contract::RequiresOp r, mlir::func::CallOp call,
                             mlir::Block &entry) {
    llvm::SmallVector<Value> work{r.getPredicate()};
    llvm::SmallPtrSet<Operation *, 16> seen;
    bool any = false;
    while (!work.empty()) {
      Value v = work.pop_back_val();
      if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
        if (arg.getOwner() != &entry)
          continue;
        Value actual = call.getOperand(arg.getArgNumber());
        while (auto o = actual.getDefiningOp<contract::OldOp>())
          actual = o.getValue();
        if (!actual.getDefiningOp<LoadOp>())
          return false;
        any = true;
        continue;
      }
      Operation *def = v.getDefiningOp();
      if (!def || !seen.insert(def).second)
        continue;
      for (Value o : def->getOperands())
        work.push_back(o);
    }
    return any;
  }

  // An op the verifier does not model, inside a quantifier's body, whose
  // operands read the bound variables: a fresh function of every bound
  // variable in scope that it reads, so each instance has a value of its
  // own (#1304). A fresh constant, declared outside, would say that every
  // instance holds the one same value, which no contract promised: assumed
  // at a call, a callee's `forall (h in ..). mask_at (old s) h = ...` then
  // made every mask equal and proved false goals (#1287). The function's
  // range holds at every argument, asserted once at the top of the query.
  // An op that reads no bound variable gets no value here, and its havoc
  // constant is sound, since it is one value.
  Value boundUnknown(Operation *op, Value v, Demand &d) {
    Type sort = sortOf(v.getType());
    if (!sort)
      return Value();
    // The bound variables the operands' terms read, through any nested
    // quantifier in them too. Buffers are left out: their contents are
    // arrays, not terms, and their placeholders read nothing.
    llvm::DenseSet<Value> read;
    llvm::SmallPtrSet<Operation *, 32> seen;
    llvm::SmallVector<Value> work;
    // A buffer operand reads the bound variables that pick it: `xs.[i]`,
    // a slice element, is a different buffer at each i, so a read of it
    // is a function of i too. Leaving them out made every instance one
    // value, as for an unknown slice under `old` (#1500).
    llvm::SmallVector<Value> buffers;
    llvm::SmallPtrSet<Operation *, 16> picked;
    for (Value o : op->getOperands()) {
      if (mlir::isa<ArrayType, SliceType>(o.getType())) {
        buffers.push_back(o);
        continue;
      }
      if (Value t = demand(o, d))
        work.push_back(t);
    }
    while (!buffers.empty()) {
      Operation *def = buffers.pop_back_val().getDefiningOp();
      if (!def || !picked.insert(def).second)
        continue;
      for (Value o : def->getOperands()) {
        if (mlir::isa<ArrayType, SliceType>(o.getType()))
          buffers.push_back(o);
        else if (Value t = demand(o, d))
          work.push_back(t);
      }
    }
    while (!work.empty()) {
      Value t = work.pop_back_val();
      if (mlir::isa<mlir::BlockArgument>(t)) {
        if (llvm::is_contained(boundVars_, t))
          read.insert(t);
        continue;
      }
      Operation *def = t.getDefiningOp();
      if (!def || !seen.insert(def).second)
        continue;
      def->walk([&](Operation *in) {
        for (Value x : in->getOperands())
          work.push_back(x);
      });
    }
    if (read.empty())
      return Value();
    // In the order they were bound, outermost first, so the function's
    // arguments do not depend on the walk.
    llvm::SmallVector<Value> args;
    for (Value x : boundVars_)
      if (read.contains(x))
        args.push_back(x);
    llvm::SmallVector<Type> domain;
    for (Value a : args)
      domain.push_back(a.getType());
    IntType range;
    if (auto it = mlir::dyn_cast<IntType>(v.getType()))
      range = it;
    else if (mlir::isa<mlir::IndexType>(v.getType()))
      range = indexRange();
    Value f;
    {
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointToStart(solverBlock_);
      f = create<mlir::smt::DeclareFunOp>(
          mlir::smt::SMTFuncType::get(ctx_, domain, sort),
          b_.getStringAttr(cat("pia_", nextName_++)));
      if (range) {
        auto all = create<mlir::smt::ForallOp>(
            mlir::TypeRange(domain),
            [&](OpBuilder &ob, Location, mlir::ValueRange xs) -> Value {
              OpBuilder::InsertionGuard inner(b_);
              b_.setInsertionPoint(ob.getInsertionBlock(),
                                   ob.getInsertionPoint());
              return inRange(create<mlir::smt::ApplyFuncOp>(sort, f, xs),
                             range);
            });
        markOrigin(all, kFromData);
        assertTerm(all.getResult());
      }
    }
    return create<mlir::smt::ApplyFuncOp>(sort, f, mlir::ValueRange(args));
  }

  // Binds a quantifier's variables to its body's arguments. A fixed array
  // (a bound array, or an array field of a bound record once its leaves are
  // split) is an SMT array: indexing finds it among the arrays, with its
  // length fixed by its type (#1336).
  void bindQuantified(Demand &d, mlir::Block &body, mlir::ValueRange vars,
                      Value &range) {
    for (auto [arg, var] : llvm::zip(body.getArguments(), vars)) {
      d.values[arg] = var;
      if (auto it = mlir::dyn_cast<IntType>(arg.getType()))
        range = andOf(range, inRange(var, it));
      auto at = mlir::dyn_cast<ArrayType>(arg.getType());
      if (at && mlir::isa<mlir::smt::ArrayType>(var.getType())) {
        d.arrays[arg] = var;
        d.lengths[arg] = bv(static_cast<int64_t>(at.getLength()));
      }
    }
  }

  // `forall (x in lo..hi). p` and `exists`, as SMT quantifiers over the
  // bound variable's type.
  Value quantifier(Operation *op, Demand &outer) {
    bool isForall = mlir::isa<contract::ForallOp>(op);
    mlir::Block &body = op->getRegion(0).front();
    llvm::SmallVector<Type> sorts;
    for (mlir::BlockArgument a : body.getArguments()) {
      Type s = sortOf(a.getType());
      if (!s) return Value();
      sorts.push_back(s);
    }
    bool failed = false, hadDefs = false;
    Value goalBody, plain;
    bool unshown = false; // its body has one of unshown_
    auto build = [&](OpBuilder &ob, Location, mlir::ValueRange vars) -> Value {
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
      ++quantifierDepth_;
      // Values outside the quantifier come from where the outer encoding
      // takes them: env_ in the walk, or a substitution in a loop's or a
      // callee's contract.
      Demand d = outer;
      d.memo.clear();
      Value range = boolConst(true);
      bindQuantified(d, body, vars, range);
      BoundScope scope(boundVars_, vars);
      auto yield = mlir::cast<contract::YieldOp>(body.getTerminator());
      size_t mark = pendingDefs_.size();
      mlir::Block *savedLoadBlock = bodyLoadBlock_;
      size_t loadMark = bodyLoadRanges_.size();
      bodyLoadBlock_ = ob.getInsertionBlock();
      Value p = demand(yield.getPredicate(), d);
      bodyLoadBlock_ = savedLoadBlock;
      if (!p) {
        failed = true;
        p = boolConst(true);
      }
      llvm::SmallVector<Value> loads(bodyLoadRanges_.begin() + loadMark,
                                     bodyLoadRanges_.end());
      bodyLoadRanges_.resize(loadMark);
      // Spec definitions instantiated at the bound variables hold for every
      // value of them, so they join the range as hypotheses. A nested
      // quantifier's definitions, which are themselves a `forall`, do not:
      // as a hypothesis the solver would have to prove that `forall` before
      // it could use the body. They reach the solver through this
      // quantifier's definitions alone, below.
      hadDefs = hadDefs || pendingDefs_.size() > mark;
      for (size_t k = mark; k < pendingDefs_.size(); ++k) {
        Value def = pendingDefs_[k];
        if (!nestedDefs_.erase(def)) {
          range = andOf(range, def);
          continue;
        }
        eraseTerm(def.getDefiningOp());
      }
      pendingDefs_.resize(mark);
      --quantifierDepth_;
      if (!isForall)
        return andOf(range, p);
      plain = implies(range, p);
      // The goal version: its elements in range, and any `forall` in its
      // body the goal version too. Built beside the plain body, and kept
      // only in the goal version's copy of it.
      if (!failed) {
        unshown = hasUnshown(p);
        Value g = goalTerm(p);
        if (!loads.empty() || g != p) {
          Value inRanges = boolConst(true);
          for (Value l : loads)
            inRanges = andOf(inRanges, l);
          goalBody = implies(range, implies(inRanges, g));
        }
      }
      return plain;
    };
    Operation *q =
        isForall
            ? create<mlir::smt::ForallOp>(mlir::TypeRange(sorts), build)
                  .getOperation()
            : create<mlir::smt::ExistsOp>(mlir::TypeRange(sorts), build)
                  .getOperation();
    markOrigin(q, writtenIn(op));
    if (failed) {
      // The caller treats the quantifier as an unknown bool.
      eraseTerm(q);
      return Value();
    }
    // Over the absolute index where the body applies functions at an
    // offset one, so that a goal naming the cell another way can match it
    // (#1511). Before the goal version is cloned, which then has it too.
    reindexOffsets(q, unfoldedFuns_);
    if (auto binder = op->getAttrOfType<mlir::StringAttr>("pia.binder"))
      q->setAttr("pia.binder", binder);
    if (goalBody) {
      mlir::IRMapping copied;
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointAfter(q);
      Operation *g = b_.clone(*q, copied);
      g->getRegion(0).front().getTerminator()->setOperand(
          0, copied.lookup(goalBody));
      dropFrom(copied.lookup(plain));
      dropFrom(goalBody);
      setGoalVersion(q->getResult(0), g->getResult(0));
    }
    if (unshown)
      unshown_.insert(q->getResult(0));
    // The definitions are facts for every value of the bound variables,
    // whatever the quantifier's polarity, so they are also asserted on
    // their own: as hypotheses alone, an assumed `forall` whose body calls
    // an imported `same` would say nothing until the solver proved its
    // contract at each element, which it cannot (Pia.Core.Algo.Modify's
    // replace at u8). A quantifier nested in another, as `forall (i in ..)
    // (j in ..)` is, hands its definitions to the enclosing one, which
    // asserts them under all the bound variables (#718); otherwise the
    // solver could pick a `same` that breaks its definition at every `j`
    // and make the assumed `forall` say nothing.
    if (hadDefs) {
      bool again = false;
      auto defsOnly = [&](OpBuilder &ob, Location, mlir::ValueRange vars) -> Value {
        OpBuilder::InsertionGuard guard(b_);
        b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
        ++quantifierDepth_;
        Demand d = outer;
        d.memo.clear();
        Value range = boolConst(true);
        bindQuantified(d, body, vars, range);
        BoundScope scope(boundVars_, vars);
        auto yield = mlir::cast<contract::YieldOp>(body.getTerminator());
        size_t mark = pendingDefs_.size();
        if (!demand(yield.getPredicate(), d)) again = true;
        Value defs = boolConst(true);
        for (size_t k = mark; k < pendingDefs_.size(); ++k) {
          nestedDefs_.erase(pendingDefs_[k]);
          defs = andOf(defs, pendingDefs_[k]);
        }
        pendingDefs_.resize(mark);
        --quantifierDepth_;
        return implies(range, defs);
      };
      auto facts = create<mlir::smt::ForallOp>(mlir::TypeRange(sorts), defsOnly);
      markOrigin(facts, writtenIn(op));
      if (again) {
        eraseTerm(facts);
      } else {
        reindexOffsets(facts, unfoldedFuns_);
        if (quantifierDepth_ > 0)
          nestedDefs_.insert(facts.getResult());
        define(facts.getResult());
      }
    }
    return q->getResult(0);
  }

  // An axiom, `forall params. requires ==> ensures`, asserted before the
  // negated goal under its name, once per trigger, each with its pattern.
  void assertAxiom(mlir::func::FuncOp axiom, const AxiomTriggers &triggers) {
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPoint(goalAssert_);
    mlir::Block &entry = axiom.getBody().front();
    std::string name = axiom.getSymName().str();
    sentAxioms_.push_back(name);
    auto fact = [&](Demand &d) -> Value {
      Value pre = boolConst(true), post = boolConst(true);
      for (auto r : entry.getOps<contract::RequiresOp>()) {
        Value p = demand(r.getPredicate(), d);
        if (!p) return Value();
        pre = andOf(pre, p);
      }
      for (auto e : entry.getOps<contract::EnsuresOp>()) {
        Value p = demand(e.getPredicate(), d);
        if (!p) return Value();
        post = andOf(post, p);
      }
      return implies(pre, post);
    };
    auto named = [&](Value t, unsigned k) {
      auto a = create<mlir::smt::AssertOp>(t);
      std::string label = name;
      if (k > 0)
        label += cat("#", k + 1);
      a->setAttr("pia.axiom", b_.getStringAttr(label));
    };
    if (entry.getNumArguments() == 0) {
      Demand d;
      unsigned before = unknowns_;
      if (Value t = fact(d); t && unknowns_ == before)
        named(t, 0);
      else
        lostAxiom_ = true;
      return;
    }
    // A buffer parameter is two bound variables, its contents and its
    // length, as a spec function takes it; a trigger names the buffer only
    // as a theory function's argument, so it binds both.
    llvm::SmallVector<Type> sorts;
    llvm::SmallVector<std::string> names;
    for (mlir::BlockArgument a : entry.getArguments()) {
      Type so = holdsSlices(a.getType()) ? Type() : sortOf(a.getType());
      if (!so) {
        lostAxiom_ = true;
        return;
      }
      sorts.push_back(so);
      auto n = mlir::dyn_cast<mlir::NameLoc>(a.getLoc());
      // A name a quote made fresh, `c#3`, or a primed one, `x'`, is not an
      // SMT-LIB symbol: such characters become `_`.
      std::string name = n ? n.getName().str() : "x";
      for (char &ch : name)
        if (!std::isalnum(static_cast<unsigned char>(ch)) && ch != '_') ch = '_';
      names.push_back(name);
      if (mlir::isa<ArrayType, SliceType>(a.getType())) {
        sorts.push_back(bvType());
        names.push_back(cat(name, "_len"));
        quantifiesBuffers_ = true;
      }
    }
    llvm::SmallVector<llvm::StringRef> nameRefs(names.begin(), names.end());
    // Binds the axiom's parameters to the quantifier's variables.
    auto bind = [&](Demand &d, mlir::ValueRange vars) {
      unsigned i = 0;
      for (mlir::BlockArgument arg : entry.getArguments()) {
        if (mlir::isa<ArrayType, SliceType>(arg.getType())) {
          d.arrays[arg] = vars[i];
          d.lengths[arg] = vars[i + 1];
          axiomArrays_.insert(vars[i]);
          i += 2;
          continue;
        }
        d.values[arg] = vars[i++];
      }
    };
    for (size_t k = 0; k < triggers.triggers.size(); ++k) {
      const Trigger &trigger = triggers.triggers[k];
      bool failed = false;
      unsigned before = unknowns_;
      auto body = [&](OpBuilder &ob, Location, mlir::ValueRange vars) -> Value {
        OpBuilder::InsertionGuard g(b_);
        b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
        ++quantifierDepth_;
        Demand d;
        bind(d, vars);
        Value range = boolConst(true);
        for (mlir::BlockArgument arg : entry.getArguments()) {
          if (auto it = mlir::dyn_cast<IntType>(arg.getType()))
            range = andOf(range, inRange(d.values.lookup(arg), it));
          if (mlir::isa<ArrayType, SliceType>(arg.getType()))
            range = andOf(range, inRange(d.lengths.lookup(arg), indexRange()));
        }
        size_t mark = pendingDefs_.size();
        Value p = fact(d);
        if (!p) {
          failed = true;
          p = boolConst(true);
        }
        // Facts about the terms in the axiom, such as the range of
        // `in_w f`, hold for every value, so they join the conclusion. As
        // hypotheses they would weaken the axiom for terms whose range the
        // query never states, such as `out_w (residual a)`.
        Value facts = boolConst(true);
        for (size_t i = mark; i < pendingDefs_.size(); ++i) {
          nestedDefs_.erase(pendingDefs_[i]);
          facts = andOf(facts, pendingDefs_[i]);
        }
        pendingDefs_.resize(mark);
        --quantifierDepth_;
        return implies(range, andOf(facts, p));
      };
      llvm::SmallVector<Value> patternTerms;
      auto patterns = [&](OpBuilder &ob, Location,
                          mlir::ValueRange vars) -> mlir::ValueRange {
        OpBuilder::InsertionGuard g(b_);
        b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
        ++quantifierDepth_;
        Demand d;
        bind(d, vars);
        size_t mark = pendingDefs_.size();
        for (Value t : trigger.terms) {
          Value v = demand(t, d);
          if (!v) failed = true;
          else patternTerms.push_back(v);
        }
        for (size_t i = mark; i < pendingDefs_.size(); ++i)
          nestedDefs_.erase(pendingDefs_[i]);
        pendingDefs_.resize(mark);  // facts made while building the terms
        --quantifierDepth_;
        return mlir::ValueRange(patternTerms);
      };
      auto q = create<mlir::smt::ForallOp>(mlir::TypeRange(sorts), body,
                                           llvm::ArrayRef<llvm::StringRef>(nameRefs),
                                           patterns);
      markOrigin(q, kFromLaw);
      if (failed || unknowns_ != before) {
        eraseTerm(q);
        lostAxiom_ = true;
        continue;
      }
      named(q.getResult(), static_cast<unsigned>(k));
    }
  }

  mlir::ModuleOp module_;
  const ModuleScan &scan_;
  mlir::func::FuncOp fn_;
  unsigned width_;
  int target_;
  OpBuilder &b_;
  std::vector<Goal> &goals_;
  mlir::MLIRContext *ctx_;
  Location loc_;
  llvm::DenseSet<Operation *> spec_;
  // The spec ops of other functions, whose contracts are encoded at calls.
  llvm::DenseMap<Operation *, llvm::DenseSet<Operation *>> calleeSpec_;

  // Whether `op` only feeds a contract, in this function or in the callee
  // whose contract a call encodes.
  bool isSpecOp(Operation *op) {
    auto f = op->getParentOfType<mlir::func::FuncOp>();
    if (!f || f == fn_) return spec_.contains(op);
    auto it = calleeSpec_.find(f);
    if (it == calleeSpec_.end())
      it = calleeSpec_.try_emplace(f, specOps(f, &scan_.functions)).first;
    return it->second.contains(op);
  }
  mlir::Block *solverBlock_;  // where interpreted functions are declared
  // The query's constants, one for each value.
  llvm::MapVector<mlir::Attribute, Value> constants_;
  // The SMT variables of the quantifiers being built, outermost first.
  llvm::SmallVector<Value> boundVars_;
  struct BoundScope {
    llvm::SmallVectorImpl<Value> &stack;
    size_t mark;
    BoundScope(llvm::SmallVectorImpl<Value> &s, mlir::ValueRange vars)
        : stack(s), mark(s.size()) {
      stack.append(vars.begin(), vars.end());
    }
    ~BoundScope() { stack.resize(mark); }
  };
  llvm::StringMap<Value> interpreted_;
  llvm::StringMap<Value> embedArrays_;
  // Recursive types (ADR 0047): each datatype's constructors at this
  // query's width, those the query uses, and the measures it uses.
  std::map<std::string, RecInfo> recs_;
  std::set<std::string> recUsed_;
  std::vector<Type> bufSorts_;
  bool recSize_ = false, recDepth_ = false;
  // Whether the walk asserts the measures' facts: in a function that
  // recurses or measures a recursive value. And the buffers a payload
  // holds, with the value holding them, for the facts about their
  // elements.
  bool recFacts_ = false;
  llvm::DenseMap<Value, std::pair<Value, RecType>> recHolder_;

  llvm::DenseMap<Value, Value> env_;
  llvm::DenseMap<Value, Value> arrays_, lengths_, entryArrays_;
  // A buffer of slices (ADR 0048): each element's length, an array from
  // index to length, by root buffer; and a slice loaded from one, with the
  // buffer and index it came from, so a write through it reaches the
  // buffer, and every other slice loaded from it sees the write.
  llvm::DenseMap<Value, Value> innerLengths_;
  llvm::DenseMap<Value, Value> entryInner_;  // innerLengths_ on entry
  // A buffer of elements that are linear or have a drop and hold no slices
  // keeps which slots are full in innerLengths_ too, made when something
  // first asks (#1227): 1 for a full slot, 0 for one moved out of, as a
  // slice's length is 0 once it is moved out. Each root's state on entry,
  // the roots written since (whose state is no longer that), and the
  // buffers an `out` result lent, every slot empty.
  llvm::DenseMap<Value, Value> heldEntry_;
  llvm::DenseSet<Value> heldWritten_;
  llvm::DenseSet<Value> outFresh_;
  // Per callee, the parameters a `moved` test reads.
  llvm::DenseMap<Operation *, llvm::SmallVector<bool>> movedParams_;
  llvm::DenseMap<Operation *, bool> anySlot_;
  // The slot's state just before a whole element's first store filled
  // it, for the same element's slice stores (#1141).
  llvm::DenseMap<Operation *, Value> heldBeforeFill_;
  llvm::DenseMap<Value, std::pair<Value, Value>> parent_;
  llvm::DenseMap<Value, llvm::SmallVector<Value>> children_;
  llvm::DenseMap<Value, Value> views_;  // a slice's offset in its root buffer
  llvm::DenseSet<Value> chosen_;  // buffers an `if` chose between branches
  std::vector<Value> pc_;
  // A spec function's body is built as a contract is, with `&&`, `||` and
  // `==>` as eager logic, so an op on the right of one is needed only under
  // its guard (#973). Its goals are asked first without that guard, as
  // they always were, and only a function where one of them fails is asked
  // again with every guard on the path condition (verifyModule): the
  // guards bring their left operands into the query, which can make a goal
  // that never needed them much costlier.
  bool guards_ = false;
  unsigned guardDepth_ = 0; // how many guards the current op is under
  std::vector<ParamSymbols> params_;
  std::vector<Decl> decls_, witnesses_;
  int counter_ = 0;
  int nextName_ = 0;
  int ownNames_ = INT_MAX; // the first name only the target's query has
  int quantifierDepth_ = 0;
  // Floats as reals (ADR 0038): on when a contract uses `to_real`, and the
  // real value of each float term made outside a quantifier.
  bool floatReals_ = false;
  // Whether the function being proved is called from a loop placed on the
  // GPU (ModuleScan).
  bool deviceFn_ = false;
  llvm::DenseMap<Value, Value> floatReal_;
  // Active `@fp(reassoc)` additive loop reductions (ADR 0038, step 4): maps
  // each reduction AddFOp/SubFOp inside a unit-step `scf.for` to its trip
  // count (as a real) and accumulator operand index.
  struct ReassocReduction {
    Value count;
    unsigned accIdx = 0;
    bool isSub = false;
  };
  llvm::DenseMap<Operation *, ReassocReduction> reassocReductions_;
  // Spec functions (ADR 0023, group 5): one uninterpreted function per
  // result, the definitions being unfolded, and definitions made inside a
  // quantifier, which it takes as hypotheses.
  // Node-based: specFunsOf returns pointers into it.
  std::unordered_map<Operation *, llvm::SmallVector<Value>> specFuns_;
  // Where specFunsOf declares, the functions it was asked for, and the last
  // declaration of each it declared, by its place in the module.
  Operation *specMark_ = nullptr;
  llvm::DenseSet<Operation *> specAsked_;
  std::map<size_t, Operation *> specEnds_;
  // The definitions of a counter's sums, and where define() collects
  // instead of asserting (costSum).
  std::vector<Value> costDefs_;
  std::vector<Value> *collectDefs_ = nullptr;
  // Pia.Math.Cost.sadd, once looked up (costSum).
  mlir::func::FuncOp sadd_;
  bool saddLooked_ = false;
  // The spec functions whose definitions a call has unfolded. A quantifier
  // is not restated over the absolute index at their applications
  // (reindexOffsets): a bare trigger would instantiate it at every one,
  // and each unfolding brings terms of its own (Pia.Llm.Tokenizer's `vt`).
  llvm::DenseSet<Value> unfoldedFuns_;
  // The length function of each abstract function with a slice result.
  llvm::DenseMap<std::pair<Operation *, unsigned>, Value> abstractLens_;
  // How many of pc_'s guards come from something other than an `if` that
  // yields a value: a statement `if`, a loop or an iteration.
  unsigned statementGuards_ = 0;
  struct FirstPureCall {
    Demand args;
    llvm::SmallVector<Value> results;
    llvm::SmallVector<Value> pc;
    Operation *after = nullptr;
  };
  llvm::DenseMap<Operation *, FirstPureCall> firstPureCall_;
  llvm::DenseMap<Operation *, bool> pureFunction_;
  llvm::SmallVector<Operation *> specStack_, ensuresStack_;
  std::vector<Value> pendingDefs_;
  // Spec results defined over their own parameters in this query, and the
  // one whose definition is being built (#618).
  std::set<std::pair<Operation *, unsigned>> definedOverParams_;
  Operation *forceUnfold_ = nullptr;
  // The function whose own call runMeaning is about to state.
  Operation *meaningOf_ = nullptr;
  // Whether this query states those definitions, and whether it met a
  // call that would have one: the goal's attempt with them (#618).
  bool paramDefs_ = false, wantsParamDefs_ = false;
  llvm::DenseSet<Value> definedApps_;
  size_t defsFrom_ = 0;
  // The definitions of quantifiers nested in another (see `quantifier`):
  // facts for the enclosing quantifier's definitions, never hypotheses.
  llvm::DenseSet<Value> nestedDefs_;
  unsigned unknowns_ = 0;  // values demand() could not encode
  bool done_ = false;
  // Theories (ADR 0036): the theory functions the query applies, the
  // negated goal (axioms are asserted before it, so it stays last for
  // slicing), and the axioms sent.
  std::set<std::string> theoryFuns_;
  std::set<std::string> sorts_;  // the theory sorts the query uses
  mlir::smt::AssertOp goalAssert_;
  // For the core file: the operation being stepped through, and the one
  // each assertion was made at.
  bool trackSteps_ = false;
  Operation *step_ = nullptr;
  llvm::DenseMap<Operation *, Operation *> steps_;
  std::vector<std::string> sentAxioms_;
  bool quantifiesBuffers_ = false; // an axiom sent binds a buffer
  std::vector<std::string> sentAssumes_;
  std::vector<std::string> sentContracts_; // callees whose ensures it assumed
  std::vector<std::string> untrackedContracts_; // those as definitions
  unsigned minFuel_ = 0;  // a lemma's @fuel (ADR 0036, tactics)
  bool truncated_ = false;  // an unfolding stopped at the fuel (#188)
  // A spec function's call that demand() could not encode, such as one on
  // the slice another spec function returns: any value stands for it.
  bool lostSpecCall_ = false;
  // ADR 0063: the opaque functions revealed where the walk is, how many
  // each open block revealed, the calls whose definition an opaque
  // function kept out (for a later reveal), and the opaque functions a
  // query used without their definition, for the hint.
  llvm::SmallVector<llvm::StringRef> revealed_;
  // The reveals of a `with f, g` met with its first one, and so done.
  llvm::SmallPtrSet<Operation *, 4> skipReveals_;
  llvm::SmallVector<unsigned> blockReveals_;
  struct Hidden {
    mlir::func::FuncOp callee;
    unsigned k;
    Demand args;
    Value app;
  };
  std::vector<Hidden> hiddenCalls_;
  // The facts assertTerm() has asserted, in order, and the calls whose facts
  // are known (specCall): which of facts_ and hiddenCalls_ each brought,
  // while the walk had `knownRevealed_` revealed.
  struct KnownCall {
    std::pair<size_t, size_t> facts, hidden;
  };
  std::vector<Value> facts_;
  std::unordered_map<TermKey::Words, KnownCall, TermKey::Hash> knownCalls_;
  llvm::SmallVector<llvm::StringRef> knownRevealed_;
  TermKey callKey_;
  unsigned declared_ = 0; // symbols declared, by any name
  std::set<std::string> opaqueHidden_;
  bool probes_ = false;   // reachability probes on match arms (#685)
  bool trackPremises_ = false; // label derived premises (#758)
  unsigned premiseLabels_ = 0;
  llvm::DenseMap<Operation *, unsigned> invariantIds_;
  bool lostAxiom_ = false;
  bool vacuity_ = false;  // the target's hypotheses, without its negation
};

// Values in the bit-vector encoding are signed and wide enough for every
// exact intermediate. Sums and differences of 64-bit values need 66 bits,
// so the floor is 68. A product needs the bits of its exact range, which
// the operands' types bound: `u8 * u8` fits in 17 bits, while `u64 * u64`
// needs 130. So the width is chosen per function, from the products the
// function and its callees (whose contracts it encodes) can compute, rather than once
// for the whole module (docs/verifier.md, "Encoding").
constexpr unsigned kBaseWidth = 68;
constexpr unsigned kWideWidth = 132;

// The signed bits an exact product of values of these types can need.
unsigned productBits(Type lhs, Type rhs) {
  auto a = mlir::dyn_cast<IntType>(lhs), c = mlir::dyn_cast<IntType>(rhs);
  if (!a || !c) return kWideWidth;  // index operands: up to 2^64 - 1
  constexpr unsigned w = 2 * kBoundWidth + 2;
  APInt corners[2][2] = {{a.getLo().sextOrTrunc(w), a.getHi().sextOrTrunc(w)},
                         {c.getLo().sextOrTrunc(w), c.getHi().sextOrTrunc(w)}};
  unsigned bits = 0;
  for (const APInt &x : corners[0])
    for (const APInt &y : corners[1])
      bits = std::max(bits, (x * y).getSignificantBits());
  return bits;
}

// The type whose bounds hold v's values: the source of a widening
// conversion, else v's own.
IntType sourceType(Value v) {
  if (auto c = v.getDefiningOp<ConvertOp>())
    if (c.isWidening())
      if (auto from = mlir::dyn_cast<IntType>(c.getInput().getType()))
        return from;
  return mlir::dyn_cast<IntType>(v.getType());
}

// `symbols`, when given, indexes the module's functions; verifyModule
// makes it once for all of them.
unsigned encodingWidth(mlir::ModuleOp module, mlir::func::FuncOp fn,
                       mlir::SymbolTable *symbols = nullptr) {
  unsigned need = 0;
  // The walk below meets every call of every function `fn` reaches, and a
  // module's lookupSymbol scans all its operations: in a file of a few
  // hundred functions, called for each of them, that made this a seventh
  // of verifying it (#878).
  auto calleeOf = [&](mlir::func::CallOp call) {
    mlir::StringAttr name = call.getCalleeAttr().getAttr();
    if (symbols)
      if (auto f = symbols->lookup<mlir::func::FuncOp>(name))
        return f;
    return module.lookupSymbol<mlir::func::FuncOp>(name);
  };
  llvm::SmallPtrSet<Operation *, 8> seen;
  llvm::SmallVector<mlir::func::FuncOp> work{fn};
  while (!work.empty()) {
    mlir::func::FuncOp f = work.pop_back_val();
    if (!seen.insert(f.getOperation()).second) continue;
    f.walk([&](Operation *op) {
      if (auto m = mlir::dyn_cast<MulOp>(op))
        need = std::max(need, productBits(m.getLhs().getType(),
                                          m.getRhs().getType()));
      // `a << b` is a product with 2^b, b below a's storage width. The
      // operands are often widened to the result's type first, as in
      // `1usize << s` or a `k : int{0..2^24}` shifted where a usize is
      // expected; the values are still those of the constant or of the
      // narrower source, so their bounds decide the width (#1507).
      if (auto s = mlir::dyn_cast<ShlOp>(op)) {
        auto a = mlir::cast<IntType>(s.getLhs().getType());
        unsigned shift = a.getStorageWidth() - 1;
        if (auto b = sourceType(s.getRhs()))
          if (!b.getHi().isNegative() && b.getHi().ult(shift))
            shift = b.getHi().getZExtValue();
        unsigned bits;
        if (auto c = s.getLhs().getDefiningOp<ConstantOp>()) {
          bits = c.getValue().getSignificantBits();
        } else {
          IntType from = sourceType(s.getLhs());
          bits = std::max(from.getLo().getSignificantBits(),
                          from.getHi().getSignificantBits());
        }
        need = std::max(need, bits + shift);
      }
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
        if (auto callee = calleeOf(call))
          work.push_back(callee);
    });
  }
  // Two bits of headroom, as for sums: the exact result, then one more
  // operation on it before an overflow goal reduces it.
  return need + 2 <= kBaseWidth ? kBaseWidth : kWideWidth;
}

// A goal's query as the encoder made it: what solving reads (the base,
// Solve.h), and what only the report and the encoder's callers read.
// Whether a term is a constant, which makes a product or a quotient linear.
bool isConstantTerm(Value v) {
  Operation *def = v.getDefiningOp();
  return def &&
         mlir::isa<mlir::smt::BVConstantOp, mlir::smt::IntConstantOp>(def);
}

// What the query in `block` holds (QueryShape), counted on its ops rather
// than on its text, so a count is exact and costs one walk.
QueryShape shapeOf(mlir::Block &block) {
  QueryShape s;
  s.counted = true;
  auto count = [&](Operation *op) {
    if (mlir::isa<mlir::smt::DeclareFunOp, mlir::smt::YieldOp>(op))
      return;
    if (mlir::isa<mlir::smt::AssertOp>(op)) {
      ++s.asserts;
      return;
    }
    ++s.terms;
    if (mlir::isa<mlir::smt::ForallOp, mlir::smt::ExistsOp>(op)) {
      auto origin = op->getAttrOfType<mlir::StringAttr>(kOriginAttr);
      llvm::StringRef o = origin ? origin.getValue() : llvm::StringRef();
      if (o == kFromLaw)
        ++s.laws;
      else if (o == kFromSpec)
        ++s.specs;
      else if (o == kFromContract)
        ++s.contracts;
      else
        ++s.data;
    } else if (mlir::isa<mlir::smt::ArraySelectOp>(op)) {
      ++s.selects;
    } else if (mlir::isa<mlir::smt::ArrayStoreOp>(op)) {
      ++s.stores;
    } else if (mlir::isa<mlir::smt::ApplyFuncOp>(op)) {
      ++s.applies;
    } else if (mlir::isa<mlir::smt::BVMulOp, mlir::smt::IntMulOp,
                         mlir::smt::BVSDivOp, mlir::smt::BVUDivOp,
                         mlir::smt::BVSRemOp, mlir::smt::BVURemOp,
                         mlir::smt::BVSModOp, mlir::smt::IntDivOp,
                         mlir::smt::IntModOp>(op)) {
      if (llvm::count_if(op->getOperands(),
                         [](Value v) { return !isConstantTerm(v); }) > 1)
        ++s.nonlinear;
    } else if (mlir::isa<mlir::smt::BVAndOp, mlir::smt::BVOrOp,
                         mlir::smt::BVXOrOp, mlir::smt::BVNotOp,
                         mlir::smt::BVShlOp, mlir::smt::BVLShrOp,
                         mlir::smt::BVAShrOp>(op)) {
      ++s.bitOps;
    }
  };
  for (Operation &op : block)
    op.walk(count);
  return s;
}

struct Query : solve::Query {
  std::string smtlib;
  std::vector<Encoder::Decl> decls, witnesses;
  std::vector<ParamSymbols> params;
  // The lead query, which names a failed goal's witnesses (#1264): its
  // script, its witnesses and the calls at them, and the symbols its
  // counterexample reads, the goal's and then those.
  std::string leadSmtlib;
  // The lead query with spec definitions over their parameters (#618).
  std::string definedLead;
  std::vector<Encoder::Decl> leads;
  Encoder::Race race; // of a spread's ownership goal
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

// The export declares a sort only where an op produces a value of it, so
// a sort that appears only in a function's signature, such as `tag` in
// `label : tag -> u8`, is declared here, at the top of the query.
std::string declareSorts(const std::string &smtlib,
                         const std::set<std::string> &sorts) {
  if (sorts.empty())
    return smtlib;
  // One pass over the query for the sorts it declares, rather than a
  // search of the whole query for each sort: on big modules that search
  // was a sixth of encoding.
  constexpr llvm::StringLiteral kDecl = "(declare-sort ";
  llvm::StringSet<> declared;
  llvm::StringRef rest(smtlib);
  for (size_t at = rest.find(kDecl); at != llvm::StringRef::npos;
       at = rest.find(kDecl)) {
    rest = rest.drop_front(at + kDecl.size());
    // A quoted symbol, |a b|, may hold spaces.
    size_t end = rest.starts_with("|") ? rest.find('|', 1) + 1 : rest.find(' ');
    llvm::StringRef name = rest.take_front(end);
    if (rest.drop_front(name.size()).starts_with(" 0)"))
      declared.insert(name);
  }
  std::string missing;
  for (const std::string &so : sorts)
    if (!declared.contains(so))
      missing.append("(declare-sort ").append(so).append(" 0)\n");
  if (missing.empty()) return smtlib;
  size_t at = 0;
  if (llvm::StringRef(smtlib).starts_with(";")) at = smtlib.find('\n') + 1;
  std::string out;
  out.reserve(smtlib.size() + missing.size());
  out.append(smtlib, 0, at).append(missing).append(smtlib, at);
  return out;
}

// The sorts among `sorts` that the query in `block` names, or its datatype
// declarations `recs` do. Declaring a spec function notes the sorts of its
// signature, and a query drops the functions it declared and did not use,
// so without this it declared sorts that nothing in it names.
std::set<std::string> sortsNamed(mlir::Block &block, const std::string &recs,
                                 const std::set<std::string> &sorts) {
  std::set<std::string> named;
  llvm::DenseSet<Type> seen;
  auto note = [&](Type t) {
    if (!seen.insert(t).second)
      return;
    t.walk([&](mlir::smt::SortType s) {
      named.insert(s.getIdentifier().getValue().str());
    });
  };
  block.walk([&](Operation *op) {
    for (Type t : op->getResultTypes())
      note(t);
    for (mlir::Region &region : op->getRegions())
      for (mlir::Block &inner : region)
        for (Type t : inner.getArgumentTypes())
          note(t);
  });
  std::set<std::string> out;
  for (const std::string &s : sorts)
    if (named.count(s) || recs.find(s) != std::string::npos)
      out.insert(s);
  return out;
}

// The query with the declarations of its datatypes (ADR 0047) after its
// sorts, which their fields may use, and before anything that uses them.
std::string withDatatypes(const std::string &smtlib, const std::string &decls) {
  if (decls.empty()) return smtlib;
  size_t at = 0;
  while (at < smtlib.size()) {
    llvm::StringRef rest(smtlib.data() + at, smtlib.size() - at);
    if (!rest.starts_with(";") && !rest.starts_with("(declare-sort ")) break;
    size_t end = smtlib.find('\n', at);
    at = end == std::string::npos ? smtlib.size() : end + 1;
  }
  std::string out;
  out.reserve(smtlib.size() + decls.size());
  out.append(smtlib, 0, at).append(decls).append(smtlib, at);
  return out;
}

// Each axiom's assertion as `(assert (! <fact> :named |T.a|))`: the
// export cannot name an assertion, so the k-th top-level assert, counted
// as the export prints them, gets the name its AssertOp carries.
std::string nameAxioms(const std::string &smtlib,
                       const std::map<unsigned, std::string> &names) {
  if (names.empty()) return smtlib;
  std::string out;
  size_t pos = 0;
  unsigned k = 0;
  // A statement starts with `(` or a `;` comment at column 0; the lines of
  // one statement after its first start otherwise.
  while (pos < smtlib.size()) {
    size_t end = smtlib.find('\n', pos);
    if (end == std::string::npos) end = smtlib.size();
    size_t stmtEnd = end;
    while (stmtEnd + 1 < smtlib.size() && smtlib[stmtEnd + 1] != '(' &&
           smtlib[stmtEnd + 1] != ';') {
      size_t next = smtlib.find('\n', stmtEnd + 1);
      stmtEnd = next == std::string::npos ? smtlib.size() : next;
    }
    llvm::StringRef stmt(smtlib.data() + pos, stmtEnd - pos);
    pos = stmtEnd + 1;
    if (stmt.starts_with("(assert ")) {
      auto it = names.find(k++);
      if (it != names.end() && stmt.ends_with(")")) {
        out += "(assert (! ";
        out += stmt.drop_front(8).drop_back(1).str();
        out += cat(" :named |", it->second, "|))\n");
        continue;
      }
    }
    out.append(stmt.begin(), stmt.end()).push_back('\n');
  }
  return out;
}

// Marks the fields among `decls` whose values say nothing a reader can
// follow, in a query with more fields than a reader takes in: no assertion
// relates such a field to anything but through an uninterpreted function,
// as `valid s` and `holds s z` take every field of a container, and an
// assertion that names it alone, as its range does, says nothing of the
// goal. A container's model is such a function of its allocators' fields,
// and listing them buried the value that breaks a claim under thousands
// of zeros and fresh ids (#1264). The goal's own assertion shows every
// field it names, and a parameter that is not a field is always shown.
void foldOpaqueFields(mlir::Block &block, mlir::smt::AssertOp goal,
                      std::vector<Encoder::Decl> &decls) {
  constexpr size_t kShownFields = 16;
  size_t fields = llvm::count_if(decls, [](const Encoder::Decl &d) {
    return d.display.find('.') != std::string::npos;
  });
  if (fields <= kShownFields)
    return;
  llvm::DenseMap<Value, std::string> declared;
  block.walk([&](mlir::smt::DeclareFunOp d) {
    if (auto name = d.getNamePrefix())
      declared[d.getResult()] = name->str();
  });
  // The declared constants an assertion reads other than as the argument
  // of an uninterpreted function.
  llvm::StringSet<> shown;
  for (Operation &op : block) {
    auto a = mlir::dyn_cast<mlir::smt::AssertOp>(op);
    if (!a)
      continue;
    llvm::SmallPtrSet<Operation *, 32> seen;
    llvm::SmallVector<Value> work{a.getInput()};
    llvm::SmallVector<llvm::StringRef, 2> named;
    auto push = [&](Operation *o) {
      for (Value v : o->getOperands())
        work.push_back(v);
    };
    while (!work.empty()) {
      Value v = work.pop_back_val();
      if (auto it = declared.find(v); it != declared.end()) {
        if (!llvm::is_contained(named, it->second))
          named.push_back(it->second);
        continue;
      }
      Operation *def = v.getDefiningOp();
      if (!def || !seen.insert(def).second ||
          mlir::isa<mlir::smt::ApplyFuncOp>(def))
        continue;
      push(def);
      def->walk([&](Operation *in) {
        if (in != def && !mlir::isa<mlir::smt::ApplyFuncOp>(in))
          push(in);
      });
    }
    if (named.size() > 1 || a == goal)
      for (llvm::StringRef n : named)
        shown.insert(n);
  }
  for (Encoder::Decl &d : decls)
    d.folded =
        d.display.find('.') != std::string::npos && !shown.contains(d.exported);
}

// Where `name` next stands as a word in `smtlib`, from `at`: npos if it does
// not. An axiom's label, in bars, is not a symbol of the query, so a word
// inside one is passed over.
size_t findWord(llvm::StringRef smtlib, llvm::StringRef name, size_t at) {
  auto inWord = [](char c) {
    return std::isalnum(static_cast<unsigned char>(c)) || c == '_';
  };
  for (at = smtlib.find(name, at); at != llvm::StringRef::npos;
       at = smtlib.find(name, at + 1)) {
    size_t end = at + name.size();
    if ((at && inWord(smtlib[at - 1])) ||
        (end < smtlib.size() && inWord(smtlib[end])))
      continue;
    // A label is on one line, so its bars are too.
    size_t line = smtlib.rfind('\n', at);
    line = line == llvm::StringRef::npos ? 0 : line + 1;
    if (smtlib.slice(line, at).count('|') % 2 == 0)
      return at;
  }
  return llvm::StringRef::npos;
}

// The stand-ins among `standIns` that the query in `block` can name, as
// symbols, each with the type parameter it is for. Every symbol of a query is
// declared, so its declared names, sorts and datatypes (`recs`) say, and the
// text of a query that has none, as most have, is never searched (#1869).
std::vector<std::pair<std::string, std::string>>
standInsNamed(mlir::Block &block, mlir::DictionaryAttr standIns,
              const std::set<std::string> &sorts, const std::string &recs) {
  std::string names = recs;
  for (const std::string &s : sorts)
    names.append(s).push_back('\n');
  for (auto d : block.getOps<mlir::smt::DeclareFunOp>())
    if (auto prefix = d.getNamePrefix(); prefix && prefix->contains('<'))
      names.append(prefix->begin(), prefix->end()).push_back('\n');
  std::vector<std::pair<std::string, std::string>> out;
  for (mlir::NamedAttribute s : standIns)
    if (std::string from = smtSymbol(s.getName());
        findWord(names, from, 0) != llvm::StringRef::npos)
      out.emplace_back(from,
                       smtSymbol(mlir::cast<mlir::StringAttr>(s.getValue())));
  return out;
}

// Renames each stand-in in `smtlib` to the type parameter it is for, where
// the query says nothing of that name: a proof over `t'` alone is asked as
// one over `t` is. Z3's search follows the names in a query, so without this
// a goal's cost moved whenever another generic took the plain name. No
// symbol of the query has the new name as a word, so no two become one.
void plainStandIns(
    std::string &smtlib,
    const std::vector<std::pair<std::string, std::string>> &standIns) {
  for (const auto &[from, to] : standIns) {
    size_t at = findWord(smtlib, from, 0);
    if (at == std::string::npos ||
        findWord(smtlib, to, 0) != llvm::StringRef::npos)
      continue;
    std::string out;
    out.reserve(smtlib.size());
    size_t done = 0;
    for (; at != llvm::StringRef::npos; at = findWord(smtlib, from, done)) {
      out.append(smtlib, done, at - done).append(to);
      done = at + from.size();
    }
    out.append(smtlib, done);
    smtlib = std::move(out);
  }
}

// What the core file says of the goals' queries (--core-file), gathered as
// they are built, on many threads.
struct CoreTerms {
  std::mutex mutex;
  llvm::DenseMap<Operation *, core::Terms> functions;
  // By outcome, and whether it is the fallback's query, which has more facts.
  std::map<std::pair<size_t, bool>, core::Asked> goals;
  std::set<std::pair<std::string, unsigned>> widths; // of functions encoded
};

// Adds the query in `block` to its function's terms. It reads each assertion as
// the encoder made it, before any is folded or exported; `markedOnly` leaves
// out those with no mark, and those it has read.
core::Asked coreTerms(core::Terms &terms, mlir::Block &block,
                      const Encoder &enc,
                      const llvm::DenseMap<Operation *, uint32_t> &indexOf,
                      bool markedOnly = false) {
  auto text = [](auto what) {
    std::string out;
    llvm::raw_string_ostream(out) << what;
    return out;
  };
  llvm::DenseMap<Value, uint32_t> made;
  // A bound variable is named by how many are bound around it, so a
  // quantifier is one term wherever it stands.
  unsigned bound = 0;
  std::function<uint32_t(Value)> term = [&](Value v) -> uint32_t {
    if (auto it = made.find(v); it != made.end())
      return it->second;
    Operation *op = v.getDefiningOp();
    core::Term t;
    t.sort = text(v.getType());
    if (auto d = mlir::dyn_cast<mlir::smt::DeclareFunOp>(op)) {
      llvm::StringRef name = d.getNamePrefix().value_or("");
      t.op = cat(enc.ownName(name) ? "own " : "const ", name.str());
      return made[v] = terms.term(std::move(t));
    }
    t.op = op->getName().getStringRef().str();
    for (mlir::NamedAttribute a : op->getAttrs())
      if (!a.getName().getValue().starts_with("pia."))
        t.op += cat(" ", a.getName().getValue().str(), "=", text(a.getValue()));
    for (Value o : op->getOperands())
      t.args.push_back(term(o));
    // A quantifier's regions: its body, then its patterns.
    unsigned outer = bound;
    for (mlir::Region &r : op->getRegions())
      for (mlir::Block &b : r) {
        bound = outer;
        t.op += cat(" binds=", b.getNumArguments());
        for (mlir::BlockArgument a : b.getArguments()) {
          uint32_t k =
              terms.term({cat("bound ", bound++), text(a.getType()), {}});
          made[a] = k;
          t.args.push_back(k);
        }
        Operation *yield = b.getTerminator();
        t.op += cat(" gives=", yield->getNumOperands());
        for (Value o : yield->getOperands())
          t.args.push_back(term(o));
      }
    bound = outer;
    return made[v] = terms.term(std::move(t));
  };
  core::Asked out;
  std::set<std::pair<uint32_t, std::string>> read;
  for (Operation &op : block) {
    auto a = mlir::dyn_cast<mlir::smt::AssertOp>(op);
    if (!a || (markedOnly && !a->hasAttr("pia.axiom")))
      continue;
    uint32_t t = term(a.getInput());
    if (a == enc.goalAssertion()) {
      out.asks = t + 1;
      continue;
    }
    core::Fact f{out.facts, t, 0, ""};
    if (Operation *at = enc.stepOf(a))
      if (auto it = indexOf.find(at); it != indexOf.end())
        f.from = it->second + 1;
    if (auto n = a->getAttrOfType<mlir::StringAttr>("pia.axiom"))
      f.axiom = n.getValue().str();
    if (markedOnly && !read.insert({t, f.axiom}).second)
      continue;
    out.facts = terms.fact(std::move(f)) + 1;
  }
  for (Value v : enc.made())
    if (v && v.getDefiningOp<mlir::smt::DeclareFunOp>())
      out.facts = terms.fact({out.facts, term(v), 0, "new"}) + 1;
  return out;
}

// The place of each operation of a function in the core file.
llvm::DenseMap<Operation *, uint32_t> coreIndex(mlir::func::FuncOp fn) {
  llvm::DenseMap<Operation *, uint32_t> out;
  fn.walk<mlir::WalkOrder::PreOrder>([&](Operation *op) {
    if (op != fn)
      out.try_emplace(op, out.size());
  });
  return out;
}

// A function's contract at a width, as calls at that width read it, or, for
// `meaning`, what calls in specifications state of its value.
core::Asked contractTerms(mlir::ModuleOp module, const ModuleScan &scan,
                          mlir::func::FuncOp fn, unsigned width,
                          core::Terms &terms, bool meaning) {
  OpBuilder b(module.getContext());
  mlir::OwningOpRef<mlir::ModuleOp> scratch =
      mlir::ModuleOp::create(b.getUnknownLoc());
  b.setInsertionPointToEnd(scratch->getBody());
#if LLVM_VERSION_MAJOR >= 21
  auto solver = mlir::smt::SolverOp::create(
      b, b.getUnknownLoc(), mlir::TypeRange{}, mlir::ValueRange{});
#else
  auto solver = b.create<mlir::smt::SolverOp>(
      b.getUnknownLoc(), mlir::TypeRange{}, mlir::ValueRange{});
#endif
  mlir::Block *block = b.createBlock(&solver.getBodyRegion());
  b.setInsertionPointToEnd(block);
  std::vector<Goal> goals;
  Encoder enc(module, scan, fn, width, -1, b, goals);
  if (meaning)
    enc.runMeaning();
  else
    enc.runContract();
  enc.constantsFirst();
  // The facts of the calls in a body are theirs to state.
  return coreTerms(terms, *block, enc, {}, /*markedOnly=*/meaning);
}

Query buildQuery(
    mlir::ModuleOp module, const ModuleScan &scan, mlir::func::FuncOp fn,
    unsigned width, int target, std::vector<Goal> &goals,
    bool allAxioms = false, bool vacuity = false, bool presburgerStage = false,
    const std::function<bool(const std::string &)> &known = nullptr,
    bool trackPremises = false, bool guards = false, bool paramDefs = false,
    bool showBodies = true, CoreTerms *coreFile = nullptr, size_t outcome = 0) {
  mlir::MLIRContext *ctx = module.getContext();
  OpBuilder b(ctx);
  mlir::OwningOpRef<mlir::ModuleOp> scratch =
      mlir::ModuleOp::create(b.getUnknownLoc());
  b.setInsertionPointToEnd(scratch->getBody());
#if LLVM_VERSION_MAJOR >= 21
  auto solver = mlir::smt::SolverOp::create(b, b.getUnknownLoc(),
                                            mlir::TypeRange{}, mlir::ValueRange{});
#else
  auto solver = b.create<mlir::smt::SolverOp>(b.getUnknownLoc(),
                                              mlir::TypeRange{}, mlir::ValueRange{});
#endif
  mlir::Block *block = b.createBlock(&solver.getBodyRegion());
  b.setInsertionPointToEnd(block);
  Encoder enc(module, scan, fn, width, target, b, goals);
  enc.setVacuity(vacuity);
  enc.setGuards(guards);
  enc.setShowBodies(showBodies);
  enc.setTrackPremises(trackPremises);
  enc.setParamDefs(paramDefs);
  enc.setTrackSteps(coreFile != nullptr);
  // Every query of a function raises the same goals, probes included, so
  // a goal's index means the same in each (#685).
  enc.setProbes(module->hasAttr(kProbeArms));

  enc.run();
  if (target >= 0) enc.addAxioms(allAxioms);
  enc.constantsFirst();
  b.setInsertionPointToEnd(block);
#if LLVM_VERSION_MAJOR >= 21
  mlir::smt::YieldOp::create(b, b.getUnknownLoc());
#else
  b.create<mlir::smt::YieldOp>(b.getUnknownLoc());
#endif
  Query q;
  if (coreFile && enc.goalAssertion()) {
    auto indexOf = coreIndex(fn);
    std::lock_guard<std::mutex> lock(coreFile->mutex);
    coreFile->goals[{outcome, allAxioms}] =
        coreTerms(coreFile->functions[fn], *block, enc, indexOf);
    coreFile->widths.insert({fn.getSymName().str(), width});
  }
  // What it asserts more than once is exported once (#1320).
  Repeats repeats;
  if (target >= 0)
    repeats = foldRepeats(*block, enc.goalAssertion());
  // The lead query: the goal's, with the negated goal's witnesses named
  // (#1264). It is exported first, and its own ops then erased, so the
  // goal's query is exactly what it is without it.
  std::string leadText;
  if (Value lead = enc.leadTerm(); lead && target >= 0 && enc.goalAssertion()) {
    mlir::smt::AssertOp goal = enc.goalAssertion();
    Value asked = goal.getInput();
    goal.getInputMutable().assign(lead);
    llvm::raw_string_ostream os(leadText);
    mlir::smt::SMTEmissionOptions options;
    options.emitReset = false;
    if (mlir::failed(mlir::smt::exportSMTLIB(*scratch, os, options)))
      leadText.clear();
    goal.getInputMutable().assign(asked);
    q.leads = enc.leads();
    q.race = enc.race();
  }
  enc.dropLeads();
  q.decls = enc.decls();
  q.params = enc.params();
  q.witnesses = enc.witnesses();
  q.reached = enc.reachedTarget();
  q.theories = enc.usesTheories();
  q.quantifiesBuffers = enc.quantifiesBuffers();
  q.truncated = enc.truncated();
  q.lostSpecCall = enc.lostSpecCall();
  q.opaque = enc.opaqueHidden();
  q.axioms = enc.sentAxioms();
  q.lostAxiom = enc.lostAxiom();
  q.leftUnshown = enc.leftUnshown();
  q.genericProof = fn->hasAttr("pia.generic_proof");
  q.assumes = enc.sentAssumes();
  q.contracts = enc.sentContracts();
  q.untrackedContracts = enc.untrackedContracts();
  if (target >= 0)
    foldOpaqueFields(*block, enc.goalAssertion(), q.decls);
  for (const auto *list : {&q.decls, &q.witnesses})
    for (const Encoder::Decl &d : *list)
      q.symbols.push_back({d.exported, d.sort});
  if (target < 0) return q;
  std::map<unsigned, std::string> axiomNames;
  unsigned k = 0;
  // Counted as the export prints them: one made while a quantifier was
  // being built lies inside it, and is printed before it.
  block->walk([&](mlir::smt::AssertOp a) {
    if (auto n = a->getAttrOfType<mlir::StringAttr>("pia.axiom"))
      axiomNames[k] = n.getValue().str();
    if (auto n = a->getAttrOfType<mlir::StringAttr>("pia.premise"))
      q.premiseAsserts[k] = n.getValue().str();
    ++k;
  });
  q.axiomAsserts = axiomNames;
  q.asserts = k;
  // The lead query was exported with the declarations dropped next.
  auto standIns = module->getAttrOfType<mlir::DictionaryAttr>("pia.stand_ins");
  std::vector<std::pair<std::string, std::string>> leadStandIns;
  if (standIns && !leadText.empty())
    leadStandIns =
        standInsNamed(*block, standIns, enc.sorts(), enc.datatypeDecls());
  dropUnusedSpecFuns(*block);
  q.shape = shapeOf(*block);
  // The `true` that foldRepeats made is not in the script.
  if (!repeats.empty())
    --q.shape.terms;
  llvm::raw_string_ostream os(q.smtlib);
  mlir::smt::SMTEmissionOptions options;
  options.emitReset = false;
  if (mlir::failed(mlir::smt::exportSMTLIB(*scratch, os, options)))
    q.smtlib.clear();
  else {
    std::string text = interpretedSMTLIB(q.smtlib);
    std::string recs = enc.datatypeDecls();
    std::set<std::string> sorts = sortsNamed(*block, recs, enc.sorts());
    if (!axiomNames.empty() || !q.premiseAsserts.empty())
      q.plain = expandRepeats(withDatatypes(declareSorts(text, sorts), recs),
                              repeats);
    q.smtlib = expandRepeats(
        withDatatypes(declareSorts(nameAxioms(text, axiomNames), sorts), recs),
        repeats);
    if (standIns) {
      auto named = standInsNamed(*block, standIns, sorts, recs);
      plainStandIns(q.smtlib, named);
      plainStandIns(q.plain, named);
    }
    if (!leadText.empty())
      q.leadSmtlib = expandRepeats(
          withDatatypes(
              declareSorts(nameAxioms(interpretedSMTLIB(leadText), axiomNames),
                           enc.sorts()),
              recs),
          repeats);
  }
  plainStandIns(q.leadSmtlib, leadStandIns);
  if (q.leadSmtlib.empty())
    q.leads.clear();
  for (const auto *list : {&q.decls, &q.witnesses, &q.leads})
    for (const Encoder::Decl &d : *list)
      q.leadSymbols.push_back({d.exported, d.sort});
  // Intervals, then Presburger, then SMT (ADR 0020): FPL reads the query
  // while its block lives, and a goal it proves never reaches Z3. A goal
  // whose answer the proof cache already holds (`known`) needs neither.
  q.presburgerStage =
      presburgerStage && !vacuity && q.reached && enc.goalAssertion();
  if (q.presburgerStage && !(known && !q.smtlib.empty() && known(q.smtlib)))
    q.fplProblem = presburger::prepare(*block, enc.goalAssertion(), q.fpl);
  // A spec called in a quantifier at the quantifier's variables: the
  // goal is first tried with its definition over its own parameters too,
  // which gives a false goal's counterexample at once where the query
  // alone ran to the rlimit (#618). An attempt, not the query, since the
  // extra quantifier turns some proofs that hold into timeouts.
  if (!paramDefs && !vacuity && enc.wantsParamDefs() && !q.smtlib.empty()) {
    std::vector<Goal> scratchGoals;
    Query d = buildQuery(module, scan, fn, width, target, scratchGoals,
                         allAxioms, vacuity, /*presburgerStage=*/false, nullptr,
                         trackPremises, guards, /*paramDefs=*/true, showBodies);
    if (d.symbols.size() == q.symbols.size() && d.smtlib != q.smtlib) {
      q.defined = d.smtlib;
      if (d.leadSymbols.size() == q.leadSymbols.size())
        q.definedLead = d.leadSmtlib;
    }
  }
  return q;
}

// The consistency check's query for a trusted theory: its axioms and those
// they bring, encoded as a goal's axioms are.
Query buildTheoryQuery(mlir::ModuleOp module, const ModuleScan &scan,
                       mlir::func::FuncOp axiom, const std::string &theory) {
  mlir::MLIRContext *ctx = module.getContext();
  OpBuilder b(ctx);
  mlir::OwningOpRef<mlir::ModuleOp> scratch =
      mlir::ModuleOp::create(b.getUnknownLoc());
  b.setInsertionPointToEnd(scratch->getBody());
#if LLVM_VERSION_MAJOR >= 21
  auto solver = mlir::smt::SolverOp::create(b, b.getUnknownLoc(),
                                            mlir::TypeRange{}, mlir::ValueRange{});
#else
  auto solver = b.create<mlir::smt::SolverOp>(b.getUnknownLoc(),
                                              mlir::TypeRange{}, mlir::ValueRange{});
#endif
  mlir::Block *block = b.createBlock(&solver.getBodyRegion());
  b.setInsertionPointToEnd(block);
  std::vector<Goal> goals;
  Encoder enc(module, scan, axiom, encodingWidth(module, axiom), -1, b, goals);
  enc.assertTheory(theory);
  enc.constantsFirst();
  b.setInsertionPointToEnd(block);
#if LLVM_VERSION_MAJOR >= 21
  mlir::smt::YieldOp::create(b, b.getUnknownLoc());
#else
  b.create<mlir::smt::YieldOp>(b.getUnknownLoc());
#endif
  Query q;
  q.reached = true;
  q.axioms = enc.sentAxioms();
  q.lostAxiom = enc.lostAxiom();
  q.genericProof = axiom->hasAttr("pia.generic_proof");
  std::map<unsigned, std::string> axiomNames;
  unsigned k = 0;
  block->walk([&](mlir::smt::AssertOp a) {
    if (auto n = a->getAttrOfType<mlir::StringAttr>("pia.axiom"))
      axiomNames[k] = n.getValue().str();
    ++k;
  });
  q.axiomAsserts = axiomNames;
  q.asserts = k;
  dropUnusedSpecFuns(*block);
  llvm::raw_string_ostream os(q.smtlib);
  mlir::smt::SMTEmissionOptions options;
  options.emitReset = false;
  if (mlir::failed(mlir::smt::exportSMTLIB(*scratch, os, options)))
    q.smtlib.clear();
  else {
    std::string text = interpretedSMTLIB(q.smtlib);
    if (!axiomNames.empty()) q.plain = declareSorts(text, enc.sorts());
    q.smtlib = declareSorts(nameAxioms(text, axiomNames), enc.sorts());
  }
  return q;
}

// --- solver strategies (ADR 0036) ------------------------------------------

// The strategy a function's goals are solved with: `@solver(...)` on it,
// or on its theory (ADR 0036).
std::string strategyOf(mlir::func::FuncOp fn) {
  if (auto s = fn->getAttrOfType<mlir::StringAttr>("pia.solver"))
    return s.getValue().str();
  return "";
}

// The query as --dump-smt prints it: with `(check-sat-using ...)` when
// the goal has a strategy.
std::string withStrategy(const std::string &smtlib, const std::string &strategy) {
  if (strategy.empty()) return smtlib;
  std::string out = smtlib;
  size_t at = out.find("(check-sat)");
  if (at != std::string::npos)
    out.replace(at, 11, cat("(check-sat-using ", strategy, ")"));
  else
    out += cat("(check-sat-using ", strategy, ")\n");
  return out;
}

// --- solving ---------------------------------------------------------------

// One SMT goal, encoded and waiting for a solver thread.
struct Job {
  size_t outcome;  // its index in the outcomes
  Query query;
  unsigned width;
  std::string script;  // the query's declarations and assertions
  // Whether the goal was encoded: set with the script, since the query's
  // text is released once the script is made from it (#907).
  bool encoded = false;
  bool autoSlice = false;  // in a function with a buffer of records
  // With theories: the query with every axiom of the theories it uses,
  // solved when the relevance closure's query is not proved (ADR 0036).
  std::optional<Query> fallback = std::nullopt;
  std::string fallbackScript = {};
  // The goal in the model's witness copy of its function: a counterexample
  // there is a real one, since the model meets the axioms.
  std::optional<Query> witness = std::nullopt;
  std::string witnessScript = {};
  std::string witnessModel = {};
  unsigned witnessWidth = 0;
  // `@solver(...)`: the Z3 strategy every query of the goal is solved
  // with, or empty for Z3's default (ADR 0036).
  std::string strategy = {};
  // With a proof cache: the goal's key (GoalKey.h), under which its proof is
  // kept, and with --check-goal-keys the hash of the queries the proof found
  // there was of, which this job's must match. Without an initializer the
  // jobs made before their key is known would leave a field out, an error.
  std::string key = {};         // NOLINT(readability-redundant-member-init)
  std::string provedQuery = {}; // NOLINT(readability-redundant-member-init)
};

// What --check-goal-keys compares: the goal's queries, as solving reads them.
std::string queryHash(const Job &job) {
  return solve::sha256(cat(job.script, "\nfallback\n", job.fallbackScript,
                           "\nwitness\n", job.witnessScript));
}

// Keeps a proved goal's proof under its key, with what a run that finds it
// reports: a goal the proof cache answers costs every query it took (#867).
void storeByKey(const Job &job, const Options &options, const Outcome &out,
                const solve::Stats &js) {
  GoalProof p;
  p.method = out.method;
  p.totalCost = js.cost + js.cachedCost;
  p.totalClauses = js.clauses + js.cachedClauses;
  p.cost = std::max(out.cost, p.totalCost);
  p.clauses = std::max(out.clauses, p.totalClauses);
  p.fallback = out.fallback;
  p.axioms = out.axioms;
  p.premises = out.premises;
  p.axiomsUsed = out.axiomsUsed;
  if (options.checkGoalKeys)
    p.query = queryHash(job);
  writeGoalProof(options.cacheDir, job.key, p);
}

// What solving reads of the verifier's options.
solve::Options solveOptions(const Options &options) {
  solve::Options so;
  so.timeoutMs = options.timeoutMs;
  so.rlimit = options.rlimit;
  so.reportCost = options.reportCost;
  so.slice = options.slice == Options::Slice::On ? solve::Options::Slice::On
             : options.slice == Options::Slice::Off
                 ? solve::Options::Slice::Off
                 : solve::Options::Slice::Auto;
  so.cache = {options.cacheDir, options.proofMemory};
  so.trackAxioms = options.trackAxioms;
  so.intBlast = options.intBlast;
  so.presburgerCheck = options.presburgerCheck;
  so.signature = std::string(pia::solver::signature());
  so.budget = options.budget;
  return so;
}

// The job as the solving library sees it; it points into the job.
solve::Goal goalOf(const Job &job) {
  solve::Goal g;
  g.encoded = job.encoded;
  g.query = &job.query;
  g.script = &job.script;
  g.width = job.width;
  g.autoSlice = job.autoSlice;
  if (job.fallback) {
    g.fallback = &*job.fallback;
    g.fallbackScript = &job.fallbackScript;
  }
  if (job.witness) {
    g.witness = &*job.witness;
    g.witnessScript = &job.witnessScript;
    g.witnessWidth = job.witnessWidth;
  }
  g.strategy = job.strategy;
  return g;
}

// A counterexample's value as the report prints it: a float from its bits.
std::string displayValue(const Encoder::Decl &d, const std::string &value) {
  if (d.sort != solve::Sort::F32 && d.sort != solve::Sort::F64)
    return value;
  uint64_t bits = 0;
  if (llvm::StringRef(value).getAsInteger(10, bits))
    return value;
  bool f32 = d.sort == solve::Sort::F32;
  llvm::APFloat x(f32 ? llvm::APFloat::IEEEsingle()
                      : llvm::APFloat::IEEEdouble(),
                  APInt(f32 ? 32 : 64, bits));
  return sema::floatText(x);
}

// Decides a job with the solving library and writes its outcome: the
// verdict, and what the report adds from the query that answered, such
// as the counterexample's source names and a hint.
void solveJob(const Job &job, const solve::Options &options, Outcome &out,
              solve::Stats &stats, bool staged,
              const solve::Verdict *given = nullptr) {
  solve::Verdict v;
  solve::Goal goal = goalOf(job);
  if (given)
    v = *given;
  else if (staged)
    solve::solveStaged(goal, options, v, stats);
  else
    solve::solve(goal, options, v, stats);
  out.status = v.proved ? Status::Proved : Status::Failed;
  out.method = v.method;
  if (v.proved) {
    out.cost = v.cost;
    out.clauses = v.clauses;
  }
  out.axiomsUsed = std::move(v.axiomsUsed);
  if (v.fallback) {
    out.fallback = true;
    out.axioms = job.fallback->axioms;
  }
  const Query &answer = v.answer == solve::Answer::Witness    ? *job.witness
                        : v.answer == solve::Answer::Fallback ? *job.fallback
                                                              : job.query;
  if (v.answer == solve::Answer::Witness)
    out.model = job.witnessModel;
  if (v.undecided) {
    // A query that stopped unfolding a recursive spec function at its
    // fuel may fail only for want of fuel (#188).
    if (!answer.opaque.empty()) {
      // The source name: a symbol may carry its module or overload.
      std::string f = *answer.opaque.begin();
      // `with` names the generic, not the instance a goal called.
      f = f.substr(0, f.find('<'));
      // A named cost is seen by name where a bound names it (ADR 0128).
      llvm::StringRef named(f);
      if (size_t at = named.rfind(".cost."); at != llvm::StringRef::npos)
        out.hint = cat(
            "this function's bound names 'cost of ", named.take_front(at).str(),
            "', so its goals see that cost by name only; add up the "
            "calls of it the body makes, as in 'cost of g x + cost of "
            "g y', or bound the cost without the name");
      else
        out.hint = cat("'", f, "' is opaque here; 'with ", f,
                       "' may prove it (ADR 0063)");
    } else if (answer.truncated)
      out.hint = "a recursive spec function was unfolded only as far as its "
                 "@fuel allows, so this goal may hold; raise @fuel on the "
                 "function or the lemma, or prove the fact by induction in a "
                 "lemma";
  }
  if (v.withoutAxioms) {
    std::string bare = "the counterexample leaves out the theory axioms this "
                       "goal uses: with them, the solver found no proof and "
                       "built no model (#1539)";
    out.hint = out.hint.empty() ? bare : out.hint + "; " + bare;
  }
  if (v.ownAxioms) {
    std::string own = "the counterexample meets the axioms this goal uses; "
                      "with every axiom of its theories, the solver found "
                      "no proof and no counterexample (ADR 0036)";
    out.hint = out.hint.empty() ? own : cat(out.hint, "; ", own);
  }
  // A goal that failed with a quantifier where it is not negated is asked
  // again with the quantifier's witness named: the lead query, whose model
  // gives every value the counterexample shows. Without its model, the
  // goal's own counterexample stands. A fallback that has no more axioms
  // than the goal is the goal with its specs' bodies shown.
  bool led = false;
  bool own = v.answer == solve::Answer::Goal ||
             (v.answer == solve::Answer::Fallback &&
              job.fallback->axioms.size() == job.query.axioms.size());
  if (!v.proved && v.method == "counterexample" && own &&
      !answer.leadSmtlib.empty()) {
    std::vector<std::string> values;
    const Query &q = answer;
    // With the spec definitions first, which find the model at once
    // where the lead query alone can search to its budget (#618).
    for (const std::string *script : {&q.definedLead, &q.leadSmtlib})
      if (!script->empty() &&
          solve::leadCounterexample(
              *script, q.leadSymbols, job.width, q.quantifiesBuffers,
              job.strategy.empty() && q.axioms.empty() && q.assumes.empty(),
              options, values, stats)) {
        v.values = std::move(values);
        led = true;
        break;
      }
  }
  // A quantifier's witness and the calls at it come first: they say why
  // the claim fails (#1264). The fields only opaque functions read are
  // counted, not listed.
  size_t k = 0;
  std::vector<ModelValue> lead;
  std::string which;
  static const std::vector<Encoder::Decl> none;
  for (const auto *list :
       {&answer.decls, &answer.witnesses, led ? &answer.leads : &none})
    for (const Encoder::Decl &d : *list) {
      if (k >= v.values.size())
        break;
      std::string value = displayValue(d, v.values[k++]);
      if (d.lead && d.display.empty())
        which = value;
      else if (d.folded)
        ++out.folded;
      else
        (d.lead ? lead : out.counterexample).push_back({d.display, value});
    }
  // Which iterations race, and on what (#76).
  size_t other = 0;
  const Encoder::Race &race = job.query.race;
  if (led && lead.size() >= 3 && !race.buffer.empty() &&
      !llvm::StringRef(which).getAsInteger(10, other) &&
      other < race.others.size()) {
    std::string one = cat(lead[0].name, " = ", lead[0].value);
    std::string two = cat(lead[1].name, " = ", lead[1].value);
    std::string cell = cat(race.buffer, ".[", lead[2].value, "]");
    Encoder::Race::Kind a = race.here, b = race.others[other];
    std::string says;
    if (a.writes && b.writes) {
      says =
          cat("iterations ", one, " and ", two,
              a.passes || b.passes ? " may both write " : " both write ", cell);
    } else {
      if (!a.writes) {
        std::swap(a, b);
        std::swap(one, two);
      }
      says = cat("iteration ", one, a.passes ? " may write " : " writes ", cell,
                 ", which iteration ", two, b.passes ? " may read" : " reads");
    }
    out.hint = out.hint.empty() ? says : cat(out.hint, "; ", says);
  }
  out.counterexample.insert(out.counterexample.begin(), lead.begin(),
                            lead.end());
}

// `--emit=goals` (ADR 0115): writes the job's goal file to `dir`, named by
// its SHA-256, in place of solving it. Written to a unique file and renamed
// into place, as the proof cache is, since two goals can have one file.
void writeGoalFile(const Job &job, const solve::Options &options,
                   const std::string &dir, Outcome &out) {
  std::string text = solve::packGoal(solve::writeGoal(goalOf(job), options));
  out.goalFile = solve::sha256(text);
  out.status = Status::Skipped;
  out.method = cat("encoded to ", out.goalFile, ".goal");
  llvm::SmallString<256> path(dir);
  llvm::sys::path::append(path, cat(out.goalFile, ".goal"));
  if (llvm::sys::fs::exists(path))
    return;
  llvm::SmallString<256> tmp;
  int fd;
  if (llvm::sys::fs::createUniqueFile(path + ".%%%%%%%%.tmp", fd, tmp)) {
    out.method = "the goal file could not be written";
    return;
  }
  {
    llvm::raw_fd_ostream os(fd, /*shouldClose=*/true);
    os << text;
  }
  if (llvm::sys::fs::rename(tmp, path))
    llvm::sys::fs::remove(tmp);
}

// An SMT goal listed by verifyModule whose queries are not encoded yet.
struct PendingJob {
  size_t job; // its index in the jobs
  mlir::func::FuncOp fn;
  size_t goal;
  unsigned width;
  // The same goal in the function's witness copy in a model, if any.
  mlir::func::FuncOp witnessFn = nullptr;
  int witnessGoal = -1;
  unsigned witnessWidth = 0;
  // Label its premises for narrowing the trusted class (#758).
  bool trackPremises = false;
  // A goal under a guard in a spec function: asked first without its
  // guards, and again with them if that fails (askGuarded, #973). The
  // first query gets no fallback with every axiom: its failure is never
  // reported, and a fallback that finds no model of the axioms waits out
  // the whole solver timeout before the guards are asked for (#1198).
  bool guardedSpec = false;
  // With --emit=goals, nothing is solved before the goal files are
  // written, so askGuarded has no failure to retry: the goals of a spec
  // function with a guarded goal are encoded with their guards at once,
  // the query askGuarded would end on (#973).
  bool guards = false;
};

// Encodes each pending goal's queries into its job: the goal's own, the
// one in the model's witness copy and the fallback with every axiom, which
// also shows the goal's specs by their bodies (Encoder::showByBody).
// Each query is a pure function of the module, the function and the goal,
// built in a scratch module of its own, so goals are encoded on --jobs
// threads and the queries are the same as on one. The module is only
// read; the one thing reading it may write, a block's cached order of its
// ops (Operation::isBeforeInBlock), is computed for every block first.
void encodeJobs(mlir::ModuleOp module, const ModuleScan &scan,
                const std::vector<PendingJob> &pending, std::vector<Job> &jobs,
                const Options &options, CoreTerms *coreFile) {
  unsigned threads = options.jobs
                         ? options.jobs
                         : std::max(1u, std::thread::hardware_concurrency());
  // The MLIR context's uniquers lock only when it is multi-threaded.
  if (!module.getContext()->isMultithreadingEnabled())
    threads = 1;
  threads = std::min<size_t>(threads, pending.size());
  if (threads > 1)
    module->walk([](mlir::Block *block) { block->recomputeOpOrder(); });
  auto encode = [&](const PendingJob &p) {
    Job &job = jobs[p.job];
    std::vector<Goal> unused;
    // A goal the proof cache answers needs no Presburger translation.
    auto known = [&](const std::string &smtlib) {
      solve::ProofCache cache{options.cacheDir, options.proofMemory};
      if (!cache || options.presburgerCheck)
        return false;
      std::string key = goalHash(keyed(scriptOf(smtlib), job.strategy,
                                       /*presburgerStage=*/true),
                                 solve::keyedRlimit(cache, options.rlimit),
                                 std::string(pia::solver::signature()));
      return solve::cacheHolds(cache, key);
    };
    job.query = buildQuery(
        module, scan, p.fn, p.width, static_cast<int>(p.goal), unused,
        /*allAxioms=*/false, /*vacuity=*/false,
        // askGuarded's query, which this is, has no Presburger stage.
        options.presburger && !p.guards, known, p.trackPremises, p.guards,
        /*paramDefs=*/false,
        // The fallback shows them, or askGuarded's query does.
        /*showBodies=*/false, coreFile, job.outcome);
    job.script = scriptOf(job.query.smtlib);
    job.encoded = !job.query.smtlib.empty() && job.query.reached;
    if (!job.query.theories && !job.query.leftUnshown)
      return;
    if (p.witnessFn && job.query.theories) {
      std::vector<Goal> unused3;
      // With the goal's own guards, or the copy assumes what they keep from
      // the goal, and its counterexample is not one to the goal (#973).
      Query wq = buildQuery(module, scan, p.witnessFn, p.witnessWidth,
                            p.witnessGoal, unused3, /*allAxioms=*/false,
                            /*vacuity=*/false, /*presburgerStage=*/false,
                            nullptr, /*trackPremises=*/false, p.guards);
      if (!wq.smtlib.empty() && wq.reached) {
        job.witnessScript = scriptOf(wq.smtlib);
        job.witnessWidth = p.witnessWidth;
        job.witnessModel =
            p.witnessFn->getAttrOfType<mlir::StringAttr>("pia.model")
                .getValue()
                .str();
        // A model of a query that gave a spec function's call any value is
        // no more a counterexample than one that ran out of fuel.
        wq.truncated |= wq.lostSpecCall;
        job.witness = std::move(wq);
      }
    }
    if (p.guardedSpec && !p.guards)
      return;
    std::vector<Goal> unused2;
    Query all =
        buildQuery(module, scan, p.fn, p.width, static_cast<int>(p.goal),
                   unused2, /*allAxioms=*/true, /*vacuity=*/false,
                   /*presburgerStage=*/false, nullptr,
                   /*trackPremises=*/false, p.guards, /*paramDefs=*/false,
                   /*showBodies=*/true, coreFile, job.outcome);
    if (all.axioms.size() > job.query.axioms.size() || job.query.leftUnshown) {
      job.fallbackScript = scriptOf(all.smtlib);
      job.fallback = std::move(all);
    }
  };
  std::atomic<size_t> next{0};
  auto worker = [&] {
    for (size_t k; (k = next.fetch_add(1)) < pending.size();)
      if (!options.budget || !options.budget->stopped())
        encode(pending[k]);
  };
  runWorkers(threads, options.onCallingThread, worker);
}

// Frees the text of a job's queries, which solving does not read: it
// reads the scripts made from them. A query's text and its script are
// each as large as the query, and a batch holds hundreds (#907).
void releaseText(Job &job) {
  std::string().swap(job.query.smtlib);
  if (job.fallback)
    std::string().swap(job.fallback->smtlib);
  if (job.witness)
    std::string().swap(job.witness->smtlib);
}

// Solves every job on a pool of threads. Each job writes only its own
// outcome, so the outcomes keep the walk order whatever the schedule.
// How many goals are encoded before they are solved and their queries
// freed (verifyModule), and how many are encoded at once, so that a run
// of large queries, such as a map's functions over its allocators, is
// solved once its scripts pass kBatchBytes rather than held until 256
// goals are encoded (#907).
constexpr size_t kGoalBatch = 256;
constexpr size_t kEncodeChunk = 32;
constexpr size_t kBatchBytes = size_t(256) << 20;

// The bytes of the scripts a batch holds.
size_t scriptBytes(const std::vector<Job> &jobs) {
  size_t n = 0;
  for (const Job &j : jobs)
    n += j.script.size() + j.fallbackScript.size() + j.witnessScript.size() +
         j.query.plain.size() + (j.fallback ? j.fallback->plain.size() : 0);
  return n;
}

double msSince(std::chrono::steady_clock::time_point t) {
  return std::chrono::duration<double, std::milli>(
             std::chrono::steady_clock::now() - t)
      .count();
}

unsigned solveAll(std::vector<Job> &jobs, std::vector<Outcome> &outcomes,
                  const Options &options, Stats &st) {
  if (jobs.empty()) return 0;
  auto began = std::chrono::steady_clock::now();
  unsigned threads = options.jobs ? options.jobs
                                  : std::max(1u, std::thread::hardware_concurrency());
  threads = std::min<size_t>(threads, jobs.size());
  // The largest queries first, so a big one does not start last.
  std::vector<size_t> order(jobs.size());
  for (size_t i = 0; i < order.size(); ++i) order[i] = i;
  std::stable_sort(order.begin(), order.end(), [&](size_t a, size_t b) {
    return jobs[a].script.size() > jobs[b].script.size();
  });
  // Test only (Options::memoryBallastMb): Z3 terms that make the process
  // large before any goal is solved, kept until the process ends.
  if (options.memoryBallastMb) {
    static z3::context ballastCtx;
    static z3::expr_vector ballast(ballastCtx);
    for (unsigned k = 0; Z3_get_estimated_alloc_size() <
                         static_cast<uint64_t>(options.memoryBallastMb) << 20;
         ++k)
      ballast.push_back(ballastCtx.bv_const((cat("ballast", k)).c_str(), 64) +
                        ballastCtx.bv_val(k, 64));
  }
  solve::Options solving = solveOptions(options);
  std::vector<solve::Stats> js(jobs.size());
  std::atomic<size_t> next{0};
  std::atomic<unsigned> signedVerdicts{0};
  auto worker = [&] {
    for (size_t k; (k = next.fetch_add(1)) < order.size();) {
      if (options.budget && options.budget->stopped())
        return;
      size_t i = order[k];
      auto begin = std::chrono::steady_clock::now();
      Outcome &out = outcomes[jobs[i].outcome];
      if (!options.goalsDir.empty()) {
        writeGoalFile(jobs[i], solving, options.goalsDir, out);
        continue;
      }
      // A signed verdict for exactly this goal file proves it (ADR 0115).
      // Only a proof is taken: a failed goal is solved here, so its
      // counterexample and hints come from this piac.
      if (!options.proofsDir.empty()) {
        std::string file =
            solve::packGoal(solve::writeGoal(goalOf(jobs[i]), solving));
        std::optional<solve::Verdict> v =
            solve::trustedVerdict(options.proofsDir, solve::sha256(file),
                                  solving.signature, options.trustedKeys);
        if (v && v->proved) {
          solveJob(jobs[i], solving, out, js[i], /*staged=*/true, &*v);
          ++signedVerdicts;
          continue;
        }
      }
      solveJob(jobs[i], solving, out, js[i], /*staged=*/true);
      // A failed goal's cost is every query it took to find that it fails,
      // which the proved paths do not record for it.
      if (options.reportCost && out.status == Status::Failed && !out.cost) {
        out.cost = js[i].cost;
        out.clauses = js[i].clauses;
      }
      if (!jobs[i].key.empty() && out.status == Status::Proved) {
        if (jobs[i].provedQuery.empty()) {
          storeByKey(jobs[i], options, out, js[i]);
        } else if (jobs[i].provedQuery != queryHash(jobs[i])) {
          out.status = Status::Failed;
          out.method = "its key found the proof of another query";
        }
      }
      out.cached = js[i].cached;
      out.ms = std::chrono::duration<double, std::milli>(
                   std::chrono::steady_clock::now() - begin)
                   .count();
    }
  };
  runWorkers(threads, options.onCallingThread, worker);
  st.signedVerdicts += signedVerdicts;
  for (const solve::Stats &j : js) {
    st.solved += j.solved;
    st.cached += j.cached;
    st.sliced += j.sliced;
    st.unsliced += j.unsliced;
    st.intBlasted += j.intBlasted;
    st.opaque += j.opaque;
    st.presburger += j.presburger;
    st.cost += j.cost;
    st.clauses += j.clauses;
    st.tracked += j.tracked;
    st.trackStopped += j.trackStopped;
    st.trackCost += j.trackCost;
    st.trackClauses += j.trackClauses;
    st.cachedCost += j.cachedCost;
    st.cachedClauses += j.cachedClauses;
  }
  st.solveMs += msSince(began);
  return threads;
}

}  // namespace

bool selects(const std::string &spec, const std::string &where,
             const std::string &function) {
  llvm::StringRef s(spec);
  if (s.ends_with(".pia") || s.ends_with(".pia.md")) {
    // A module: the file part of "file:line:col".
    llvm::StringRef w(where);
    llvm::StringRef file = w.rsplit(':').first.rsplit(':').first;
    return llvm::sys::path::filename(file) == llvm::sys::path::filename(s);
  }
  if (s.contains(':'))
    return where == spec || llvm::StringRef(where).starts_with(cat(spec, ":"));
  // A generic's goals are proved once, in `definition of <name>` over its
  // type parameters' sorts, so its name selects that proof (#1216).
  llvm::StringRef name(function);
  name.consume_front("definition of ");
  // An overload's symbol is its name and parameter types, as `sqrt(f32)`;
  // its plain name selects every overload, and the symbol only that one.
  return name == s || name.starts_with(cat(spec, "("));
}

namespace {

// Whether any of `specs` may select a goal of `fn`: one at the function or
// at any op in it, where buildQuery places them.
bool selectsAny(const std::vector<std::string> &specs, mlir::func::FuncOp fn) {
  std::string name = fn.getSymName().str();
  for (const std::string &spec : specs)
    if (selects(spec, formatLoc(fn.getLoc()), name))
      return true;
  return fn
      .walk([&](Operation *op) {
        std::string where = formatLoc(op->getLoc());
        for (const std::string &spec : specs)
          if (selects(spec, where, name))
            return mlir::WalkResult::interrupt();
        return mlir::WalkResult::advance();
      })
      .wasInterrupted();
}

} // namespace

bool isContractGoal(contract::ObligationKind kind) {
  using K = contract::ObligationKind;
  switch (kind) {
    case K::requires_:
    case K::ensures:
    case K::invariant:
    case K::decreases:
    case K::assert_:
    case K::law:
      return true;
    default:
      return false;
  }
}

// What a box's direct overload may cost to prove: a call it cannot be is
// most often refuted at once, and one that needs more than this is left
// to the descriptor, which is correct either way.
constexpr unsigned kBoxDirectBudget = 2'000'000;

mlir::LogicalResult resolveOverloads(mlir::ModuleOp module,
                                     const Options &options,
                                     std::vector<Dispatch> *dispatch) {
  struct Site {
    std::string fn;
    unsigned index;  // among the function's calls, in walk order
    mlir::func::CallOp call;
    std::vector<std::string> candidates;
  };
  std::vector<Site> sites;
  for (auto fn : module.getOps<mlir::func::FuncOp>()) {
    unsigned i = 0;
    fn.walk([&](mlir::func::CallOp c) {
      if (auto a = c->getAttrOfType<mlir::ArrayAttr>("pia.overload_candidates")) {
        Site s{fn.getSymName().str(), i, c, {}};
        for (auto ref : a.getAsRange<mlir::FlatSymbolRefAttr>())
          s.candidates.push_back(ref.getValue().str());
        sites.push_back(std::move(s));
      }
      ++i;
    });
  }
  if (sites.empty()) return mlir::success();
  module.getContext()->loadDialect<mlir::smt::SMTDialect>();
  // Encoding needs a module without records; the choices are copied back.
  mlir::OwningOpRef<mlir::ModuleOp> copy = module.clone();
  if (mlir::failed(transforms::scalarizeRecords(*copy))) return mlir::failure();
  Options o = options;
  o.only.clear();
  for (Site &s : sites) {
    auto fn = copy->lookupSymbol<mlir::func::FuncOp>(s.fn);
    if (!fn) return mlir::failure();
    mlir::func::CallOp target;
    unsigned i = 0;
    fn.walk([&](mlir::func::CallOp c) {
      if (i++ == s.index) target = c;
    });
    if (!target) return mlir::failure();
    unsigned width = encodingWidth(*copy, fn);
    std::string chosen;
    bool boxDirect = false;
    for (size_t k = 0; k + 1 < s.candidates.size() && chosen.empty(); ++k) {
      target.setCallee(s.candidates[k]);
      // The choice changes the call graph, so which functions run on the
      // device.
      ModuleScan scan(*copy);
      auto callee = copy->lookupSymbol<mlir::func::FuncOp>(s.candidates[k]);
      bool direct = callee && callee->hasAttr("pia.box_direct");
      boxDirect |= direct;
      Options budget = o;
      if (direct)
        budget.rlimit =
            o.rlimit ? std::min(o.rlimit, kBoxDirectBudget) : kBoxDirectBudget;
      std::vector<Goal> goals;
      buildQuery(*copy, scan, fn, width, -1, goals);
      bool all = true;
      for (size_t g = 0; g < goals.size() && all; ++g) {
        if (goals[g].op != target.getOperation() ||
            goals[g].kind != ObligationKind::requires_)
          continue;
        if (goals[g].byIntervals) continue;
        if (goals[g].skipped) {
          all = false;
          continue;
        }
        std::vector<Goal> unused;
        Job job{0,
                buildQuery(*copy, scan, fn, width, static_cast<int>(g), unused),
                width, ""};
        job.script = scriptOf(job.query.smtlib);
        job.encoded = !job.query.smtlib.empty() && job.query.reached;
        job.strategy = strategyOf(fn);
        Outcome out;
        solve::Stats js;
        // The cache is read, not written: this query can be the goal's
        // own, which the Presburger stage may decide at no cost (#1144).
        solve::Options so = solveOptions(budget);
        so.cacheWrites = false;
        solveJob(job, so, out, js, /*staged=*/false);
        all = out.status == Status::Proved;
      }
      if (all) chosen = s.candidates[k];
    }
    if (chosen.empty()) {
      chosen = s.candidates.back();
      auto caller = module.lookupSymbol<mlir::func::FuncOp>(s.fn);
      auto allow = caller ? caller->getAttrOfType<mlir::ArrayAttr>("pia.allow")
                          : nullptr;
      bool allowed = false;
      if (allow)
        for (auto a : allow.getAsRange<mlir::StringAttr>())
          allowed |= a.getValue() == "box_dispatch";
      if (boxDirect && dispatch && !allowed)
        dispatch->push_back({formatLoc(s.call.getLoc()), s.fn,
                             llvm::StringRef(chosen).split('(').first.str()});
    }
    target.setCallee(chosen);
    target->removeAttr("pia.overload_candidates");
    s.call.setCallee(chosen);
    s.call->removeAttr("pia.overload_candidates");
  }
  return mlir::success();
}

// A reachability probe (#685): the arm `arm` of the `scf.if` `op`, whose
// goal `false` is number `goal` of `fn`.
struct Probe {
  mlir::func::FuncOp fn;
  size_t goal;
  unsigned width;
  Operation *op;
  int arm;
};

// What a probe may spend. An arm that cannot run is usually shown so
// quickly; one that can may take a long search for a model, which is not
// worth having, so `unknown` within the budget leaves the arm as it is.
constexpr unsigned kProbeBudget = 20'000;

// Solves each probe and marks each arm it shows cannot run on its `if`,
// as `pia.dead_arms`, for codegen to drop (#685). A probe asks only for
// the arm's path condition, under what its function's code, contracts and
// earlier goals give, so it rests on those goals as codegen's `ends` fact
// does; one whose query was given an `assume`, a theory axiom or a
// contract with no proof behind it marks nothing.
//
// Each probe's query is as costly to build as a goal's, so the probes are
// encoded and solved on --jobs threads, as the goals are (encodeJobs):
// one at a time they took most of a large module's build. Each writes only
// its own slot, so the arms marked are the same whatever the schedule.
void probeArms(mlir::ModuleOp module, const std::vector<Probe> &probes,
               const Options &options, Stats &st) {
  if (probes.empty())
    return;
  const ModuleScan scan(module);
  // Whether each probe was asked, showed its arm cannot run, and its cost.
  struct Result {
    bool asked = false;
    bool dead = false;
    unsigned long long cost = 0;
  };
  std::vector<Result> results(probes.size());
  auto probe = [&](const Probe &pr, Result &res) {
    std::vector<Goal> unused;
    Query q = buildQuery(module, scan, pr.fn, pr.width,
                         static_cast<int>(pr.goal), unused);
    if (q.smtlib.empty() || !q.reached || !q.assumes.empty() ||
        !q.axioms.empty())
      return;
    for (const std::string &c : q.contracts) {
      auto f = module.lookupSymbol<mlir::func::FuncOp>(c);
      if (!f || f->hasAttr("pia.extern") ||
          (f->hasAttr("pia.lower") && !f->hasAttr("pia.lower_proved")))
        return;
    }
    res.asked = true;
    z3::context ctx;
    z3::params p(ctx);
    p.set("timeout", options.timeoutMs);
    unsigned budget = kProbeBudget;
    if (options.rlimit)
      budget = std::min(budget, options.rlimit);
    p.set("rlimit", budget);
    z3::solver s(ctx);
    s.set(p);
    try {
      s.from_string(scriptOf(q.smtlib).c_str());
      unsigned long long before = rlimitCount(s);
      z3::check_result r = s.check();
      res.cost = rlimitCount(s) - before;
      res.dead = r == z3::unsat;
    } catch (const z3::exception &) {
    }
  };
  unsigned threads = options.jobs
                         ? options.jobs
                         : std::max(1u, std::thread::hardware_concurrency());
  // The MLIR context's uniquers lock only when it is multi-threaded.
  if (!module.getContext()->isMultithreadingEnabled())
    threads = 1;
  threads = std::min<size_t>(threads, probes.size());
  if (threads > 1)
    module->walk([](mlir::Block *block) { block->recomputeOpOrder(); });
  std::atomic<size_t> next{0};
  auto worker = [&] {
    Budget::Guard guard(options.budget);
    for (size_t k; (k = next.fetch_add(1)) < probes.size();)
      if (!options.budget || !options.budget->stopped())
        probe(probes[k], results[k]);
  };
  runWorkers(threads, options.onCallingThread, worker);
  llvm::DenseMap<Operation *, llvm::SmallVector<int64_t, 2>> dead;
  for (size_t k = 0; k < probes.size(); ++k) {
    const Result &res = results[k];
    st.probes += res.asked;
    st.probeCost += res.cost;
    if (!res.dead)
      continue;
    ++st.deadArms;
    dead[probes[k].op].push_back(probes[k].arm);
  }
  for (auto &[op, arms] : dead)
    op->setAttr("pia.dead_arms",
                mlir::DenseI64ArrayAttr::get(module.getContext(), arms));
}

// Whether a probe's query rests only on what the module proves: no
// `assume`, no theory axiom, and no contract of an extern or of a lowering
// not proved (#685, #807).
bool restsOnProofs(mlir::ModuleOp module, const Query &q) {
  if (q.smtlib.empty() || !q.reached || !q.assumes.empty() || !q.axioms.empty())
    return false;
  for (const std::string &c : q.contracts) {
    auto f = module.lookupSymbol<mlir::func::FuncOp>(c);
    if (!f || f->hasAttr("pia.extern") ||
        (f->hasAttr("pia.lower") && !f->hasAttr("pia.lower_proved")))
      return false;
  }
  return true;
}

// Runs `work(k)` for k below `n` on --jobs threads, as probeArms does.
void onThreads(mlir::ModuleOp module, const Options &options, size_t n,
               llvm::function_ref<void(size_t)> work) {
  unsigned threads = options.jobs
                         ? options.jobs
                         : std::max(1u, std::thread::hardware_concurrency());
  // The MLIR context's uniquers lock only when it is multi-threaded.
  if (!module.getContext()->isMultithreadingEnabled())
    threads = 1;
  threads = std::min<size_t>(threads, n);
  if (threads > 1)
    module->walk([](mlir::Block *block) { block->recomputeOpOrder(); });
  std::atomic<size_t> next{0};
  auto worker = [&] {
    Budget::Guard guard(options.budget);
    for (size_t k; (k = next.fetch_add(1)) < n;)
      if (!options.budget || !options.budget->stopped())
        work(k);
  };
  runWorkers(threads, options.onCallingThread, worker);
}

// Solves the access probes (#807, verify/Accesses.h): for each pair of
// accesses of one buffer, whether any iteration of one can touch the
// element any iteration of the other touches. A probe holds when every
// goal of its function is proved, by the Presburger stage and then Z3 on
// a probe's budget, from the function's `requires` and the loops' bounds
// alone, with nothing trusted. Each pair that holds is listed on its
// function as `pia.disjoint`, with the probe's goal ids, for codegen's
// `disjoint` fact; the probe functions are then erased. Like the arm
// probes, these are asked only by a build that optimises, and are not
// outcomes: one that fails costs a fact, never an error.
// What each goal of an access probe may spend in Z3. Disjoint rows of a
// matrix, `i * n + j` against `k * n + j` with `k < i`, cost about 70,000
// by int-blasting; an overlap that is real can spend it all, at most once
// per goal and 16 probes per function (raiseAccessProbes).
constexpr unsigned kAccessProbeBudget = 200'000;

void probeAccesses(mlir::ModuleOp module, const Options &options, Stats &st) {
  std::vector<AccessProbe> probes = raiseAccessProbes(module);
  if (probes.empty())
    return;
  // After the probes are made: they are functions of the module.
  const ModuleScan scan(module);
  mlir::SymbolTable symbols(module);
  std::vector<unsigned> widths;
  for (const AccessProbe &p : probes)
    widths.push_back(encodingWidth(module, p.probe, &symbols));
  struct Result {
    bool proved = false;
    size_t goals = 0;
    bool smt = false;
    unsigned long long cost = 0;
  };
  std::vector<Result> results(probes.size());
  onThreads(module, options, probes.size(), [&](size_t k) {
    const AccessProbe &p = probes[k];
    Result &res = results[k];
    std::vector<Goal> goals;
    buildQuery(module, scan, p.probe, widths[k], -1, goals);
    if (goals.empty())
      return;
    for (const Goal &g : goals)
      if (g.skipped || g.probeArm >= 0)
        return;
    for (size_t i = 0; i < goals.size(); ++i) {
      if (goals[i].byIntervals)
        continue;
      std::vector<Goal> unused;
      Query q =
          buildQuery(module, scan, p.probe, widths[k], static_cast<int>(i),
                     unused, false, false, options.presburger);
      if (!restsOnProofs(module, q))
        return;
      bool proved = q.fpl.kind == presburger::Result::Kind::Proved ||
                    (q.fplProblem && presburger::solve(*q.fplProblem).kind ==
                                         presburger::Result::Kind::Proved);
      // An index is often a product of a loop variable and a parameter,
      // `i * n + j`, so a quantifier-free probe goes to Z3's int-blasting
      // solver (ADR 0066), as a goal does, before the bit-blaster.
      std::string script = scriptOf(q.smtlib);
      bool blast = options.intBlast && canIntBlast(script);
      unsigned long long spent = 0;
      for (int attempt = blast ? 0 : 1; !proved && attempt < 2; ++attempt) {
        z3::context ctx;
        z3::params prm(ctx);
        prm.set("timeout", options.timeoutMs);
        // The two attempts share one budget, so a probe that neither
        // decides costs no more than one that one of them does.
        unsigned long long left =
            kAccessProbeBudget -
            std::min<unsigned long long>(spent, kAccessProbeBudget);
        if (left < 1000)
          break;
        unsigned budget = static_cast<unsigned>(left);
        if (options.rlimit)
          budget = std::min(budget, options.rlimit);
        prm.set("rlimit", budget);
        z3::solver s =
            attempt == 0
                ? (z3::tactic(ctx, "ackermannize_bv") & z3::tactic(ctx, "smt"))
                      .mk_solver()
                : z3::solver(ctx);
        if (attempt == 0)
          prm.set("smt.bv.solver", 2u);
        s.set(prm);
        try {
          s.from_string(
              (attempt == 0 ? solve::shiftsAsProducts(script) : script)
                  .c_str());
          unsigned long long before = rlimitCount(s);
          z3::check_result r = s.check();
          res.cost += rlimitCount(s) - before;
          res.smt = true;
          proved = r == z3::unsat;
          spent += rlimitCount(s) - before;
          // A model from int-blasting is a real overlap, since the
          // translation is exact: the bit-blaster would find it again.
          if (r == z3::sat)
            break;
        } catch (const z3::exception &) {
        }
      }
      if (!proved)
        return;
    }
    res.goals = goals.size();
    res.proved = true;
  });
  mlir::Builder b(module.getContext());
  auto append = [&](mlir::func::FuncOp fn, llvm::StringRef name,
                    mlir::Attribute entry) {
    llvm::SmallVector<mlir::Attribute> list;
    if (auto old = fn->getAttrOfType<mlir::ArrayAttr>(name))
      list.append(old.begin(), old.end());
    list.push_back(entry);
    fn->setAttr(name, b.getArrayAttr(list));
  };
  auto idsOf = [&](AccessProbe &p, const Result &res,
                   llvm::SmallVectorImpl<mlir::Attribute> &ids) {
    for (size_t i = 0; i < res.goals; ++i)
      ids.push_back(
          b.getStringAttr(p.probe.getSymName() + "/" + llvm::Twine(i)));
  };
  // A loop's probes are listed together, and it is independent when all
  // of them hold (#806).
  struct Loop {
    mlir::func::FuncOp fn;
    bool holds = true;
    llvm::SmallVector<mlir::Attribute> ids;
  };
  llvm::MapVector<int64_t, Loop> loops;
  for (size_t k = 0; k < probes.size(); ++k) {
    AccessProbe &p = probes[k];
    const Result &res = results[k];
    ++st.accessProbes;
    st.accessCost += res.cost;
    if (p.loop >= 0) {
      Loop &l = loops[p.loop];
      l.fn = p.fn;
      l.holds = l.holds && res.proved;
      idsOf(p, res, l.ids);
    } else if (res.proved) {
      ++st.disjointPairs;
      llvm::SmallVector<mlir::Attribute> ids;
      idsOf(p, res, ids);
      append(
          p.fn, kDisjoint,
          b.getDictionaryAttr(
              {b.getNamedAttr("a", b.getI64IntegerAttr(p.a)),
               b.getNamedAttr("b", b.getI64IntegerAttr(p.b)),
               b.getNamedAttr("goals", b.getArrayAttr(ids)),
               b.getNamedAttr("engine", b.getStringAttr(
                                            res.smt ? "smt" : "presburger"))}));
    }
    p.probe.erase();
  }
  for (auto &[tag, l] : loops) {
    ++st.loopProbes;
    if (!l.holds)
      continue;
    ++st.independentLoops;
    append(
        l.fn, kIndependent,
        b.getDictionaryAttr({b.getNamedAttr("loop", b.getI64IntegerAttr(tag)),
                             b.getNamedAttr("goals", b.getArrayAttr(l.ids))}));
  }
}

// `--check-vacuity` (ADR 0036, step 7): a goal proved with a trusted
// axiom or an `assume` is solved again with its hypotheses only, without
// the negated goal. If they are unsatisfiable on their own, the goal was
// proved from a contradiction, and that is an error that names the
// trusted items in the unsat core. A goal whose proof used nothing
// trusted is not checked: its hypotheses are its own contracts and code.
constexpr unsigned long long kVacuityMinBudget = 1'000'000;
constexpr unsigned long long kVacuityFactor = 10;

std::vector<std::set<std::string>>
trustItems(mlir::ModuleOp module, const std::vector<Outcome> &outcomes,
           const std::set<std::string> &trustedFunctions);

// Narrowing the trusted class (ADR 0098, #758). A goal's premises are
// everything its query was given, which is sound but coarse: a goal that
// never needed an `assume` before it, or a trusted callee's contract,
// still loses its facts. A trusted goal is solved again with every premise
// tracked: the `assume`s, theory axioms and callees' `ensures`, and also
// the function's earlier goals and loop invariants, which a proof can use
// in place of any of them. Its premises are then what the unsat core
// names, with each goal or invariant as `goal <id>`, and classifyTrust
// closes over those. A goal whose tracked solve does not finish in its
// budget keeps every premise, as before. A callee's contract used as the
// definition of a pure call is never tracked, so it stays a premise.
//
// Solving again costs about what the proof did, so only the goals a fact
// rests on by itself are narrowed: a result that fits its type (`nowrap`),
// a callee's precondition at a call (`apart`, `range`, `dereferenceable`
// and the assumes of a `requires`) and a loop invariant (its assume). Then
// each trusted goal their cores name, in rounds, since a fact is only as
// good as those. The facts that rest on every goal of a function, and a
// function's trust as a callee, stay as they were unless every goal of the
// function was narrowed.
constexpr unsigned long long kNarrowMinBudget = 1'000'000;
constexpr unsigned long long kNarrowFactor = 4;

// The goals a fact rests on by itself (narrowTrust).
bool narrowsFact(contract::ObligationKind k) {
  using contract::ObligationKind;
  return k == ObligationKind::nooverflow || k == ObligationKind::requires_ ||
         k == ObligationKind::invariant;
}

template <typename Proof>
void narrowTrust(mlir::ModuleOp module, const std::vector<Proof> &proofs,
                 const std::map<Operation *, std::vector<Operation *>> &goalOps,
                 std::vector<Outcome> &outcomes, const Options &options,
                 Stats &st) {
  const ModuleScan scan(module);
  std::vector<std::set<std::string>> items = trustItems(module, outcomes, {});
  // The proof of each trusted goal, by function and goal id.
  std::map<std::pair<std::string, int64_t>, std::vector<const Proof *>> trusted;
  for (const Proof &pr : proofs) {
    if (pr.outcome >= outcomes.size() || items[pr.outcome].empty())
      continue;
    const Outcome &o = outcomes[pr.outcome];
    if (o.status == Status::Proved && !o.generic &&
        o.function == mlir::func::FuncOp(pr.fn).getSymName().str())
      trusted[{o.function, o.goal}].push_back(&pr);
  }
  if (trusted.empty())
    return;
  std::vector<const Proof *> work;
  std::set<std::pair<std::string, int64_t>> asked;
  for (auto &[key, prs] : trusted) {
    bool fact = llvm::any_of(prs, [&](const Proof *pr) {
      return narrowsFact(outcomes[pr->outcome].kind);
    });
    if (!fact)
      continue;
    asked.insert(key);
    work.insert(work.end(), prs.begin(), prs.end());
  }
  // Each function's invariant ops, so that a core's `invariant n` becomes
  // `goal <id>`, as `goal k` does by goalOps.
  std::map<Operation *, llvm::SmallVector<Operation *>> invariants;
  auto idOf = [](Operation *op) -> std::optional<int64_t> {
    if (mlir::isa<mlir::func::FuncOp>(op))
      return -1;
    if (auto g = op->getAttrOfType<mlir::IntegerAttr>("pia.goal"))
      return g.getInt();
    return std::nullopt;
  };
  struct Result {
    bool asked = false;
    bool found = false;
    bool stopped = false; // by the wall clock: a result of the machine
    std::vector<std::string> premises;
    unsigned long long cost = 0;
  };
  auto narrow = [&](const Proof &pr, Result &res) {
    mlir::func::FuncOp fn = pr.fn;
    const Outcome &o = outcomes[pr.outcome];
    auto ops = goalOps.find(fn.getOperation());
    if (ops == goalOps.end())
      return;
    const std::vector<Operation *> &goalsOf = ops->second;
    const llvm::SmallVector<Operation *> &invariantsOf =
        invariants.at(fn.getOperation());
    // The proof's own query, labelled when it was encoded, unless the goal
    // was proved by the fallback with every axiom, or found trusted only
    // through a core of another goal.
    Query q;
    if (pr.tracked && !o.fallback) {
      q = *pr.tracked;
    } else {
      std::vector<Goal> unused;
      q = buildQuery(module, scan, fn, pr.width, static_cast<int>(pr.goal),
                     unused,
                     /*allAxioms=*/o.fallback, /*vacuity=*/false,
                     /*presburgerStage=*/false, nullptr,
                     /*trackPremises=*/true);
    }
    if (q.smtlib.empty() || !q.reached || q.genericProof)
      return;
    res.asked = true;
    std::vector<std::string> core;
    // The proof cache keeps each core under its own key, so a warm build
    // does not solve again (ADR 0032).
    std::string key;
    SolverCost cachedCost;
    bool labelled = !q.axiomAsserts.empty() || !q.premiseAsserts.empty();
    solve::ProofCache cache{options.cacheDir, options.proofMemory};
    if (cache && labelled) {
      // The labels are not in `smtlib`, so they are part of the key.
      std::string text = cat("narrowed premises\n", q.smtlib);
      for (auto &[i, label] : q.premiseAsserts)
        text += cat(i, " ", label, "\n");
      key = goalHash(text, solve::keyedRlimit(cache, options.rlimit),
                     std::string(pia::solver::signature()));
    }
    if (!key.empty() && cacheLookup(cache, key, cachedCost, &core)) {
      // Found: `core` is what the solve below gave.
    } else if (labelled) {
      unsigned long long budget = std::max<unsigned long long>(
          kNarrowMinBudget, kNarrowFactor * o.cost);
      if (options.rlimit)
        budget = std::min<unsigned long long>(budget, options.rlimit);
      z3::context ctx;
      z3::params p(ctx);
      p.set("timeout", std::min(options.timeoutMs, kTrackedTimeoutMs));
      p.set("rlimit", static_cast<unsigned>(
                          std::min<unsigned long long>(budget, UINT_MAX)));
      SolverCost spent;
      try {
        z3::solver plain(ctx);
        std::unique_ptr<z3::solver> t =
            tracked(ctx, plain, q, p, /*premises=*/true);
        if (!t)
          return;
        SolverCost before = solverCost(*t);
        z3::check_result r = t->check();
        spent = solverCost(*t) - before;
        res.cost = spent.rlimit;
        if (r != z3::unsat) {
          // Out of budget or out of time: only the reason says which.
          std::string why = r == z3::unknown ? t->reason_unknown() : "";
          res.stopped = why.find("timeout") != std::string::npos ||
                        why.find("canceled") != std::string::npos;
          return;
        }
        core = coreAxioms(*t);
      } catch (const z3::exception &) {
        return;
      }
      if (!key.empty())
        cacheStore(cache, key, spent, &core);
    }
    std::set<std::string> premises;
    auto goalPremise = [&](Operation *op) {
      if (!op)
        return false;
      std::optional<int64_t> id = idOf(op);
      if (!id)
        return false;
      premises.insert(cat("goal ", *id));
      return true;
    };
    for (const std::string &c : core) {
      llvm::StringRef r(c);
      unsigned k = 0;
      if (r.starts_with("assume ") || r.starts_with("contract ")) {
        premises.insert(c);
      } else if (r.consume_front("goal ")) {
        if (r.getAsInteger(10, k) || k >= goalsOf.size() ||
            !goalPremise(goalsOf[k]))
          return;
      } else if (r.consume_front("invariant ")) {
        if (r.getAsInteger(10, k) || k >= invariantsOf.size() ||
            !goalPremise(invariantsOf[k]))
          return;
      } else {
        premises.insert(cat("axiom ", c));
      }
    }
    for (const std::string &c : q.untrackedContracts)
      premises.insert(cat("contract ", c));
    res.found = true;
    res.premises.assign(premises.begin(), premises.end());
  };
  unsigned threads = options.jobs
                         ? options.jobs
                         : std::max(1u, std::thread::hardware_concurrency());
  if (!module.getContext()->isMultithreadingEnabled())
    threads = 1;
  if (threads > 1)
    module->walk([](mlir::Block *block) { block->recomputeOpOrder(); });
  while (!work.empty()) {
    // Listed before the workers start, which only read them.
    for (const Proof *pr : work) {
      mlir::func::FuncOp fn = pr->fn;
      auto [it, fresh] = invariants.try_emplace(fn.getOperation());
      if (fresh)
        it->second = invariantOps(fn);
    }
    std::vector<Result> results(work.size());
    std::atomic<size_t> next{0};
    auto worker = [&] {
      for (size_t k; (k = next.fetch_add(1)) < work.size();)
        narrow(*work[k], results[k]);
    };
    runWorkers(static_cast<unsigned>(std::min<size_t>(threads, work.size())),
               options.onCallingThread, worker);
    std::vector<const Proof *> more;
    for (size_t k = 0; k < work.size(); ++k) {
      Result &res = results[k];
      st.trustCores += res.asked;
      st.trustCoreCost += res.cost;
      st.trackStopped += res.stopped;
      if (!res.found)
        continue;
      ++st.trustNarrowed;
      Outcome &o = outcomes[work[k]->outcome];
      for (const std::string &p : res.premises) {
        llvm::StringRef r(p);
        int64_t id = 0;
        if (!r.consume_front("goal ") || r.getAsInteger(10, id))
          continue;
        auto it = trusted.find({o.function, id});
        if (it != trusted.end() && asked.insert(it->first).second)
          more.insert(more.end(), it->second.begin(), it->second.end());
      }
      o.premises = std::move(res.premises);
      o.narrowed = true;
    }
    work = std::move(more);
  }
}

template <typename Proof>
void checkVacuity(mlir::ModuleOp module, const std::vector<Proof> &proofs,
                  std::vector<Outcome> &outcomes, std::vector<Operation *> &opOf,
                  const Options &options, Stats &st) {
  const ModuleScan scan(module);
  std::set<std::string> trusted;
  for (auto fn : module.getOps<mlir::func::FuncOp>())
    if (isTrustedAxiom(fn))
      trusted.insert(fn.getSymName().str());
  auto isTrusted = [&](const std::string &item) {
    return trusted.count(item) || llvm::StringRef(item).starts_with("assume ");
  };
  std::map<size_t, Outcome> failures;  // after the outcome they check
  for (const Proof &pr : proofs) {
    const Outcome &o = outcomes[pr.outcome];
    if (o.status != Status::Proved) continue;
    if (std::none_of(o.axiomsUsed.begin(), o.axiomsUsed.end(), isTrusted)) continue;
    std::vector<Goal> unused;
    Query q =
        buildQuery(module, scan, pr.fn, pr.width, static_cast<int>(pr.goal),
                   unused, /*allAxioms=*/false, /*vacuity=*/true);
    if (q.smtlib.empty() || !q.reached) continue;
    ++st.vacuityChecks;
    // A contradiction is usually found fast, while showing the hypotheses
    // satisfiable can mean a long search for a model of quantified axioms.
    // So the check gets a budget of its own, from the goal's cost:
    // `unknown` within it leaves the goal proved, counted as unchecked.
    unsigned long long budget = std::max<unsigned long long>(
        kVacuityMinBudget, kVacuityFactor * o.cost);
    if (options.rlimit) budget = std::min<unsigned long long>(budget, options.rlimit);
    z3::context ctx;
    z3::params p(ctx);
    p.set("timeout", options.timeoutMs);
    p.set("rlimit", static_cast<unsigned>(std::min<unsigned long long>(budget, UINT_MAX)));
    z3::solver plain(ctx);
    plain.set(p);
    std::vector<std::string> core;
    try {
      plain.from_string(scriptOf(q.smtlib).c_str());
      std::unique_ptr<z3::solver> t = tracked(ctx, plain, q, p);
      z3::solver &s = t ? *t : plain;
      unsigned long long before = rlimitCount(s);
      z3::check_result r = s.check();
      st.vacuityCost += rlimitCount(s) - before;
      if (r == z3::unknown) ++st.vacuityUnknown;
      if (r != z3::unsat) continue;
      if (t) core = coreAxioms(*t);
    } catch (const z3::exception &) {
      ++st.vacuityUnknown;
      continue;
    }
    ++st.vacuous;
    Outcome f;
    f.status = Status::Failed;
    f.kind = o.kind;
    f.where = o.where;
    f.function = o.function;
    f.claim = "the proof is not vacuous";
    std::string named;
    for (const std::string &c : core)
      if (isTrusted(c))
        named += (named.empty() ? "" : ", ") +
                 (llvm::StringRef(c).starts_with("assume ")
                      ? cat("the 'assume' at ", c.substr(7))
                      : c);
    f.method =
        cat("its hypotheses contradict each other, so '", o.claim,
            "' was proved from a contradiction",
            (named.empty() ? std::string(", with no trusted item in the core")
                           : cat(": ", named)));
    failures.emplace(pr.outcome, std::move(f));
  }
  if (failures.empty()) return;
  std::vector<Outcome> out;
  std::vector<Operation *> ops;
  for (size_t i = 0; i < outcomes.size(); ++i) {
    out.push_back(std::move(outcomes[i]));
    ops.push_back(opOf[i]);
    if (auto it = failures.find(i); it != failures.end()) {
      out.push_back(std::move(it->second));
      ops.push_back(opOf[i]);
    }
  }
  outcomes = std::move(out);
  opOf = std::move(ops);
}

// Whether a goal's hypotheses can hold: the goal's query without its negated
// claim, as --check-vacuity asks it. `sat` gives the parameters' values.
struct Hypotheses {
  bool encoded = false;
  // Whether a spec function in it was left uninterpreted, opaque or past
  // its fuel, so that `sat` is an answer only as far as it unfolds.
  bool partial = false;
  z3::check_result result = z3::unknown;
  std::string reason; // for `unknown`
  std::vector<ModelValue> values;
};

Hypotheses askHypotheses(mlir::ModuleOp module, const ModuleScan &scan,
                         mlir::func::FuncOp fn, unsigned width, size_t goal,
                         bool allAxioms, const Options &options, Stats &st,
                         Outcome &out) {
  Hypotheses h;
  std::vector<Goal> unused;
  Query q = buildQuery(module, scan, fn, width, static_cast<int>(goal), unused,
                       allAxioms, /*vacuity=*/true);
  if (q.smtlib.empty() || !q.reached)
    return h;
  h.encoded = true;
  h.partial = q.truncated || !q.opaque.empty();
  // A session asks once (#334), and keeps the values of a `sat` and the
  // reason of an `unknown` that ran out of the budget for axioms. The key
  // says the answer is to whether the facts can be met, so it is never read
  // as a goal's proof.
  std::string key;
  if (options.proofMemory) {
    key = goalHash(cat("a value exists\n", q.smtlib), 0,
                   std::string(pia::solver::signature()));
    if (auto e = options.proofMemory->find(key)) {
      if (e->core.size() == 1) {
        h.reason = e->core[0];
      } else {
        h.result = z3::sat;
        for (size_t i = 0; i + 1 < e->core.size(); i += 2)
          h.values.push_back({e->core[i], e->core[i + 1]});
      }
      out.cost = e->cost;
      out.cached = true;
      ++st.cached;
      return h;
    }
  }
  z3::context ctx;
  z3::params p(ctx);
  p.set("timeout", options.timeoutMs);
  // Over a theory's own axioms only `unsat` is an answer, so Z3 does not
  // search for a model of them, which took nearly all of the cost.
  if (allAxioms) {
    p.set("auto_config", false);
    p.set("smt.mbqi", false);
  }
  // Z3's model search over quantified axioms may not stop at the timeout,
  // so a query with axioms has the consistency check's budget (#1027).
  unsigned rlimit = options.rlimit;
  if (!q.axioms.empty())
    rlimit = rlimit ? std::min(rlimit, kTheoryCheckRlimit) : kTheoryCheckRlimit;
  if (rlimit)
    p.set("rlimit", rlimit);
  z3::solver solver(ctx);
  solver.set(p);
  try {
    solver.from_string(scriptOf(q.smtlib).c_str());
    unsigned long long before = rlimitCount(solver);
    auto started = std::chrono::steady_clock::now();
    h.result = solver.check();
    out.ms = msSince(started);
    out.cost = rlimitCount(solver) - before;
    if (h.result == z3::unknown)
      h.reason = solver.reason_unknown();
    if (h.result == z3::sat) {
      z3::model m = solver.get_model();
      std::vector<std::string> values =
          solve::modelValues(ctx, m, q.symbols, width);
      for (size_t i = 0; i < q.decls.size() && i < values.size(); ++i)
        h.values.push_back(
            {q.decls[i].display, displayValue(q.decls[i], values[i])});
    }
  } catch (const z3::exception &e) {
    h.result = z3::unknown;
    h.reason = e.msg();
  }
  ++st.solved;
  st.cost += out.cost;
  if (options.proofMemory &&
      (h.result == z3::sat ||
       (h.result == z3::unknown &&
        h.reason.find("resource") != std::string::npos))) {
    ProofMemory::Entry e;
    e.cost = e.totalCost = out.cost;
    if (h.result == z3::sat)
      for (const ModelValue &v : h.values) {
        e.core.push_back(v.name);
        e.core.push_back(v.value);
      }
    else
      e.core.push_back(h.reason);
    options.proofMemory->store(key, std::move(e));
  }
  return h;
}

// A model's carrier (ADR 0102, section 1): the lemma `m.carrier.s (x : t)`
// with `pia.carrier` holds when some x meets t's refinements and
// invariant, which is its goal's hypotheses being satisfiable. SMT sorts
// are never empty, so without this a model over a type with no values
// meets any axioms (#741). `unsat` and `unknown` both fail the model.
void checkCarrier(mlir::ModuleOp module, const ModuleScan &scan,
                  mlir::func::FuncOp fn, unsigned width, size_t goal,
                  const Options &options, Stats &st, Outcome &out) {
  Hypotheses h = askHypotheses(module, scan, fn, width, goal,
                               /*allAxioms=*/false, options, st, out);
  out.status = Status::Failed;
  if (!h.encoded) {
    out.method = "piac could not encode the type's facts";
    out.hint = "name a value of the type with '@witness(e)' after it";
    return;
  }
  if (h.result == z3::sat) {
    out.status = Status::Proved;
    out.method = "smt";
    return;
  }
  if (h.result == z3::unsat) {
    out.method = "no value meets the type's refinements and invariant";
    out.hint = "a model whose sort has no values meets any axioms, "
               "contradictory ones too, so everything that uses the theory "
               "would be proved: give the sort a type that has values";
    return;
  }
  out.method =
      cat("the solver found no value of the type",
          (h.reason.empty() ? std::string() : cat(" (", h.reason, ")")));
  out.hint = "name a value of the type with '@witness(e)' after it, as in "
             "'let sort s = t @witness(e)'";
}

// An axiom that can apply (ADR 0102, section 2): the lemma `m.applies.a`,
// the axiom's parameters and `requires`, holds when some values of the
// model's types meet them. An axiom whose `requires` never holds is met by
// every model and says nothing (#751). In a theory with no model in Pia the
// same is asked over the theory's other axioms, where only `unsat` is an
// answer: the solver often cannot build a model of quantified axioms, and
// the trust report lists them as trusted either way. Returns whether the
// outcome is one to report.
bool checkApplies(mlir::ModuleOp module, const ModuleScan &scan,
                  mlir::func::FuncOp fn, unsigned width, size_t goal,
                  const Options &options, Stats &st, Outcome &out) {
  bool modelled = fn->hasAttr("pia.model");
  Hypotheses h = askHypotheses(module, scan, fn, width, goal,
                               /*allAxioms=*/!modelled, options, st, out);
  std::string axiom =
      fn->getAttrOfType<mlir::StringAttr>("pia.applies").getValue().str();
  std::string requirement =
      fn->getAttrOfType<mlir::StringAttr>("pia.applies_requires")
          .getValue()
          .str();
  if (h.result == z3::sat) {
    AxiomInstance found;
    found.axiom = axiom;
    if (modelled)
      found.model =
          fn->getAttrOfType<mlir::StringAttr>("pia.model").getValue().str();
    found.values = std::move(h.values);
    st.axiomInstances.push_back(std::move(found));
    if (h.partial)
      out.claim += ", as far as its spec functions unfold";
    out.status = Status::Proved;
    out.method = "smt";
    return modelled;
  }
  out.status = Status::Failed;
  if (h.result == z3::unsat) {
    out.method = cat("its requires never holds: ", requirement);
    out.hint = "an axiom that never applies says nothing, and every model "
               "meets it: fix its 'requires', or delete the axiom";
    return true;
  }
  out.method =
      h.encoded
          ? cat("the solver found no values that meet its requires",
                (h.reason.empty() ? std::string() : cat(" (", h.reason, ")")))
          : std::string("piac could not encode its requires");
  return modelled;
}

// A value of a model as a report shows it: a number, `true` or `false`, or
// "" for a value with no such form.
std::string scalarText(const z3::expr &v, unsigned width) {
  if (v.is_true() || v.is_false())
    return v.is_true() ? "true" : "false";
  if (v.is_bv() && v.is_numeral() && v.get_sort().bv_size() == width)
    return solve::signedDecimal(v.get_decimal_string(0), width);
  if (v.is_numeral())
    return Z3_get_numeral_string(v.ctx(), v);
  return "";
}

// A `@refutable` lemma (ADR 0102, section 3): what the axioms must not
// imply. It holds when a model meets them, and its `requires`, and its
// claim is false there. The theory's own model is tried first, where
// everything is concrete, and then any model of every axiom.
void checkRefutable(mlir::ModuleOp module, const ModuleScan &scan,
                    mlir::func::FuncOp fn, mlir::func::FuncOp witness,
                    int witnessGoal, unsigned width, unsigned witnessWidth,
                    size_t goal, const Options &options, Stats &st,
                    Outcome &out) {
  // The theories' constants the lemma names, which the model gives values.
  std::vector<std::string> constants;
  fn.walk([&](mlir::func::CallOp c) {
    std::string callee = c.getCallee().str();
    if (c.getNumOperands() == 0 && !llvm::is_contained(constants, callee))
      constants.push_back(callee);
  });
  std::string reason;
  // Whether the query has a model, `sat`, or none, `unsat`.
  auto ask = [&](const Query &q, unsigned w, const std::string &model) {
    if (q.smtlib.empty() || !q.reached) {
      reason = "piac could not encode the claim";
      return z3::unknown;
    }
    z3::context ctx;
    z3::params p(ctx);
    p.set("timeout", options.timeoutMs);
    unsigned rlimit = options.rlimit;
    if (!q.axioms.empty())
      rlimit =
          rlimit ? std::min(rlimit, kTheoryCheckRlimit) : kTheoryCheckRlimit;
    if (rlimit)
      p.set("rlimit", rlimit);
    z3::solver solver(ctx);
    solver.set(p);
    z3::check_result r = z3::unknown;
    try {
      solver.from_string(scriptOf(q.smtlib).c_str());
      unsigned long long before = rlimitCount(solver);
      auto started = std::chrono::steady_clock::now();
      r = solver.check();
      out.ms += msSince(started);
      out.cost += rlimitCount(solver) - before;
      if (r == z3::unknown)
        reason = solver.reason_unknown();
      if (r == z3::sat && (q.truncated || !q.opaque.empty() || q.lostAxiom)) {
        // Its model may give what was left out a value it does not have.
        reason = "a model leaves out part of a definition or an axiom";
        r = z3::unknown;
      }
      if (r == z3::sat) {
        z3::model m = solver.get_model();
        out.model = model;
        std::vector<std::string> values =
            solve::modelValues(ctx, m, q.symbols, w);
        std::string shown;
        auto show = [&](const std::string &name, const std::string &value) {
          // A value of an abstract sort has no name but the solver's.
          if (!value.empty() && value.find("!val!") == std::string::npos)
            shown += cat(shown.empty() ? "" : ", ", name, " = ", value);
        };
        for (size_t i = 0; i < q.decls.size() && i < values.size(); ++i)
          show(q.decls[i].display, displayValue(q.decls[i], values[i]));
        for (unsigned i = 0; i < m.num_consts(); ++i) {
          z3::func_decl d = m.get_const_decl(i);
          if (llvm::is_contained(constants, d.name().str()))
            show(d.name().str(), scalarText(m.get_const_interp(d), w));
        }
        out.claim += cat(": refuted, as intended",
                         model.empty() ? std::string()
                                       : cat(" in the model '", model, "'"),
                         shown.empty() ? "" : ", at ", shown);
      }
    } catch (const z3::exception &e) {
      reason = e.msg();
      r = z3::unknown;
    }
    ++st.solved;
    return r;
  };
  std::vector<Goal> unused;
  z3::check_result r = z3::unknown;
  if (witness && witnessGoal >= 0)
    r = ask(
        buildQuery(module, scan, witness, witnessWidth, witnessGoal, unused),
        witnessWidth,
        witness->getAttrOfType<mlir::StringAttr>("pia.model").getValue().str());
  // That the claim holds in one model says nothing of the others.
  if (r != z3::sat) {
    unused.clear();
    r = ask(buildQuery(module, scan, fn, width, static_cast<int>(goal), unused,
                       /*allAxioms=*/true),
            width, "");
  }
  out.model.clear();
  st.cost += out.cost;
  if (r == z3::sat) {
    out.status = Status::Proved;
    out.method = "smt";
    return;
  }
  out.status = Status::Failed;
  if (r == z3::unsat) {
    out.method = "it follows from them";
    out.hint = "the theory says more than it should: weaken the axioms, or, "
               "if the claim is meant to hold, make this an ordinary lemma";
    return;
  }
  out.method =
      cat("the solver found no model of the axioms where the claim is false",
          reason.empty() ? std::string() : cat(" (", reason, ")"));
  out.hint = "give the theory a model where the claim is false, which is "
             "tried first";
}

// A theory's one-point model (ADR 0102, section 3): a model where each of
// its sorts has one value. When the axioms hold there, every value of a
// sort is equal as far as the theory can tell. The query is the consistency
// check's with each sort declared as a type of one constructor.
struct OnePoint {
  z3::check_result result = z3::unknown;
  std::string shown, reason;
};

OnePoint findOnePoint(mlir::ModuleOp module, const ModuleScan &scan,
                      mlir::func::FuncOp axiom, const std::string &theory,
                      const Options &options, Stats &st) {
  OnePoint found;
  Query q = buildTheoryQuery(module, scan, axiom, theory);
  if (q.smtlib.empty() || q.lostAxiom) {
    found.reason = "piac could not encode every axiom";
    return found;
  }
  std::string script = scriptOf(q.smtlib);
  // `(declare-sort T.s 0)` -> `(declare-datatypes ((T.s 0)) (((only!0))))`.
  std::set<std::string> points;
  static constexpr llvm::StringLiteral kDecl = "(declare-sort ";
  std::string own = cat(theory.substr(0, theory.find('<')), ".");
  size_t at = 0;
  while ((at = script.find(kDecl.data(), at)) != std::string::npos) {
    size_t from = at + kDecl.size();
    size_t end = script[from] == '|' ? script.find('|', from + 1) + 1
                                     : script.find(' ', from);
    std::string sort = script.substr(from, end - from);
    llvm::StringRef bare = llvm::StringRef(sort).trim('|');
    size_t close = script.find(')', end) + 1;
    if (!bare.starts_with(own)) {
      at = close;
      continue;
    }
    std::string text = cat("(declare-datatypes ((", sort, " 0)) (((only!",
                           points.size(), "))))");
    points.insert(bare.str());
    script.replace(at, close - at, text);
    at += text.size();
  }
  if (points.empty()) {
    // No sort of its own: there is nothing for it to tell apart.
    found.result = z3::unsat;
    return found;
  }
  z3::context ctx;
  z3::params p(ctx);
  p.set("timeout", options.timeoutMs);
  // A one-point model is found, or ruled out, in a few thousand steps or not
  // at all, so the search does not take the consistency check's budget.
  constexpr unsigned kOnePointRlimit = 200000;
  p.set("rlimit", options.rlimit ? std::min(options.rlimit, kOnePointRlimit)
                                 : kOnePointRlimit);
  // Each round of Z3's search for a model adds the values that refute the
  // last one it tried. A function that differs at each value of a u8 takes a
  // round for each, and more budget each time, so the search stops where the
  // theories that have a one-point model were all found.
  constexpr unsigned kOnePointRounds = 4;
  p.set("mbqi.max_iterations", kOnePointRounds);
  z3::solver solver(ctx);
  solver.set(p);
  try {
    solver.from_string(script.c_str());
    unsigned long long before = rlimitCount(solver);
    found.result = solver.check();
    st.cost += rlimitCount(solver) - before;
    if (found.result == z3::unknown)
      found.reason = solver.reason_unknown();
    if (found.result != z3::sat)
      return found;
    // What the model gives each function of the sorts alone.
    z3::model m = solver.get_model();
    unsigned shown = 0;
    for (unsigned i = 0; i < m.size() && shown < 4; ++i) {
      z3::func_decl d = m[i];
      std::string name = d.name().str();
      if (!llvm::StringRef(name).starts_with(own))
        continue;
      z3::expr_vector args(ctx);
      std::string text = name;
      for (unsigned k = 0; k < d.arity(); ++k)
        if (points.count(d.domain(k).name().str())) {
          args.push_back(z3::func_decl(
              ctx, Z3_get_datatype_sort_constructor(ctx, d.domain(k), 0))());
          text += " _";
        }
      if (args.size() != d.arity())
        continue;
      std::string value = scalarText(m.eval(d(args), /*model_completion=*/true),
                                     encodingWidth(module, axiom));
      if (value.empty())
        continue;
      found.shown += cat(shown++ ? ", " : "", text, " = ", value);
    }
  } catch (const z3::exception &e) {
    found.result = z3::unknown;
    found.reason = e.msg();
  }
  return found;
}

// Whether `f` always returns: no `while` without a measure, and no call
// to itself without one, and the same of what it calls, to a small depth.
// What a generic proof assumes of a concept's function holds of a concrete
// one only when it returns (ADR 0043, "Termination").
static bool returns(mlir::ModuleOp module, mlir::func::FuncOp f, int depth = 4) {
  if (!f) return false;
  // A function imported from another module's interface returns: its
  // module proved it does, as every caller of it here assumes (#1141).
  if (f->hasAttr(PiaDialect::getImportAttrName()) && !f->hasAttr("pia.extern"))
    return true;
  if (f.isExternal())
    return f->hasAttr(PiaDialect::getSpecAttrName()) ||
           f->hasAttr(PiaDialect::getAbstractAttrName());
  if (depth == 0) return false;
  bool measured = false;
  for (mlir::Operation &op : f.getBody().front())
    measured |= mlir::isa<contract::DecreasesOp>(op);
  bool ok = true;
  f.walk([&](mlir::Operation *op) {
    if (!ok) return;
    if (auto w = mlir::dyn_cast<mlir::scf::WhileOp>(op)) {
      bool has = false;
      w.walk([&](contract::DecreasesOp) { has = true; });
      ok = has;
    } else if (auto c = mlir::dyn_cast<mlir::func::CallOp>(op)) {
      auto callee = module.lookupSymbol<mlir::func::FuncOp>(c.getCallee());
      if (callee == f) ok = measured;
      else if (!callee->hasAttr(PiaDialect::getSpecAttrName()) &&
               !callee->hasAttr(PiaDialect::getLemmaAttrName()))
        ok = returns(module, callee, depth - 1);
    }
  });
  return ok;
}

// Whether the instance `inst` of `generic` is what its generic proof
// proves: its calls are the proof's, one for one, with each call of a
// concept's function bound to a function that returns, each call of
// another generic at the type parameters made to that generic's instance,
// and every other call to the same function. A call the instance resolves
// differently, such as to a more specific overload at its types, makes it
// a body of its own, proved at its types (ADR 0043, step 2).
// An instance's name as a report shows it: a function parameter's
// stand-in, `type#standin#f#p#type`, is written as the parameter, `p`.
static std::string shownInstance(llvm::StringRef name) {
  std::string out;
  while (!name.empty()) {
    size_t at = name.find("type#standin#");
    if (at == llvm::StringRef::npos)
      break;
    out += name.take_front(at).str();
    name = name.drop_front(at + strlen("type#standin#"));
    size_t end = name.find("#type");
    if (end == llvm::StringRef::npos) {
      out += name.str();
      return out;
    }
    llvm::StringRef param = name.take_front(end);
    out += param.contains('#') ? param.rsplit('#').second.str() : param.str();
    name = name.drop_front(end + strlen("#type"));
  }
  return out + name.str();
}

namespace {
// What dischargedByGeneric looks up for each instance, gathered once:
// lookupSymbol scans the module.
struct GenericFacts {
  llvm::StringMap<mlir::func::FuncOp> functions;
  // The laws and requirement contracts that proofs assume of a concept at
  // stand-ins, by its key, `Ord<t>`: those that call another generic, which
  // may be another function at an instance's types (#1748).
  llvm::StringMap<std::vector<mlir::func::FuncOp>> assumed;
  // The use checks that prove them, by the concept at its types, `Ord<u8>`.
  llvm::StringMap<std::vector<mlir::func::FuncOp>> checks;

  explicit GenericFacts(mlir::ModuleOp module) {
    for (auto f : module.getOps<mlir::func::FuncOp>()) {
      functions[f.getSymName()] = f;
      if (auto key = f->getAttrOfType<mlir::StringAttr>("pia.use_check"))
        checks[key.getValue()].push_back(f);
    }
    for (auto f : module.getOps<mlir::func::FuncOp>()) {
      if (!f->hasAttr("pia.generic_proof"))
        continue;
      bool axiom = f->hasAttr(PiaDialect::getAxiomAttrName());
      if (!axiom && !f->hasAttr("pia.requirement"))
        continue;
      bool callsGeneric = false;
      f.walk([&](mlir::func::CallOp c) {
        auto callee = functions.lookup(c.getCallee());
        callsGeneric |= callee && callee->hasAttr("pia.generic_proof") &&
                        !callee->hasAttr(PiaDialect::getAbstractAttrName()) &&
                        !callee->hasAttr("pia.generic_eq") && callee != f;
      });
      if (!callsGeneric)
        continue;
      // `Ord<t>.less.contract` and `Ord<t>.irreflexive.law`, or the
      // requirement itself, `Freeing<a>.take`.
      llvm::StringRef key = f.getSymName().rsplit('.').first;
      assumed[axiom ? key.rsplit('.').first : key].push_back(f);
    }
  }
};
} // namespace

// The function an instance or a copy at stand-ins was made of, by the name
// of the proof that proves it, or null.
static mlir::StringAttr madeOf(mlir::func::FuncOp f) {
  for (llvm::StringRef name :
       {"pia.instance_of", "pia.proved_by", "pia.stand_in_of"})
    if (auto of = f->getAttrOfType<mlir::StringAttr>(name))
      return of;
  return {};
}

// `key`, a concept at a proof's stand-ins such as `Counted<pile<t>, t>`,
// at the types `to` that an instance has for them.
static std::string atTypesOf(llvm::StringRef key, mlir::ArrayAttr from,
                             mlir::ArrayAttr to) {
  auto inName = [](char c) {
    return llvm::isAlnum(c) || c == '_' || c == '\'' || c == '.' || c == '#';
  };
  std::string out;
  while (!key.empty()) {
    llvm::StringRef word = key.take_while(inName);
    if (word.empty()) {
      out += key.front();
      key = key.drop_front();
      continue;
    }
    key = key.drop_front(word.size());
    for (auto [f, t] : llvm::zip(from.getAsRange<mlir::StringAttr>(),
                                 to.getAsRange<mlir::StringAttr>()))
      if (f.getValue() == word) {
        word = t.getValue();
        break;
      }
    out += word;
  }
  return out;
}

static bool dischargedByGeneric(mlir::ModuleOp module, mlir::func::FuncOp inst,
                                const std::string &generic,
                                const GenericFacts &facts) {
  mlir::func::FuncOp proof =
      facts.functions.lookup(cat("definition of ", generic));
  if (!proof)
    return false;
  // A store that moves a linear element into or out of its slot has a
  // goal on the slot's state at the instance that the proof, over a stand-
  // in that may be copied, never had (#1333): the instance is proved. A
  // proof that tests `moved` kept the stand-ins' slots, as many marks as
  // a linear instance's. An element that owns slices is also checked to
  // own nothing where it is stored, by their lengths, which a stand-in
  // has none of: an instance with more such stores than its proof is
  // proved on its own; one the proof already had, as a box, it proved.
  // A slice store of a whole element whose first store keeps the slot's
  // state is proved to own nothing from that state (#1141), which the
  // proof's stand-in checked: only the others count.
  auto keptBySibling = [](StoreOp slice) {
    auto sibling = [&](Operation *o) {
      auto s = mlir::dyn_cast<StoreOp>(o);
      return s && !mlir::isa<SliceType>(s.getValue().getType()) &&
             s->hasAttr("pia.fills") &&
             !s->hasAttr(PiaDialect::getBoundsSharedAttrName()) &&
             s.getIndex() == slice.getIndex() && s->getLoc() == slice->getLoc();
    };
    for (Operation *o = slice->getPrevNode();
         o && mlir::isa<StoreOp>(o) && o->getLoc() == slice->getLoc();
         o = o->getPrevNode())
      if (sibling(o))
        return true;
    for (Operation *o = slice->getNextNode();
         o && mlir::isa<StoreOp>(o) && o->getLoc() == slice->getLoc();
         o = o->getNextNode())
      if (sibling(o))
        return true;
    return false;
  };
  auto slotMoves = [&](mlir::func::FuncOp f, bool slices) {
    unsigned n = 0;
    f.walk([&](StoreOp s) {
      // Only an element's first store keeps its slot's state, and has
      // the goal; its other fields' stores share it.
      if (!mlir::isa<SliceType>(s.getValue().getType()))
        n += !slices && !s->hasAttr(PiaDialect::getBoundsSharedAttrName()) &&
             (s->hasAttr("pia.moved_out") || s->hasAttr("pia.fills"));
      else
        n += slices && s->hasAttr("pia.fills") && !keptBySibling(s);
    });
    return n;
  };
  if (slotMoves(inst, true) > slotMoves(proof, true) ||
      slotMoves(inst, false) > slotMoves(proof, false))
    return false;
  // The invariants of another module's statics, which IRGen adds to an
  // instance that reaches them, are kept by that module's functions, which
  // alone write them; the generic's proof has none of their calls.
  llvm::SmallVector<std::tuple<llvm::StringRef, unsigned, unsigned>> spans;
  if (auto lines = inst->getAttrOfType<mlir::ArrayAttr>("pia.static_spans"))
    for (auto a : lines.getAsRange<mlir::StringAttr>()) {
      auto [rest, hi] = a.getValue().rsplit(':');
      auto [file, lo] = rest.rsplit(':');
      unsigned l = 0, h = 0;
      if (!lo.getAsInteger(10, l) && !hi.getAsInteger(10, h))
        spans.emplace_back(file, l, h);
    }
  auto inSpan = [&](mlir::Location l) {
    bool hit = false;
    l->walk([&](mlir::Location sub) {
      if (auto f = mlir::dyn_cast<mlir::FileLineColLoc>(sub))
        for (auto &[file, lo, hi] : spans)
          if (f.getFilename() == file && f.getLine() >= lo && f.getLine() <= hi)
            hit = true;
      return mlir::WalkResult::advance();
    });
    return hit;
  };
  // The statics `f` takes, by name, at the instance's types.
  auto staticsAt = [&](mlir::func::FuncOp f) {
    std::set<std::string> out;
    auto taken = f->getAttrOfType<mlir::ArrayAttr>("pia.statics");
    if (!taken)
      return out;
    auto from = proof->getAttrOfType<mlir::ArrayAttr>("pia.type_args");
    auto to = inst->getAttrOfType<mlir::ArrayAttr>("pia.type_args");
    for (auto key : taken.getAsRange<mlir::StringAttr>())
      out.insert(from && to ? atTypesOf(key.getValue(), from, to)
                            : key.getValue().str());
    return out;
  };
  // The proof takes `count u8` and `count t` as two statics, which they are
  // not at an instance where `t` is `u8` (#1895).
  const std::set<std::string> held = staticsAt(proof);
  if (!held.empty()) {
    auto own = inst->getAttrOfType<mlir::ArrayAttr>("pia.statics");
    if (held.size() !=
        proof->getAttrOfType<mlir::ArrayAttr>("pia.statics").size())
      return false;
    for (const std::string &key : held)
      if (!own || !llvm::is_contained(own.getAsRange<mlir::StringAttr>(), key))
        return false;
  }
  // Whether the instance's callee `a` takes a static that the proof holds
  // and does not give its own callee `b`, whose call it took to leave the
  // static alone: a function that a concept requires may use any (#1894).
  // So may it one that it changes in another module, or in code that comes
  // back (#1840).
  auto mayReenter = [](mlir::func::FuncOp f) {
    return f->hasAttr("pia.may_reenter") || f->hasAttr("pia.reenters");
  };
  auto mayChange = [](mlir::func::FuncOp f) {
    std::set<std::string> out;
    for (const char *name : {"pia.may_change", "pia.changes"})
      if (auto families = f->getAttrOfType<mlir::ArrayAttr>(name))
        for (auto family : families.getAsRange<mlir::StringAttr>())
          out.insert(family.str());
    return out;
  };
  auto takesHeld = [&](mlir::func::FuncOp a, mlir::func::FuncOp b) {
    if (held.empty() || mayReenter(b))
      return false;
    if (mayReenter(a))
      return true;
    const std::set<std::string> changed = mayChange(a), known = mayChange(b);
    for (const std::string &key : held) {
      const std::string family = key.substr(0, key.find('<'));
      if (changed.count(family) && !known.count(family))
        return true;
    }
    auto taken = a->getAttrOfType<mlir::ArrayAttr>("pia.statics");
    if (!taken)
      return false;
    const std::set<std::string> given = staticsAt(b);
    return llvm::any_of(
        taken.getAsRange<mlir::StringAttr>(), [&](mlir::StringAttr key) {
          return held.count(key.str()) && !given.count(key.str());
        });
  };
  // Whether the calls of `inst`, or only those in its contract, are those
  // of `proof`. A callee both make at their own types, `tot<pile<u8>>` for
  // `tot<pile<t>>`, is taken on its contract, so the contract must mean the
  // same there too: one that calls `count` would otherwise speak of the
  // generic `count` in the proof and of a more specific one at the instance
  // (#1724). A spec function is unfolded, so all its calls count.
  std::set<std::pair<Operation *, Operation *>> seen;
  std::function<bool(mlir::func::FuncOp, mlir::func::FuncOp, bool)> sameCalls;
  auto sameContract = [&](mlir::func::FuncOp a, mlir::func::FuncOp b) {
    if (a.isExternal() || b.isExternal() ||
        !seen.insert({a.getOperation(), b.getOperation()}).second)
      return true;
    return sameCalls(a, b, !a->hasAttr(PiaDialect::getSpecAttrName()));
  };
  // The calls of `f` to match, or only those in its contract.
  auto callsOf = [&](mlir::func::FuncOp f, bool contract) {
    llvm::SmallVector<mlir::func::CallOp> calls;
    f.walk([&](mlir::func::CallOp c) {
      // A callee's cost bound is read through calls of its contract, which
      // may differ at the instance (a concrete requirement with a constant
      // bound), and which the concept's use check proved within the
      // requirement's bound the proof reads (#1246).
      // A requirement's precondition, which the proof states at each call
      // because the requirement's uninterpreted function cannot (ADR 0044),
      // is checked at the instance by its concrete callee instead, on a
      // contract the use check proved weaker.
      if (c->hasAttr("pia.cost_bound") || c->hasAttr("pia.requirement_pre") ||
          (contract && !c->hasAttr("pia.in_contract")))
        return;
      if (!spans.empty() && inSpan(c.getLoc()))
        return;
      // Where the proof has `=` on a stand-in, the instance at a record
      // calls the record's derived equality, which is the same relation.
      // `size_of t` over sorts is a call of `pia.size_of<t>`, at the
      // instance a constant (#1513).
      mlir::func::FuncOp callee = facts.functions.lookup(c.getCallee());
      if (!callee || (!callee->hasAttr("pia.structural_eq") &&
                      !callee->hasAttr("pia.generic_eq") &&
                      !callee->hasAttr("pia.generic_size")))
        calls.push_back(c);
    });
    return calls;
  };
  // The cost piac inferred for each callee with no clause on a counter: an
  // instance's callee may reach a costlier function than the proof's did,
  // and the proof's bound holds only of what it added up (#1749).
  auto inferredCosts = [](mlir::func::FuncOp f) {
    std::map<std::pair<llvm::StringRef, llvm::StringRef>, llvm::APInt> costs;
    f.walk([&](ConstantOp c) {
      if (auto of = c->getAttrOfType<mlir::ArrayAttr>("pia.inferred_cost"))
        costs.try_emplace({mlir::cast<mlir::StringAttr>(of[0]).getValue(),
                           mlir::cast<mlir::StringAttr>(of[1]).getValue()},
                          c.getValue());
    });
    return costs;
  };
  auto myCosts = inferredCosts(inst), proofCosts = inferredCosts(proof);
  auto costsNoMore = [&](mlir::func::FuncOp a, mlir::func::FuncOp b) {
    for (auto &[of, cost] : myCosts)
      if (of.first == a.getSymName()) {
        auto theirs = proofCosts.find({b.getSymName(), of.second});
        if (theirs == proofCosts.end() || cost.ugt(theirs->second))
          return false;
      }
    return true;
  };
  sameCalls = [&](mlir::func::FuncOp inst, mlir::func::FuncOp proof,
                  bool contract) {
    auto mine = callsOf(inst, contract), theirs = callsOf(proof, contract);
    if (mine.size() != theirs.size())
      return false;
    for (auto [mineCall, theirCall] : llvm::zip(mine, theirs)) {
      mlir::func::FuncOp a = facts.functions.lookup(mineCall.getCallee());
      mlir::func::FuncOp b = facts.functions.lookup(theirCall.getCallee());
      if (!a || !b || takesHeld(a, b))
        return false;
      if (b->hasAttr("pia.generic_proof") &&
          b->hasAttr(PiaDialect::getAbstractAttrName())) {
        if (!returns(module, a))
          return false;
        continue;
      }
      // A requirement that writes or returns a record, which the proof calls
      // on its contract (#770): the instance calls the function that meets
      // it, whose contract the use check proved implies the requirement's,
      // and which, like any callee, its own proof showed returns.
      if (b->hasAttr("pia.generic_proof") && b->hasAttr("pia.requirement"))
        continue;
      if (b->hasAttr("pia.generic_proof")) {
        // A higher-order function the proof calls at its stand-ins, proved by
        // that function's own proof: the instance's call must be an instance
        // of the same proof. So must one of another generic.
        auto by = b->getAttrOfType<mlir::StringAttr>("pia.proved_by");
        std::string base =
            by ? by.getValue().str() : b.getSymName().split('<').first.str();
        mlir::StringAttr of = madeOf(a);
        // A spec function over function values, such as a law, made at the
        // proof's abstract function and at the instance's argument: the
        // same definition of each argument (ADR 0044, step 6).
        bool overFunction = !by && a->hasAttr(PiaDialect::getSpecAttrName()) &&
                            b->hasAttr(PiaDialect::getSpecAttrName()) &&
                            a.getSymName().split('[').first ==
                                b.getSymName().split('[').first &&
                            b.getSymName().contains('[');
        if ((!overFunction && (!of || of.getValue() != base)) ||
            !sameContract(a, b) || !costsNoMore(a, b))
          return false;
        continue;
      }
      if (a.getSymName() != b.getSymName())
        return false;
    }
    return true;
  };
  // Whether what the proof assumed of its concepts is what their use checks
  // prove at the instance's types. A requirement's `ensures result = helper
  // x` is, unless `helper` is another function there (#1748).
  auto sameAssumptions = [&]() {
    auto concepts = proof->getAttrOfType<mlir::ArrayAttr>("pia.concepts");
    if (!concepts || facts.assumed.empty())
      return true;
    auto from = proof->getAttrOfType<mlir::ArrayAttr>("pia.type_args");
    auto to = inst->getAttrOfType<mlir::ArrayAttr>("pia.type_args");
    for (auto c : concepts.getAsRange<mlir::StringAttr>()) {
      auto assumed = facts.assumed.find(c.getValue());
      if (assumed == facts.assumed.end())
        continue;
      if (!from || !to || from.size() != to.size())
        return false;
      std::string key = atTypesOf(c.getValue(), from, to);
      if (key == c.getValue())
        continue;
      for (mlir::func::FuncOp fact : assumed->second) {
        llvm::StringRef name = fact.getSymName().drop_front(c.size() + 1);
        // At another proof's stand-ins, the concept may be promised too.
        mlir::func::FuncOp check =
            facts.functions.lookup(cat(key, ".", name.str()));
        bool law = name.consume_back(".law");
        name.consume_back(".contract");
        auto checks = facts.checks.find(key);
        if (!check && checks != facts.checks.end())
          for (mlir::func::FuncOp f : checks->second) {
            // `Ord<u8>.irreflexive`, or `Ord<u8>.M.less(u8).contract` for the
            // function that meets `less`.
            llvm::StringRef proves = f.getSymName();
            if (!proves.consume_front(key) || !proves.consume_front("."))
              continue;
            if (proves.consume_back(".contract") == law)
              continue;
            if (!law) {
              proves = proves.take_until(
                  [](char c) { return llvm::StringRef("<(#[").contains(c); });
              if (proves.contains('.'))
                proves = proves.rsplit('.').second;
            }
            if (proves != name)
              continue;
            if (check)
              return false;
            check = f;
          }
        if (!check || !sameCalls(check, fact, /*contract=*/true))
          return false;
      }
    }
    return true;
  };
  return sameCalls(inst, proof, /*contract=*/false) && sameAssumptions();
}

// Marks each function in a cycle of two or more functions that call each
// other with `pia.recursive_group`, one number per cycle (a strongly
// connected component of the call graph). A call is taken on its callee's
// contract, and a cycle of calls that each assume the next one's contract
// proves anything, `ensures false` included, unless something shows the
// cycle ends; so a call within a group is a termination goal. Calls
// in contracts count, since a lemma or a contract may run the cycle.
// Imported functions are only contracts here, and imports form a DAG, so
// a cycle never leaves the module.
static void markRecursiveGroups(mlir::ModuleOp module) {
  llvm::SmallVector<mlir::func::FuncOp> fns;
  llvm::DenseMap<Operation *, unsigned> index;
  for (auto fn : module.getOps<mlir::func::FuncOp>()) {
    fn->removeAttr("pia.recursive_group");
    if (fn.isExternal() || fn->hasAttr(PiaDialect::getImportAttrName()))
      continue;
    index[fn.getOperation()] = fns.size();
    fns.push_back(fn);
  }
  std::vector<llvm::SmallVector<unsigned>> edges(fns.size());
  llvm::DenseMap<mlir::StringAttr, Operation *> byName;
  for (auto fn : fns)
    byName[fn.getSymNameAttr()] = fn.getOperation();
  for (unsigned i = 0; i < fns.size(); ++i)
    fns[i].walk([&](Operation *op) {
      mlir::StringAttr callee;
      if (auto c = mlir::dyn_cast<mlir::func::CallOp>(op))
        callee = c.getCalleeAttr().getAttr();
      // A generator's steps run its body, whose proof they rest on.
      else if (auto g = mlir::dyn_cast<GeneratorOp>(op))
        callee = g.getBodyAttr();
      auto hit = byName.find(callee);
      if (callee && hit != byName.end())
        edges[i].push_back(index[hit->second]);
    });
  // Tarjan's algorithm, iterative so a long chain of calls cannot exhaust
  // the stack.
  constexpr unsigned unseen = ~0u;
  std::vector<unsigned> order(fns.size(), unseen), low(fns.size(), 0);
  std::vector<bool> onStack(fns.size(), false);
  std::vector<unsigned> stack;
  unsigned next = 0;
  int64_t group = 0;
  OpBuilder b(module.getContext());
  for (unsigned root = 0; root < fns.size(); ++root) {
    if (order[root] != unseen)
      continue;
    std::vector<std::pair<unsigned, unsigned>> work{{root, 0}};
    order[root] = low[root] = next++;
    stack.push_back(root);
    onStack[root] = true;
    while (!work.empty()) {
      unsigned v = work.back().first;
      if (work.back().second < edges[v].size()) {
        unsigned w = edges[v][work.back().second++];
        if (order[w] == unseen) {
          order[w] = low[w] = next++;
          stack.push_back(w);
          onStack[w] = true;
          work.emplace_back(w, 0);
        } else if (onStack[w]) {
          low[v] = std::min(low[v], order[w]);
        }
        continue;
      }
      unsigned done = v;
      work.pop_back();
      if (!work.empty())
        low[work.back().first] = std::min(low[work.back().first], low[done]);
      if (low[done] != order[done])
        continue;
      llvm::SmallVector<unsigned> members;
      unsigned w;
      do {
        w = stack.back();
        stack.pop_back();
        onStack[w] = false;
        members.push_back(w);
      } while (w != done);
      // A function that only calls itself is direct recursion, which
      // stepCall already checks.
      if (members.size() < 2)
        continue;
      for (unsigned m : members)
        fns[m]->setAttr("pia.recursive_group", b.getI64IntegerAttr(group));
      ++group;
    }
  }
}

// The SHA-256 of the module as the verifier is given it, locations
// included: a manifest's name (ADR 0115, decision 8, C1). It covers the
// source and every interface and constant the front end read, as far as
// they reach the goals.
std::string moduleHash(mlir::ModuleOp module) {
  std::string text;
  llvm::raw_string_ostream os(text);
  module->print(os, mlir::OpPrintingFlags()
                        .enableDebugInfo(/*enable=*/true, /*prettyForm=*/false)
                        .printGenericOpForm());
  return solve::sha256(text);
}

// Everything besides the module that decides which goals are listed and
// what each goal file holds, so that a manifest is read only by a run that
// lists the same goals as the run that wrote it.
std::string manifestOptions(const Options &options,
                            const solve::Options &solving) {
  return cat(solve::optionsText(solving), "probe-arms ",
             unsigned(options.probeArms), "\nnarrow-trust ",
             unsigned(options.narrowTrust), "\npresburger ",
             unsigned(options.presburger), "\n");
}

// A goal's key in its module's manifest. Its function, index and width
// name it; its kind, place and claim make a mismatch impossible to miss.
std::string manifestKey(mlir::func::FuncOp fn, size_t goal, unsigned width,
                        const Outcome &out) {
  return cat(fn.getSymName().str(), "\t", goal, "\t", width, "\t",
             contract::stringifyObligationKind(out.kind).str(), "\t", out.where,
             "\t", out.claim);
}

// Writes `text` to `path` through a unique file renamed into place.
bool writeAtomically(const std::string &path, llvm::StringRef text) {
  llvm::SmallString<256> tmp;
  int fd;
  if (llvm::sys::fs::createUniqueFile(path + ".%%%%%%%%.tmp", fd, tmp))
    return false;
  {
    llvm::raw_fd_ostream os(fd, /*shouldClose=*/true);
    os << text;
  }
  if (!llvm::sys::fs::rename(tmp, path))
    return true;
  llvm::sys::fs::remove(tmp);
  return false;
}

// The module's manifest in `options.manifestsDir`, if it may be trusted:
// sealed by a builder key piac trusts, written by this piac for this
// solver with these options (ADR 0115, decision 8).
std::optional<solve::Manifest> trustedManifest(const std::string &name,
                                               const Options &options,
                                               const solve::Options &solving) {
  if (options.manifestsDir.empty() || options.proofsDir.empty() ||
      options.trustedKeys.empty() || options.compilerHash.empty())
    return std::nullopt;
  llvm::SmallString<256> path(options.manifestsDir);
  llvm::sys::path::append(path, cat(name, ".manifest"));
  auto buf = llvm::MemoryBuffer::getFile(path, /*IsText=*/false,
                                         /*RequiresNullTerminator=*/false);
  if (!buf)
    return std::nullopt;
  llvm::StringRef bytes = (*buf)->getBuffer();
  std::optional<std::string_view> text = sign::unseal(
      solve::kManifestKind, std::string_view(bytes.data(), bytes.size()),
      options.trustedKeys);
  if (!text)
    return std::nullopt;
  std::optional<solve::Manifest> m =
      solve::readManifest(llvm::StringRef(text->data(), text->size()));
  if (!m || m->compiler != options.compilerHash ||
      m->solver != solving.signature ||
      m->options != manifestOptions(options, solving))
    return std::nullopt;
  return m;
}

// Whether a function raises no goal of its own here: another function's
// proof, another module's, or nothing but trust stands behind it.
static llvm::StringRef elsewhereMark(mlir::func::FuncOp fn) {
  // A declaration has no code.
  if (fn.isExternal())
    return "declaration";
  for (llvm::StringRef mark : {
           // An imported function is proved by its own module (ADR 0039).
           llvm::StringRef(PiaDialect::getImportAttrName()),
           // A foreign function's contract is trusted, not proved (#55). So
           // is a mutable function reference's proxy: every function the
           // reference can hold was checked against the proxy's contract
           // where it was bound (ADR 0071).
           llvm::StringRef("pia.extern"),
           llvm::StringRef("pia.proxy"),
           // A spec function from another module's interface is proved there.
           llvm::StringRef("pia.spec_from"),
           // A witness copy only explains another function's failures.
           llvm::StringRef("pia.witness_of"),
           // A specialisation at a proof's stand-ins of a function proved
           // once is proved by that proof (settleGenerics).
           llvm::StringRef("pia.proved_by"),
           // An imported generic's proof was made by its module (ADR 0043).
           llvm::StringRef("pia.generic_imported"),
           // A law or requirement contract of an imported concept, at a type
           // of its module, was proved by that module (ADR 0039, step 6).
           llvm::StringRef("pia.certified"),
           // A named cost's definition is its function's bound, which that
           // function's proof checks where it is written (ADR 0128, rung A).
           llvm::StringRef("pia.cost_name"),
       })
    if (fn->hasAttr(mark))
      return mark;
  return {};
}

static bool provedElsewhere(mlir::func::FuncOp fn) {
  return !elsewhereMark(fn).empty();
}

// The module as its core file holds it, with its goals' outcomes. `dropped`
// says which shared proofs did not hold, so that their goals were dropped.
// Whether a call of `fn` has a precondition to meet or a postcondition to
// assume.
static bool statesContract(mlir::func::FuncOp fn) {
  return fn
      .walk([](Operation *op) {
        return mlir::isa<contract::RequiresOp, contract::EnsuresOp>(op)
                   ? mlir::WalkResult::interrupt()
                   : mlir::WalkResult::advance();
      })
      .wasInterrupted();
}

static std::vector<core::Function>
coreOf(mlir::ModuleOp module, llvm::ArrayRef<Outcome> outcomes,
       llvm::ArrayRef<Operation *> opOf,
       llvm::function_ref<bool(mlir::func::FuncOp)> dropped, CoreTerms &terms,
       const ModuleScan &scan) {
  llvm::DenseMap<Operation *, llvm::SmallVector<size_t, 2>> outcomesOf;
  for (auto [i, op] : llvm::enumerate(opOf))
    outcomesOf[op].push_back(i);
  auto text = [](mlir::func::FuncOp fn, llvm::StringRef name) {
    auto a = fn->getAttrOfType<mlir::StringAttr>(name);
    return a ? a.getValue().str() : std::string();
  };
  std::vector<core::Function> out;
  for (auto fn : module.getOps<mlir::func::FuncOp>()) {
    core::Function f;
    f.name = fn.getSymName().str();
    llvm::StringRef mark = elsewhereMark(fn);
    if (mark == "pia.proved_by") {
      f.settled = core::Settled::Copy;
      f.why = cat("definition of ", text(fn, "pia.proved_by"));
    } else if (!mark.empty()) {
      f.settled = core::Settled::Elsewhere;
      f.why = mark.str();
    } else if (fn->hasAttr("pia.lean")) {
      f.settled = core::Settled::Lean;
      f.why = text(fn, "pia.lean");
    } else if (fn->hasAttr(PiaDialect::getAxiomAttrName())) {
      f.settled = core::Settled::Axiom;
      f.why = theoryOf(fn);
    } else if (fn->hasAttr("pia.applies") || fn->hasAttr("pia.carrier") ||
               fn->hasAttr("pia.searched")) {
      // One question about an axiom, a model or a theory, not a function's
      // proof (ADR 0102).
      f.settled = core::Settled::Elsewhere;
      f.why = fn->hasAttr("pia.applies")   ? "pia.applies"
              : fn->hasAttr("pia.carrier") ? "pia.carrier"
                                           : "pia.searched";
    } else if (dropped(fn)) {
      f.settled = core::Settled::Dropped;
      f.why = text(fn, "pia.generic_proof");
    } else if (fn->hasAttr("pia.instance_of") &&
               llvm::any_of(outcomesOf.lookup(fn), [&](size_t i) {
                 return outcomes[i].method == "generic";
               })) {
      f.settled = core::Settled::Instance;
      f.why = cat("definition of ", text(fn, "pia.instance_of"));
    }
    const llvm::DenseMap<Operation *, uint32_t> indexOf = coreIndex(fn);
    fn.walk<mlir::WalkOrder::PreOrder>([&](Operation *op) {
      if (op == fn)
        return;
      core::Op o;
      o.name = op->getName().getStringRef().str();
      if (op->getParentOp() != fn)
        o.parent = indexOf.at(op->getParentOp()) + 1;
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
        o.callee = call.getCallee().str();
      for (size_t i : outcomesOf.lookup(op))
        o.goals.push_back({static_cast<uint32_t>(outcomes[i].kind),
                           static_cast<uint32_t>(outcomes[i].status),
                           outcomes[i].claim,
                           // Of the query that gave the outcome.
                           terms.goals[{i, outcomes[i].fallback}]});
      f.ops.push_back(std::move(o));
    });
    if (auto t = terms.functions.find(fn); t != terms.functions.end())
      f.terms = std::move(t->second);
    core::arrange(f);
    out.push_back(std::move(f));
  }
  // The contracts the calls read, at each width a caller was encoded at.
  mlir::SymbolTable symbols(module);
  std::set<std::pair<std::string, unsigned>> called;
  for (const auto &[name, width] : terms.widths)
    if (auto fn = symbols.lookup<mlir::func::FuncOp>(name))
      fn.walk([&, w = width](mlir::func::CallOp c) {
        called.insert({c.getCallee().str(), w});
      });
  // A specification's calls unfold to the calls of their bodies.
  auto meant = called;
  std::vector<std::pair<std::string, unsigned>> work(called.begin(),
                                                     called.end());
  while (!work.empty()) {
    auto [name, width] = std::move(work.back());
    work.pop_back();
    if (auto fn = symbols.lookup<mlir::func::FuncOp>(name))
      fn.walk([&, w = width](mlir::func::CallOp c) {
        if (meant.insert({c.getCallee().str(), w}).second)
          work.emplace_back(c.getCallee().str(), w);
      });
  }
  for (const auto &key : meant) {
    const std::string &name = key.first;
    const unsigned width = key.second;
    auto fn = symbols.lookup<mlir::func::FuncOp>(name);
    if (!fn || fn.isExternal())
      continue;
    auto add = [&](core::Settled settled, llvm::StringRef what) {
      core::Function f;
      f.name = cat(what, name, " ", width);
      f.settled = settled;
      f.why = name;
      f.contract = contractTerms(module, scan, fn, width, f.terms,
                                 settled == core::Settled::Meaning)
                       .facts;
      if (f.contract == 0 && settled == core::Settled::Meaning)
        return;
      core::arrange(f);
      out.push_back(std::move(f));
    };
    if (called.count(key) != 0 && statesContract(fn))
      add(core::Settled::Contract, "contract ");
    add(core::Settled::Meaning, "meaning ");
  }
  return out;
}

std::optional<CallRequires> callRequires(mlir::ModuleOp module,
                                         mlir::func::FuncOp fn) {
  module.getContext()->loadDialect<mlir::smt::SMTDialect>();
  const ModuleScan scan(module);
  const unsigned width = encodingWidth(module, fn);
  std::vector<Goal> goals;
  buildQuery(module, scan, fn, width, -1, goals);
  // The intervals know what they prove, so only the rest is worth asking. A
  // spec function that the property's ensures calls has a requires too, which
  // says nothing of the rows.
  auto hard = llvm::find_if(goals, [](const Goal &g) {
    return g.kind == ObligationKind::requires_ && !g.skipped &&
           !g.byIntervals && mlir::isa<mlir::func::CallOp>(g.op) &&
           !g.op->hasAttr("pia.in_contract");
  });
  if (hard == goals.end())
    return std::nullopt;
  std::vector<Goal> unused;
  Query q = buildQuery(module, scan, fn, width,
                       static_cast<int>(hard - goals.begin()), unused,
                       /*allAxioms=*/false, /*vacuity=*/true);
  if (q.smtlib.empty() || !q.reached)
    return std::nullopt;
  q.params.resize(fn.getNumArguments());
  return CallRequires{scriptOf(q.smtlib), width, std::move(q.params)};
}

std::vector<Outcome> verifyModule(mlir::ModuleOp module,
                                  const Options &options, Stats *stats) {
  auto start = std::chrono::steady_clock::now();
  Stats st;
  // ADR 0115, decision 8: the manifest this run writes or reads, named by
  // the module it lists.
  const solve::Options solvingOptions = solveOptions(options);
  bool writeManifest =
      !options.goalsDir.empty() && !options.compilerHash.empty();
  std::string manifestName;
  if (writeManifest || !options.manifestsDir.empty())
    manifestName = moduleHash(module);
  std::optional<solve::Manifest> given =
      trustedManifest(manifestName, options, solvingOptions);
  solve::Manifest written;
  // The goals written to the manifest, by their outcomes, whose goal files
  // are named once they are written (writeGoalFile).
  std::vector<std::pair<size_t, std::string>> manifestGoals;
  if (writeManifest) {
    written.compiler = options.compilerHash;
    written.solver = solvingOptions.signature;
    written.options = manifestOptions(options, solvingOptions);
  }
  module.getContext()->loadDialect<mlir::smt::SMTDialect>();
  // The encoding has no records: each record value becomes its fields.
  (void)transforms::scalarizeRecords(module);
  markRecursiveGroups(module);
  // Every function's encoding width looks up the functions it reaches;
  // the verifier adds and erases none, so one index serves them all.
  mlir::SymbolTable symbols(module);
  // What every goal's encoding reads of the whole module, found once: the
  // verifier changes no call and adds no function until probeAccesses.
  const ModuleScan scan(module);
  // Goals are listed on this thread, function by function; their queries
  // are encoded and solved on --jobs threads (encodeJobs, solveAll).
  std::vector<Outcome> outcomes;
  std::vector<Operation *> opOf;  // the op that raised each outcome
  llvm::DenseSet<Operation *> partial;  // ops with an unselected goal
  // Functions --verify-only cannot select a goal of, so their goals were
  // never built (#1423).
  llvm::DenseSet<Operation *> unbuilt;
  std::vector<Job> jobs;
  // The SMT goals, for the vacuity check: outcome, function, goal, width.
  struct Proof {
    size_t outcome;
    mlir::func::FuncOp fn;
    size_t goal;
    unsigned width;
    // The goal's query with its premises labelled, kept for narrowing the
    // trusted class (#758), so that it is not encoded again.
    std::shared_ptr<const Query> tracked = nullptr;
  };
  std::vector<Proof> proofs;
  std::vector<Probe> probes;
  // Each function's goal ops, by their index in its walk (#758).
  std::map<Operation *, std::vector<Operation *>> goalOps;
  if (options.probeArms)
    module->setAttr(kProbeArms, mlir::UnitAttr::get(module.getContext()));
  // Each function's witness copy in a model (ADR 0036), and its goals.
  std::map<std::string, mlir::func::FuncOp> witnessOf;
  for (auto fn : module.getOps<mlir::func::FuncOp>())
    if (auto w = fn->getAttrOfType<mlir::StringAttr>("pia.witness_of"))
      witnessOf[w.getValue().str()] = fn;
  std::map<Operation *, std::vector<Goal>> witnessGoals;
  // The SMT goals listed but not yet encoded, each with its job.
  std::vector<PendingJob> pending;
  CoreTerms coreTermsOf;
  CoreTerms *coreTerms = options.coreFile.empty() ? nullptr : &coreTermsOf;
  // A spec function's SMT goals, asked again with its guards if one under a
  // guard fails (#973; Encoder::guards_).
  struct SpecGoal {
    size_t outcome;
    mlir::func::FuncOp fn;
    size_t goal;
    unsigned width;
    bool guarded;
  };
  std::vector<SpecGoal> specGoals;
  // Encodes the pending goals' queries in parallel, then, in the order
  // they were listed, does what the encoding used to do inline: the
  // outcomes' axioms and premises, --dump-smt and the vacuity list. So
  // the output is the same whatever the number of threads.
  // The proof of a goal that the trusted manifest names and a trusted
  // verdict proves, if there is one. A goal the manifest does not list,
  // or lists with a fallback query but no fallback axioms, is encoded.
  auto signedProof = [&](mlir::func::FuncOp fn, size_t goal, unsigned width,
                         const Outcome &out) -> std::optional<solve::Verdict> {
    if (!given)
      return std::nullopt;
    auto e = given->goals.find(manifestKey(fn, goal, width, out));
    if (e == given->goals.end())
      return std::nullopt;
    std::optional<solve::Verdict> v =
        solve::trustedVerdict(options.proofsDir, e->second.goal,
                              solvingOptions.signature, options.trustedKeys);
    if (!v || !v->proved || (v->fallback && !e->second.fallbackAxioms))
      return std::nullopt;
    return v;
  };
  // The goals' keys, by which the proof cache answers a goal before it is
  // encoded (#1086). --emit=goals wants every query, and --dump-smt and
  // --presburger-check read it, so they encode as before. A session's cache
  // in memory, used instead of the directory, is keyed by queries alone.
  std::optional<GoalKeys> keys;
  if (!options.cacheDir.empty() && !options.proofMemory &&
      options.goalsDir.empty() && !options.dumpSmt &&
      !options.presburgerCheck && !programId().empty())
    keys.emplace(
        module, manifestOptions(options, solvingOptions), scan.floatReals,
        [&](mlir::func::FuncOp f) { return scan.runsOnDevice(f); },
        [&](size_t n, llvm::function_ref<void(size_t)> work) {
          onThreads(module, options, n, work);
        });
  // What the manifest records of each encoded goal: what the report reads
  // from its queries. Its goal file is named once it is written.
  std::map<size_t, solve::Manifest::Entry> manifestEntries;
  auto encodePending = [&]() {
    if (pending.empty())
      return;
    encodeJobs(module, scan, pending, jobs, options, coreTerms);
    for (const PendingJob &p : pending) {
      Job &job = jobs[p.job];
      Outcome &out = outcomes[job.outcome];
      if (options.dumpSmt && !job.query.smtlib.empty())
        llvm::errs() << "; " << out.where << ": " << out.claim << "\n"
                     << withStrategy(job.query.smtlib, job.strategy) << "\n";
      out.axioms = job.query.axioms;
      out.shape = job.query.shape;
      // Everything the query was given that a proof may have used,
      // whatever its unsat core says: an earlier goal of the function,
      // assumed untracked, can stand in for any of them (ADR 0098).
      out.premises = job.query.assumes;
      for (const std::string &c : job.query.contracts)
        out.premises.push_back(cat("contract ", c));
      if (writeManifest) {
        solve::Manifest::Entry &e = manifestEntries[job.outcome];
        e.axioms = out.axioms;
        e.premises = out.premises;
        if (job.fallback)
          e.fallbackAxioms = job.fallback->axioms;
      }
      if (options.dumpSmt && job.witness)
        llvm::errs() << "; " << out.where << ": " << out.claim
                     << " (in the model '" << job.witnessModel << "')\n"
                     << withStrategy(job.witness->smtlib, job.strategy) << "\n";
      if (options.dumpSmt && job.fallback && !job.fallback->smtlib.empty())
        llvm::errs() << "; " << out.where << ": " << out.claim
                     << " (fallback, every axiom)\n"
                     << withStrategy(job.fallback->smtlib, job.strategy)
                     << "\n";
      if (options.checkVacuity || options.narrowTrust) {
        std::shared_ptr<const Query> kept;
        if (p.trackPremises) {
          // Only what a tracked solve reads.
          auto t = std::make_shared<Query>();
          t->smtlib = job.query.smtlib;
          t->reached = job.query.reached;
          t->genericProof = job.query.genericProof;
          t->axiomAsserts = job.query.axiomAsserts;
          t->premiseAsserts = job.query.premiseAsserts;
          t->asserts = job.query.asserts;
          t->plain = job.query.plain;
          t->untrackedContracts = job.query.untrackedContracts;
          kept = std::move(t);
        }
        proofs.push_back({job.outcome, p.fn, p.goal, p.width, std::move(kept)});
      }
      releaseText(job);
    }
    pending.clear();
  };
  // Theories whose axioms contradict each other, reported as such: that
  // one of the axioms cannot apply then says nothing more.
  std::set<std::string> contradictory;
  // A trusted theory, one with axioms and no model, is checked for
  // consistency once (ADR 0036): are its axioms satisfiable?
  if (options.only.empty()) {
    std::map<std::string, mlir::func::FuncOp> trusted;
    for (auto fn : module.getOps<mlir::func::FuncOp>())
      if (fn->hasAttr(PiaDialect::getAxiomAttrName()) &&
          !fn->hasAttr("pia.modelled") && !theoryOf(fn).empty() &&
          // A requirement's contract in a generic's proof is proved at
          // every type that meets the concept, not trusted (ADR 0043).
          !fn->hasAttr("pia.generic_proof"))
        trusted.emplace(theoryOf(fn), fn);
    for (auto &[theory, first] : trusted) {
      TheoryCheck c;
      c.theory = theory;
      c.where = formatLoc(first.getLoc());
      Query q = buildTheoryQuery(module, scan, first, theory);
      std::string script = scriptOf(q.smtlib);
      // A session asks once (#334): this can spend its whole budget, seconds,
      // and still not know. An entry's `core` is the status and its reason.
      std::string key;
      if (options.proofMemory) {
        key = goalHash(
            cat("theory is consistent\n", strategyOf(first), "\n", script),
            options.rlimit, std::string(pia::solver::signature()));
        if (auto e = options.proofMemory->find(key)) {
          c.status = e->core[0];
          c.reason = e->core[1];
          st.theories.push_back(std::move(c));
          continue;
        }
      }
      z3::context ctx;
      z3::params p(ctx);
      p.set("timeout", options.timeoutMs);
      // Z3's model search over quantified axioms does not always stop at
      // the timeout: an axiom over a u8, `scaled k = 2 * k`, ran for good
      // (#1027). A budget of its own stops it, as a probe's does, and the
      // check is reported unchecked: piac's own rlimit is a goal's, far
      // more than a witness of consistent axioms takes.
      unsigned budget = kTheoryCheckRlimit;
      if (options.rlimit)
        budget = std::min(budget, options.rlimit);
      p.set("rlimit", budget);
      std::optional<z3::solver> made;
      try {
        made.emplace(solverFor(ctx, strategyOf(first)));
      } catch (const std::exception &) {
        made.emplace(ctx);
      }
      z3::solver &solver = *made;
      solver.set(p);
      try {
        solver.from_string(script.c_str());
        SolverCost before = solverCost(solver);
        z3::check_result r = solver.check();
        SolverCost spent = solverCost(solver) - before;
        st.cost += spent.rlimit;
        st.clauses += spent.clauses;
        if (r == z3::sat) {
          c.status = "consistent";
        } else if (r == z3::unknown) {
          c.status = "unchecked";
          c.reason = solver.reason_unknown();
        } else {
          c.status = "inconsistent";
          if (auto t = tracked(ctx, solver, q, p); t && t->check() == z3::unsat)
            c.core = coreAxioms(*t);
          else
            c.core.assign(q.axioms.begin(), q.axioms.end());
        }
      } catch (const z3::exception &e) {
        c.status = "unchecked";
        c.reason = e.msg();
      }
      if (options.proofMemory && c.status != "inconsistent") {
        ProofMemory::Entry e;
        e.core = {c.status, c.reason};
        options.proofMemory->store(key, std::move(e));
      }
      if (c.status == "inconsistent") {
        contradictory.insert(theory);
        Outcome out;
        out.kind = ObligationKind::assert_;
        out.where = c.where;
        out.function = first.getSymName().str();
        out.claim =
            cat("the axioms of the theory '", theory, "' are consistent");
        out.status = Status::Failed;
        out.method = "they contradict each other:";
        for (size_t i = 0; i < c.core.size(); ++i)
          out.method += (i ? ", " : " ") + c.core[i];
        ++st.goals;
        opOf.push_back(first.getOperation());
        outcomes.push_back(std::move(out));
      }
      st.theories.push_back(std::move(c));
    }
  }
  // Each theory declared here is searched for a one-point model (ADR 0102,
  // section 3). A theory over types is asked once, whatever its instances.
  // --verify-only selects one by its name or its place.
  {
    auto placeOf = [](mlir::func::FuncOp fn) {
      auto at = fn->getAttrOfType<mlir::LocationAttr>("pia.theory_at");
      return formatLoc(at ? mlir::Location(at) : fn.getLoc());
    };
    std::map<std::string, mlir::func::FuncOp> asked;
    for (auto fn : module.getOps<mlir::func::FuncOp>())
      if (fn->hasAttr("pia.one_point") && !contradictory.count(theoryOf(fn))) {
        std::string theory = theoryOf(fn);
        asked.emplace(theory.substr(0, theory.find('<')), fn);
      }
    for (auto &[theory, first] : asked) {
      const std::string where = placeOf(first);
      if (!options.only.empty() &&
          std::none_of(options.only.begin(), options.only.end(),
                       [&, &theory = theory](const std::string &spec) {
                         return selects(spec, where, theory);
                       }))
        continue;
      ++st.theoriesAsked;
      OnePoint point =
          findOnePoint(module, scan, first, theoryOf(first), options, st);
      if (point.result == z3::unsat)
        continue;
      bool allowed =
          first->getAttrOfType<mlir::StringAttr>("pia.one_point") == "allow";
      if (point.result == z3::unknown || allowed) {
        st.onePoints.push_back({theory, where, point.result == z3::sat,
                                point.shown, point.reason});
        continue;
      }
      Outcome out;
      out.kind = ObligationKind::assert_;
      out.where = where;
      out.function = theory;
      out.claim =
          cat("the theory '", theory, "' tells the values of its sorts apart");
      out.status = Status::Failed;
      out.method = cat("trivial_model: its axioms hold when each sort has one "
                       "value",
                       point.shown.empty() ? "" : ", with ", point.shown);
      out.hint = "add the axioms that say how values differ, or accept a "
                 "theory this weak with '@allow(trivial_model)' after its name";
      ++st.goals;
      opOf.push_back(first.getOperation());
      outcomes.push_back(std::move(out));
    }
  }
  // A generic made at another generic proof's stand-ins is its own proof
  // over sorts with the sorts renamed, when it has one: proved by it, like
  // a higher-order function's specialisation (#714). The proof that made
  // it then holds only if that one does (settleGenerics). Without one, it
  // is proved here as part of the proof that made it. So is the copy a
  // recursive generic's own proof calls itself through: the termination
  // goals at its calls of itself are only in that copy. Another copy of a
  // recursive generic, made at other stand-ins (an importer's, at a
  // value type of its own), is that one with the sorts renamed, so it is
  // proved by it like any other (#1670). One in a cycle of two or more is
  // proved here, since the cycle may pass through copies at other
  // stand-ins.
  auto calls = [](mlir::func::FuncOp in, llvm::StringRef callee) {
    return in
        .walk([&](mlir::func::CallOp c) {
          return c.getCallee() == callee ? mlir::WalkResult::interrupt()
                                         : mlir::WalkResult::advance();
        })
        .wasInterrupted();
  };
  const GenericFacts facts(module);
  for (auto fn : module.getOps<mlir::func::FuncOp>())
    if (auto g = fn->getAttrOfType<mlir::StringAttr>("pia.stand_in_of"))
      if (!fn->hasAttr("pia.recursive_group"))
        if (auto d =
                facts.functions.lookup(("definition of " + g.getValue()).str());
            d && !d.isExternal() &&
            d->getAttrOfType<mlir::StringAttr>("pia.generic_proof") == g &&
            !(calls(fn, fn.getSymName()) && calls(d, fn.getSymName())) &&
            // Its calls may find other functions at these stand-ins, as at an
            // instance's types (#1750).
            dischargedByGeneric(module, fn, g.getValue().str(), facts))
          fn->setAttr("pia.proved_by", g);
  // ADR 0043: generics' proofs over sorts are solved first, and an instance
  // of a generic whose proof all held is discharged by it (step 2).
  std::vector<mlir::func::FuncOp> fnOrder;
  for (auto fn : module.getOps<mlir::func::FuncOp>())
    if (fn->hasAttr("pia.generic_proof")) fnOrder.push_back(fn);
  size_t firstPass = fnOrder.size();
  for (auto fn : module.getOps<mlir::func::FuncOp>())
    if (!fn->hasAttr("pia.generic_proof")) fnOrder.push_back(fn);
  std::set<std::string> provedOnce;
  unsigned threads = 0;
  // A spec function where a goal under a guard failed: that goal, and every
  // later one, which assumed it without the guard, is asked again with the
  // guards (#973). The earlier goals stand, since they assumed only goals
  // proved without the guards, which hold with them too. A generic's proof
  // is asked again before settleGenerics reads its outcomes, so that a goal
  // the guards prove does not stop the proof (#1165), and before it drops
  // outcomes, which would move the ones specGoals names.
  auto askGuarded = [&]() {
    std::map<Operation *, size_t> firstFailed;
    for (const SpecGoal &sg : specGoals)
      if (sg.guarded && outcomes[sg.outcome].status == Status::Failed) {
        auto [it, fresh] = firstFailed.try_emplace(sg.fn, sg.goal);
        if (!fresh)
          it->second = std::min(it->second, sg.goal);
      }
    std::vector<Job> again;
    // What each goal's unguarded attempt took, added to the guarded one's
    // so that --goal-times and --solver-cost show the whole goal (#1198).
    struct Spent {
      double ms;
      unsigned long long cost, clauses;
    };
    std::vector<Spent> spent;
    for (const SpecGoal &sg : specGoals) {
      auto first = firstFailed.find(sg.fn);
      if (first == firstFailed.end() || sg.goal < first->second)
        continue;
      std::vector<Goal> unused;
      Job job{sg.outcome,
              buildQuery(module, scan, sg.fn, sg.width,
                         static_cast<int>(sg.goal), unused, /*allAxioms=*/false,
                         /*vacuity=*/false,
                         /*presburgerStage=*/false, nullptr,
                         /*trackPremises=*/false, /*guards=*/true,
                         /*paramDefs=*/false, /*showBodies=*/true, coreTerms,
                         sg.outcome),
              sg.width, ""};
      job.script = scriptOf(job.query.smtlib);
      job.encoded = !job.query.smtlib.empty() && job.query.reached;
      job.autoSlice = sg.fn->hasAttr(PiaDialect::getRecordBuffersAttrName());
      job.strategy = strategyOf(sg.fn);
      std::vector<Goal> unused2;
      Query all = buildQuery(
          module, scan, sg.fn, sg.width, static_cast<int>(sg.goal), unused2,
          /*allAxioms=*/true, /*vacuity=*/false,
          /*presburgerStage=*/false, nullptr,
          /*trackPremises=*/false, /*guards=*/true,
          /*paramDefs=*/false, /*showBodies=*/true, coreTerms, sg.outcome);
      if (all.axioms.size() > job.query.axioms.size()) {
        job.fallbackScript = scriptOf(all.smtlib);
        job.fallback = std::move(all);
      }
      Outcome &out = outcomes[sg.outcome];
      spent.push_back({out.ms, out.cost, out.clauses});
      Outcome fresh;
      fresh.kind = out.kind;
      fresh.where = out.where;
      fresh.function = out.function;
      fresh.claim = out.claim;
      fresh.generic = out.generic;
      fresh.axioms = job.query.axioms;
      fresh.premises = job.query.assumes;
      for (const std::string &c : job.query.contracts)
        fresh.premises.push_back(cat("contract ", c));
      out = std::move(fresh);
      again.push_back(std::move(job));
    }
    if (!again.empty())
      solveAll(again, outcomes, options, st);
    for (size_t k = 0; k < again.size(); ++k) {
      Outcome &out = outcomes[again[k].outcome];
      out.ms += spent[k].ms;
      if (options.reportCost) {
        out.cost += spent[k].cost;
        out.clauses += spent[k].clauses;
      }
    }
    specGoals.clear();
  };
  auto settleGenerics = [&]() {
    encodePending();
    if (!jobs.empty()) {
      threads = std::max(threads, solveAll(jobs, outcomes, options, st));
      jobs.clear();
    }
    askGuarded();
    std::map<std::string, bool> held;
    for (size_t k = 0; k < firstPass; ++k)
      if (auto g = fnOrder[k]->getAttrOfType<mlir::StringAttr>("pia.generic_proof"))
        if (!fnOrder[k].isExternal() &&
            !fnOrder[k]->hasAttr(PiaDialect::getAxiomAttrName()))
          held.try_emplace(g.getValue().str(), true);
    for (const Outcome &o : outcomes) {
      if (!o.generic)
        continue;
      auto f = module.lookupSymbol<mlir::func::FuncOp>(o.function);
      if (!f)
        continue;
      // With --emit=goals nothing is solved here: a goal written to a goal
      // file counts as held, so the goal files are those an object build
      // solves, not every instance's too. If the proof fails after all,
      // piac --proofs encodes and solves the instances itself.
      bool encoded = !options.goalsDir.empty() && o.status == Status::Skipped &&
                     !o.goalFile.empty();
      if (auto g = f->getAttrOfType<mlir::StringAttr>("pia.generic_proof"))
        if (o.status != Status::Proved && !encoded)
          held[g.getValue().str()] = false;
    }
    // A proof that --verify-only left goals of is not held, but it did not
    // fail either: a proof that relies on it is checked against its
    // contract, as a call of an unselected function is (#1216).
    std::set<std::string> unchecked;
    std::vector<Operation *> leftOut(partial.begin(), partial.end());
    leftOut.insert(leftOut.end(), unbuilt.begin(), unbuilt.end());
    for (Operation *op : leftOut)
      if (auto f = mlir::isa<mlir::func::FuncOp>(op)
                       ? mlir::cast<mlir::func::FuncOp>(op)
                       : op->getParentOfType<mlir::func::FuncOp>())
        if (auto g = f->getAttrOfType<mlir::StringAttr>("pia.generic_proof")) {
          auto [it, fresh] = held.try_emplace(g.getValue().str(), false);
          if (fresh || it->second)
            unchecked.insert(g.getValue().str());
          it->second = false;
        }
    // The proofs this module's interfaces export, which importers take as
    // proved without seeing whether they held (#1338).
    std::set<std::string> exported;
    for (size_t k = 0; k < firstPass; ++k)
      if (auto g =
              fnOrder[k]->getAttrOfType<mlir::StringAttr>("pia.generic_proof"))
        if (fnOrder[k]->hasAttr("pia.exported_proof"))
          exported.insert(g.getValue().str());
    // A specialisation at a proof's stand-ins of a function proved once,
    // `pia.proved_by`, is not proved again: the proof holds only if that
    // one does, to a fixpoint along the chain of calls.
    for (bool changed = true; changed;) {
      changed = false;
      for (size_t k = 0; k < firstPass; ++k) {
        auto by = fnOrder[k]->getAttrOfType<mlir::StringAttr>("pia.proved_by");
        auto g = fnOrder[k]->getAttrOfType<mlir::StringAttr>("pia.generic_proof");
        if (!by || !g)
          continue;
        auto dep = held.find(by.getValue().str());
        auto own = held.find(g.getValue().str());
        if (own == held.end() || !own->second)
          continue;
        if (dep != held.end() && (dep->second || unchecked.count(dep->first)))
          continue;
        own->second = false;
        changed = true;
        llvm::StringRef name = g.getValue(), on = by.getValue();
        name.consume_back("#proof");
        on.consume_back("#proof");
        std::string why = cat("its proof relies on the one of '", on.str(),
                              "', which did not hold");
        if (!exported.count(g.getValue().str())) {
          st.notParametric.push_back(
              {formatLoc(fnOrder[k].getLoc()), name.str(), why});
          continue;
        }
        // An exported generic is not proved at importers' instances: its
        // proof failing is a failure here (#1338).
        Outcome out;
        out.kind = contract::ObligationKind::ensures;
        out.where = formatLoc(fnOrder[k].getLoc());
        out.function = fnOrder[k].getSymName().str();
        out.claim = cat("the exported '", name.str(),
                        "' is proved for every "
                        "argument: ",
                        why);
        out.generic = true;
        out.status = Status::Failed;
        out.method = "generic";
        ++st.goals;
        opOf.push_back(fnOrder[k].getOperation());
        outcomes.push_back(std::move(out));
      }
    }
    for (auto &[g, ok] : held)
      if (ok)
        provedOnce.insert(g);
    // A higher-order function's proved-once copy, `f#proof` (ADR 0044,
    // step 6), is only a way to share its specialisations' proofs: when it
    // does not hold, its goals are dropped, and each specialisation is
    // proved on its own. Each goal that stopped it is a note, so that a
    // module that only defines the function, with no specialisation of its
    // own, does not pass without saying so.
    std::vector<Outcome> keptOutcomes;
    std::vector<Operation *> keptOps;
    // Where each kept outcome moves, for the proofs that name it.
    std::vector<size_t> movedTo(outcomes.size(), SIZE_MAX);
    for (size_t i = 0; i < outcomes.size(); ++i) {
      bool drop = false, sized = false;
      if (auto f = module.lookupSymbol<mlir::func::FuncOp>(outcomes[i].function))
        if (auto g = f->getAttrOfType<mlir::StringAttr>("pia.generic_proof")) {
          // An exported proof's goals stay, failures and all: importers
          // take it as proved and do not prove their instances (#1338).
          // So does one over a type parameter's unknown size (#1513); a
          // private one that fails is proved at each instance instead.
          sized = f->hasAttr("pia.sized");
          drop = (g.getValue().ends_with("#proof") || sized) &&
                 !provedOnce.count(g.getValue().str()) &&
                 !exported.count(g.getValue().str());
        }
      llvm::StringRef name = outcomes[i].function;
      name.consume_front("definition of ");
      name.consume_back("#proof");
      // A copy at another function's stand-in, `f[...]`, is f's to note.
      if (drop && outcomes[i].status != Status::Proved && !name.contains('[')) {
        st.notParametric.push_back(
            {outcomes[i].where, name.str(),
             cat(std::string(sized ? "its proof over any size of a type "
                                     "parameter did not hold here: "
                                   : "its proof over any function argument did "
                                     "not hold here: "),
                 outcomes[i].claim, " is ",
                 (outcomes[i].status == Status::Failed ? "false or unknown"
                                                       : "unchecked"))});
      }
      if (drop)
        continue;
      if (outcomes[i].status != Status::Proved && outcomes[i].hint.empty() &&
          !name.contains('['))
        if (auto f =
                module.lookupSymbol<mlir::func::FuncOp>(outcomes[i].function))
          if (auto g =
                  f->getAttrOfType<mlir::StringAttr>("pia.generic_proof")) {
            if (f->hasAttr("pia.sized") && exported.count(g.getValue().str()))
              outcomes[i].hint = cat(
                  "'", name.str(),
                  "' is exported, so it must hold at every size of its type "
                  "parameters: importers do not prove their instances; guard "
                  "on 'size_of', or keep the function out of the interface");
            else if (g.getValue().ends_with("#proof") &&
                     exported.count(g.getValue().str()))
              outcomes[i].hint =
                  cat("'", name.str(),
                      "' is exported, so its contract must hold "
                      "for any function argument: importers do not prove their "
                      "instances; strengthen the parameter's contract, or keep "
                      "the function out of the interface");
          }
      movedTo[i] = keptOutcomes.size();
      keptOutcomes.push_back(std::move(outcomes[i]));
      keptOps.push_back(opOf[i]);
    }
    outcomes = std::move(keptOutcomes);
    opOf = std::move(keptOps);
    std::vector<Proof> keptProofs;
    for (Proof pr : proofs)
      if (pr.outcome < movedTo.size() && movedTo[pr.outcome] != SIZE_MAX) {
        pr.outcome = movedTo[pr.outcome];
        keptProofs.push_back(pr);
      }
    proofs = std::move(keptProofs);
    std::map<std::pair<size_t, bool>, core::Asked> keptTerms;
    for (auto &[of, asked] : coreTermsOf.goals)
      if (of.first < movedTo.size() && movedTo[of.first] != SIZE_MAX)
        keptTerms[{movedTo[of.first], of.second}] = asked;
    coreTermsOf.goals = std::move(keptTerms);
  };
  // Each function's goals. Listing them walks the function as encoding one
  // does, and with every proof cached it is most of what is left to do, so
  // the next functions' are listed together, on --jobs threads.
  struct Listing {
    unsigned width = 0;
    std::vector<Goal> goals;
  };
  llvm::DenseMap<Operation *, Listing> listings;
  auto known = [&](mlir::func::FuncOp fn) {
    return options.known && options.known->count(fn.getSymName().str());
  };
  auto dischargedInstance = [&](mlir::func::FuncOp fn) {
    auto inst = fn->getAttrOfType<mlir::StringAttr>("pia.instance_of");
    return inst && provedOnce.count(inst.getValue().str()) &&
           dischargedByGeneric(module, fn, inst.getValue().str(), facts);
  };
  auto listFrom = [&](size_t idx) {
    constexpr size_t kListChunk = 64;
    // Which instances need no listing is known only once settleGenerics has
    // run, so one pass does not list the next one's functions.
    size_t end = idx < firstPass ? firstPass : fnOrder.size();
    std::vector<mlir::func::FuncOp> batch;
    for (size_t k = idx; k < end && batch.size() < kListChunk; ++k) {
      mlir::func::FuncOp fn = fnOrder[k];
      if (provedElsewhere(fn) || fn->hasAttr("pia.lean") ||
          fn->hasAttr(PiaDialect::getAxiomAttrName()) ||
          dischargedInstance(fn) || known(fn) ||
          (!options.only.empty() && !selectsAny(options.only, fn)))
        continue;
      batch.push_back(fn);
    }
    std::vector<Listing> made(batch.size());
    onThreads(module, options, batch.size(), [&](size_t k) {
      made[k].width = encodingWidth(module, batch[k], &symbols);
      buildQuery(module, scan, batch[k], made[k].width, -1, made[k].goals);
    });
    for (size_t k = 0; k < batch.size(); ++k)
      listings[batch[k].getOperation()] = std::move(made[k]);
  };
  for (size_t idx = 0; idx < fnOrder.size(); ++idx) {
    if (options.budget && options.budget->stopped())
      break;
    if (idx == firstPass) settleGenerics();
    mlir::func::FuncOp fn = fnOrder[idx];
    if (provedElsewhere(fn) || known(fn))
      continue;
    // A lemma proved in Lean is proved by its receipt, which `piac`
    // checked against the statement it has now (ADR 0061).
    if (auto theorem = fn->getAttrOfType<mlir::StringAttr>("pia.lean")) {
      std::string lemma =
          fn->getAttrOfType<mlir::StringAttr>("pia.lean_lemma").str();
      Outcome out;
      out.kind = contract::ObligationKind::ensures;
      out.where = formatLoc(fn.getLoc());
      out.function = fn.getSymName().str();
      out.claim =
          cat("the Lean theorem '", theorem.str(), "' proves '", lemma, "'");
      auto proof = options.leanProofs.find(lemma);
      if (proof != options.leanProofs.end() && proof->second.proved) {
        out.status = Status::Proved;
        out.method = "lean";
      } else {
        out.status = Status::Failed;
        out.method = proof == options.leanProofs.end() ? "no receipt"
                                                       : proof->second.why;
        out.hint = proof == options.leanProofs.end()
                       ? "build its pia_lean_proof target and pass the "
                         "receipt with --lean-receipt=<file>"
                       : proof->second.hint;
      }
      if (!options.only.empty() &&
          std::none_of(options.only.begin(), options.only.end(),
                       [&](const std::string &spec) {
                         return selects(spec, out.where, out.function);
                       })) {
        ++st.unselected;
        continue;
      }
      ++st.goals;
      opOf.push_back(fn.getOperation());
      outcomes.push_back(std::move(out));
      continue;
    }
    // Made only so that its theory's axioms are (irgen/Theories.h).
    if (fn->hasAttr("pia.searched"))
      continue;
    // An axiom is not proved: without a model it is trusted (ADR 0036).
    if (fn->hasAttr(PiaDialect::getAxiomAttrName())) {
      std::vector<std::string> texts;
      for (const Trigger &t : axiomTriggers(module, fn).triggers)
        texts.push_back(t.text);
      st.triggers.emplace_back(fn.getSymName().str(), std::move(texts));
      continue;
    }
    // An instance of a generic proved over sorts is proved by that proof.
    if (auto inst = fn->getAttrOfType<mlir::StringAttr>("pia.instance_of"))
      if (dischargedInstance(fn)) {
        Outcome out;
        out.kind = contract::ObligationKind::ensures;
        out.where = formatLoc(fn.getLoc());
        out.function = fn.getSymName().str();
        out.claim =
            cat("'", shownInstance(fn.getSymName()), "' is an instance of ",
                "the generic proof of '", inst.getValue().str(), "'");
        out.generic = true;
        out.status = Status::Proved;
        out.method = "generic";
        if (!options.only.empty() &&
            std::none_of(options.only.begin(), options.only.end(),
                         [&](const std::string &spec) {
                           return selects(spec, out.where, out.function);
                         })) {
          ++st.unselected;
          continue;
        }
        ++st.goals;
        ++st.instances;
        opOf.push_back(fn.getOperation());
        outcomes.push_back(std::move(out));
        continue;
      }
    // A goal's place is its op's, in this function, so a function none of
    // whose ops --verify-only selects has no goal it would keep: building
    // its queries only to drop them cost most of a partial run (#1423).
    if (!options.only.empty() && !selectsAny(options.only, fn)) {
      unbuilt.insert(fn.getOperation());
      ++st.unselected;
      continue;
    }
    if (!listings.count(fn.getOperation()))
      listFrom(idx);
    const Listing listed = std::move(listings[fn.getOperation()]);
    listings.erase(fn.getOperation());
    const unsigned width = listed.width;
    const std::vector<Goal> &goals = listed.goals;
    // Found when the function's first SMT goal asks for it.
    std::string digest;
    auto keyOf = [&](size_t goal, const Outcome &out) -> std::string {
      if (!keys)
        return "";
      if (digest.empty())
        digest = keys->function(fn, witnessOf.count(fn.getSymName().str())
                                        ? witnessOf[fn.getSymName().str()]
                                        : mlir::func::FuncOp());
      return goalKey(digest, goal, width,
                     contract::stringifyObligationKind(out.kind), out.claim);
    };
    bool encodeGuarded =
        !options.goalsDir.empty() && fn->hasAttr(PiaDialect::getSpecAttrName());
    if (options.narrowTrust) {
      std::vector<Operation *> &ops = goalOps[fn.getOperation()];
      for (const Goal &g : goals)
        ops.push_back(g.op);
    }
    for (size_t i = 0; i < goals.size(); ++i) {
      const Goal &g = goals[i];
      // A probe is solved after the proofs, on its own budget, and only
      // marks its arm: it is not an outcome (#685).
      if (g.probeArm >= 0) {
        probes.push_back({fn, i, width, g.op, g.probeArm});
        continue;
      }
      Outcome out;
      out.kind = g.kind;
      out.where = formatLoc(g.op->getLoc());
      out.function = fn.getSymName().str();
      out.claim = g.claim;
      out.generic = fn->hasAttr("pia.generic_proof");
      if (!options.only.empty() &&
          std::none_of(options.only.begin(), options.only.end(),
                       [&](const std::string &spec) {
                         return selects(spec, out.where, out.function);
                       })) {
        ++st.unselected;
        partial.insert(g.op);
        continue;
      }
      // The question whether an axiom can apply is one goal. What its
      // `requires` raises is proved with the axiom.
      if (auto axiom = fn->getAttrOfType<mlir::StringAttr>("pia.applies")) {
        std::string theory = axiom.getValue().rsplit('.').first.str();
        if (g.kind != ObligationKind::ensures || contradictory.count(theory) ||
            !checkApplies(module, scan, fn, width, i, options, st, out))
          continue;
        ++st.goals;
        opOf.push_back(g.op);
        outcomes.push_back(std::move(out));
        continue;
      }
      if (fn->hasAttr("pia.refutable") && g.kind == ObligationKind::ensures) {
        ++st.goals;
        mlir::func::FuncOp wf;
        int wgoal = -1;
        unsigned wwidth = 0;
        if (auto w = witnessOf.find(fn.getSymName().str());
            w != witnessOf.end()) {
          wf = w->second;
          wwidth = encodingWidth(module, wf, &symbols);
          std::vector<Goal> wgoals;
          buildQuery(module, scan, wf, wwidth, -1, wgoals);
          for (size_t k = 0; k < wgoals.size(); ++k)
            if (wgoals[k].kind == g.kind && !wgoals[k].skipped)
              wgoal = static_cast<int>(k);
        }
        checkRefutable(module, scan, fn, wf, wgoal, width, wwidth, i, options,
                       st, out);
        opOf.push_back(g.op);
        outcomes.push_back(std::move(out));
        continue;
      }
      ++st.goals;
      std::string key;
      std::optional<GoalProof> known;
      if (fn->hasAttr("pia.carrier") && g.kind == ObligationKind::ensures &&
          !g.skipped) {
        checkCarrier(module, scan, fn, width, i, options, st, out);
      } else if (g.skipped) {
        ++st.skipped;
        out.status = Status::Skipped;
        out.method = g.reason;
      } else if (g.byIntervals) {
        ++st.intervals;
        out.status = Status::Proved;
        out.method = "intervals";
      } else if (std::optional<solve::Verdict> v =
                     signedProof(fn, i, width, out)) {
        // Proved by a builder-signed verdict for the goal file the signed
        // manifest names: neither encoded nor solved (ADR 0115).
        ++st.signedVerdicts;
        out.status = Status::Proved;
        out.method = v->method;
        out.cost = v->cost;
        out.clauses = v->clauses;
        out.axiomsUsed = std::move(v->axiomsUsed);
        const solve::Manifest::Entry &e =
            given->goals.at(manifestKey(fn, i, width, out));
        out.axioms = e.axioms;
        out.premises = e.premises;
        if (v->fallback) {
          out.fallback = true;
          out.axioms = *e.fallbackAxioms;
        }
        if (fn->hasAttr(PiaDialect::getSpecAttrName()))
          specGoals.push_back({outcomes.size(), fn, i, width, g.guarded});
        // The vacuity check and trust narrowing build the queries they
        // ask themselves, for the few goals that rest on a trusted item.
        if (options.checkVacuity || options.narrowTrust)
          proofs.push_back({outcomes.size(), fn, i, width, nullptr});
      } else if (key = keyOf(i, out),
                 known = key.empty() ? std::nullopt
                                     : readGoalProof(options.cacheDir, key);
                 known && !options.checkGoalKeys) {
        // Proved before from everything its encoding reads: neither encoded
        // nor solved (#1086). It is reported as a goal whose query the proof
        // cache answers.
        ++st.cached;
        ++st.keyed;
        out.cached = true;
        st.cachedCost += known->totalCost;
        st.cachedClauses += known->totalClauses;
        out.status = Status::Proved;
        out.method = known->method;
        if (options.reportCost) {
          out.cost = known->cost;
          out.clauses = known->clauses;
        }
        out.fallback = known->fallback;
        out.axioms = std::move(known->axioms);
        out.premises = std::move(known->premises);
        out.axiomsUsed = std::move(known->axiomsUsed);
        if (fn->hasAttr(PiaDialect::getSpecAttrName()))
          specGoals.push_back({outcomes.size(), fn, i, width, g.guarded});
        if (options.checkVacuity || options.narrowTrust)
          proofs.push_back({outcomes.size(), fn, i, width, nullptr});
      } else {
        // The goal's queries are encoded later, with the other goals',
        // on --jobs threads (encodePending). Only what needs this walk's
        // shared state is found here: the goal in the witness copy.
        PendingJob p{jobs.size(), fn, i, width};
        p.trackPremises = options.narrowTrust && narrowsFact(g.kind);
        p.guardedSpec = g.guarded && fn->hasAttr(PiaDialect::getSpecAttrName());
        p.guards = encodeGuarded && g.guarded;
        if (auto w = witnessOf.find(fn.getSymName().str());
            w != witnessOf.end()) {
          mlir::func::FuncOp wf = w->second;
          auto &wgoals = witnessGoals[wf.getOperation()];
          unsigned wwidth = encodingWidth(module, wf, &symbols);
          if (wgoals.empty())
            buildQuery(module, scan, wf, wwidth, -1, wgoals);
          for (size_t k = 0; k < wgoals.size(); ++k)
            if (wgoals[k].kind == g.kind && !wgoals[k].skipped &&
                wgoals[k].probeArm == g.probeArm &&
                wgoals[k].op->getLoc() == g.op->getLoc()) {
              p.witnessFn = wf;
              p.witnessGoal = static_cast<int>(k);
              p.witnessWidth = wwidth;
              break;
            }
        }
        Job job{outcomes.size(), Query{}, width, ""};
        job.autoSlice = fn->hasAttr(PiaDialect::getRecordBuffersAttrName());
        job.strategy = strategyOf(fn);
        job.key = std::move(key);
        // An entry made without --check-goal-keys has no hash to check.
        if (known)
          job.provedQuery = std::move(known->query);
        jobs.push_back(std::move(job));
        pending.push_back(p);
        if (writeManifest)
          manifestGoals.emplace_back(outcomes.size(),
                                     manifestKey(fn, i, width, out));
        if (fn->hasAttr(PiaDialect::getSpecAttrName()))
          specGoals.push_back({outcomes.size(), fn, i, width, g.guarded});
      }
      opOf.push_back(g.op);
      outcomes.push_back(std::move(out));
      // Encoded queries are large, a whole function's context each, so a
      // module with thousands of goals is encoded and solved in batches
      // and each batch's queries freed, rather than all held at once.
      if (pending.size() >= kEncodeChunk) {
        encodePending();
        if (jobs.size() >= kGoalBatch || scriptBytes(jobs) >= kBatchBytes) {
          threads = std::max(threads, solveAll(jobs, outcomes, options, st));
          jobs.clear();
        }
      }
    }
  }
  if (firstPass == fnOrder.size()) settleGenerics();
  encodePending();
  st.threads = std::max(threads, solveAll(jobs, outcomes, options, st));
  askGuarded();
  if (writeManifest) {
    for (auto &[o, key] : manifestGoals) {
      auto e = manifestEntries.find(o);
      if (e == manifestEntries.end() || outcomes[o].goalFile.empty())
        continue;
      e->second.goal = outcomes[o].goalFile;
      written.goals.emplace(key, std::move(e->second));
    }
    std::string text = solve::writeManifest(written);
    // The object names the manifest by what is sealed, not by the seal:
    // the seal is hedged, so two runs seal the same bytes differently, and
    // a cache may pair the object of one with the manifest of another
    // (#1525).
    std::string textHash = solve::sha256(text);
    if (options.manifestKey && !text.empty()) {
      std::optional<std::string> sealed =
          sign::seal(solve::kManifestKind, text, *options.manifestKey);
      text = sealed ? std::move(*sealed) : std::string();
    }
    // Beside the goal files, or in `manifestsDir`, so that a directory of
    // goal files, which a solving action is keyed by, is the same when only
    // the compiler changed (ADR 0115).
    llvm::SmallString<256> path(
        options.manifestsDir.empty() ? options.goalsDir : options.manifestsDir);
    llvm::sys::path::append(path, cat(manifestName, ".manifest"));
    if (text.empty() || !writeAtomically(std::string(path), text)) {
      llvm::errs() << "piac: the manifest " << path
                   << " could not be written\n";
    } else {
      st.manifestHash = textHash;
      // The object compiled in this run counts the goals the manifest
      // lists as proved: --check-proofs holds it to that. A goal written
      // but not listed stays unproved, so no code is generated.
      if (options.assumeEncoded)
        for (auto &[o, key] : manifestGoals)
          if (written.goals.count(key) &&
              written.goals.at(key).goal == outcomes[o].goalFile &&
              outcomes[o].status == Status::Skipped) {
            // Which engine proves it is the verdict's to say: the report
            // names the goal file until --check-proofs puts the engine in
            // (#1522). Every axiom it was given counts as used, so a goal
            // given a trusted item is never taken to rest on none.
            outcomes[o].status = Status::Proved;
            outcomes[o].method =
                std::string(kSignedMethod) + outcomes[o].goalFile;
            outcomes[o].axiomsUsed = outcomes[o].axioms;
          }
    }
  }
  // Batches are solved as goals are encoded, so encoding is the time
  // spent outside solveAll, which counts its own (#1198).
  st.encodeMs = std::max(0.0, msSince(start) - st.solveMs);
  for (const Outcome &o : outcomes) {
    bool smt = o.method != "intervals" && o.method != "presburger" &&
               o.status != Status::Skipped;
    if (isContractGoal(o.kind)) {
      ++st.contractGoals;
      st.contractSmt += smt;
      st.contractCost += o.cost;
    } else {
      ++st.typeGoals;
      st.typeSmt += smt;
      st.typeCost += o.cost;
    }
  }
  // A generated test case that fails says what its failure means
  // (ADR 0056): for a specification check, that the contract cannot be met.
  for (size_t i = 0; i < outcomes.size(); ++i) {
    if (outcomes[i].status != Status::Failed)
      continue;
    auto fn = opOf[i]->getParentOfType<mlir::func::FuncOp>();
    if (!fn)
      fn = mlir::dyn_cast<mlir::func::FuncOp>(opOf[i]);
    if (!fn)
      continue;
    if (auto h = fn->getAttrOfType<mlir::StringAttr>("pia.case_failure"))
      outcomes[i].hint = h.getValue().str();
    // A loop that yields forgets how many it had yielded before (#77).
    if (outcomes[i].kind == ObligationKind::nooverflow &&
        opOf[i]->hasAttr("pia.yielded") && outcomes[i].hint.empty())
      outcomes[i].hint = "bound them in the invariant of the loop that yields, "
                         "as in 'invariant len yielded <= i'";
  }
  if (!options.coreFile.empty()) {
    std::set<std::string> exported;
    for (auto fn : module.getOps<mlir::func::FuncOp>())
      if (fn->hasAttr("pia.exported_proof"))
        if (auto g = fn->getAttrOfType<mlir::StringAttr>("pia.generic_proof"))
          exported.insert(g.getValue().str());
    // As settleGenerics drops them.
    auto dropped = [&](mlir::func::FuncOp fn) {
      auto g = fn->getAttrOfType<mlir::StringAttr>("pia.generic_proof");
      return g &&
             (g.getValue().ends_with("#proof") || fn->hasAttr("pia.sized")) &&
             !provedOnce.count(g.getValue().str()) &&
             !exported.count(g.getValue().str());
    };
    if (!writeAtomically(options.coreFile,
                         core::write(coreOf(module, outcomes, opOf, dropped,
                                            coreTermsOf, scan))))
      st.coreUnwritten = true;
  }
  if (options.checkVacuity) checkVacuity(module, proofs, outcomes, opOf, options, st);
  // `--emit=goals` writes goals, not code: the build that compiles the
  // module asks the probes (ADR 0115).
  bool compiling = options.goalsDir.empty() || options.assumeEncoded;
  if (compiling)
    probeArms(module, probes, options, st);
  module->removeAttr(kProbeArms);
  // The same builds ask which accesses never meet (#807).
  if (options.probeArms && compiling)
    probeAccesses(module, options, st);
  // Per op: whether every goal it raises holds, and how.
  // The strongest engine an op's goals needed: intervals, then Presburger,
  // then SMT (ADR 0020).
  enum Engine { Intervals, Presburger, Smt };
  struct OpState {
    bool all = true;
    Engine engine = Intervals;
  };
  llvm::DenseMap<Operation *, OpState> proved;
  llvm::SmallVector<Operation *> order;
  for (size_t i = 0; i < outcomes.size(); ++i) {
    auto [it, fresh] = proved.try_emplace(opOf[i], OpState{});
    if (fresh) order.push_back(opOf[i]);
    if (outcomes[i].status != Status::Proved)
      it->second.all = false;
    if (outcomes[i].method == "smt" || !outcomes[i].goalFile.empty())
      it->second.engine = Smt;
    if (outcomes[i].method == "presburger")
      it->second.engine = std::max(it->second.engine, Presburger);
  }
  // Each op that raised a goal also gets its stable id (ADR 0079, section
  // 5; ADR 0098): its index among its function's goal ops, in the order
  // they were raised, so a fact can name the goals it rests on.
  llvm::DenseMap<Operation *, int64_t> goalIndex;
  llvm::DenseMap<Operation *, llvm::SmallVector<size_t>> outcomesOf;
  for (size_t i = 0; i < outcomes.size(); ++i)
    outcomesOf[opOf[i]].push_back(i);
  for (Operation *op : order) {
    Operation *fn = mlir::isa<mlir::func::FuncOp>(op)
                        ? op
                        : op->getParentOfType<mlir::func::FuncOp>();
    int64_t index = goalIndex[fn]++;
    for (size_t i : outcomesOf.lookup(op))
      outcomes[i].goal = op == fn ? -1 : index;
    if (op != fn)
      op->setAttr("pia.goal",
                  mlir::IntegerAttr::get(
                      mlir::IntegerType::get(module.getContext(), 64), index));
    OpState state = proved.lookup(op);
    static const char *const kEngine[] = {"intervals", "presburger", "smt"};
    if (state.all && !partial.contains(op))
      op->setAttr("pia.proved", mlir::StringAttr::get(module.getContext(),
                                                      kEngine[state.engine]));
  }
  for (Operation *op : partial)
    if (!op->hasAttr("pia.goal") && !mlir::isa<mlir::func::FuncOp>(op))
      op->setAttr("pia.goal",
                  mlir::IntegerAttr::get(
                      mlir::IntegerType::get(module.getContext(), 64), -1));
  // ADR 0043: the goals proved over sorts, and the generics proved only at
  // their instances.
  for (const Outcome &o : outcomes)
    if (o.generic) ++st.genericGoals;
  if (auto notes = module->getAttrOfType<mlir::ArrayAttr>("pia.not_parametric"))
    for (mlir::Attribute a : notes) {
      llvm::SmallVector<llvm::StringRef, 3> parts;
      mlir::cast<mlir::StringAttr>(a).getValue().split(parts, '\t', 2);
      if (parts.size() == 3)
        st.notParametric.push_back(
            {parts[0].str(), parts[1].str(), parts[2].str()});
    }
  if (options.narrowTrust)
    narrowTrust(module, proofs, goalOps, outcomes, options, st);
  // The report names type parameters as they are written, not stand-ins.
  if (auto names =
          module->getAttrOfType<mlir::DictionaryAttr>("pia.stand_ins")) {
    std::map<std::string, std::string> standIns;
    for (mlir::NamedAttribute a : names)
      standIns[a.getName().str()] =
          mlir::cast<mlir::StringAttr>(a.getValue()).getValue().str();
    for (Outcome &o : outcomes) {
      o.claim = sema::asWritten(o.claim, standIns);
      o.hint = sema::asWritten(o.hint, standIns);
    }
  }
  if (stats) *stats = st;
  return outcomes;
}

bool isTrustedAxiom(Operation *fn) {
  return fn->hasAttr(PiaDialect::getAxiomAttrName()) &&
         !fn->hasAttr("pia.modelled") && !fn->hasAttr("pia.generic_proof");
}

// The trusted items each proved outcome may rest on (classifyTrust).
std::vector<std::set<std::string>>
trustItems(mlir::ModuleOp module, const std::vector<Outcome> &outcomes,
           const std::set<std::string> &trustedFunctions) {
  // Looked up for every premise of every outcome, round after round: a
  // module's lookupSymbol scans all its functions each time.
  mlir::SymbolTable symbols(module);
  // The proofs of each generic, by the name its instances give it.
  std::map<std::string, std::vector<std::string>> proofsOf;
  for (auto f : module.getOps<mlir::func::FuncOp>())
    if (auto g = f->getAttrOfType<mlir::StringAttr>("pia.generic_proof"))
      proofsOf[g.getValue().str()].push_back(f.getSymName().str());
  // Functions some proof of which rests on a trusted item, to a fixpoint:
  // a contract is as good as the proof behind it.
  std::set<std::string> trusted;
  std::vector<std::set<std::string>> items(outcomes.size());
  // The outcomes of each goal op, by function and `pia.goal`, which a
  // narrowed proof names as `goal <id>` (#758).
  std::map<std::pair<std::string, int64_t>, std::vector<size_t>> byGoal;
  for (size_t i = 0; i < outcomes.size(); ++i)
    byGoal[{outcomes[i].function, outcomes[i].goal}].push_back(i);
  auto trustedAxiom = [&](const std::string &a) {
    auto f = symbols.lookup<mlir::func::FuncOp>(a);
    return f && isTrustedAxiom(f);
  };
  // The use checks of each concept, by its name without its module: the
  // outcomes of those proved here, and those its module proved
  // (`pia.certified`), which rest on the contracts they call.
  auto conceptOf = [](llvm::StringRef name) {
    return name.split('<').first.rsplit('.').second.empty()
               ? name.split('<').first.str()
               : name.split('<').first.rsplit('.').second.str();
  };
  std::map<std::string, std::vector<size_t>> checksOf;
  std::map<std::string, std::vector<mlir::func::FuncOp>> certifiedOf;
  std::map<std::string, std::string> keyOf; // a use check's key
  {
    std::map<std::string, std::string> conceptOfFn;
    for (auto f : module.getOps<mlir::func::FuncOp>())
      if (auto c = f->getAttrOfType<mlir::StringAttr>("pia.use_check")) {
        conceptOfFn[f.getSymName().str()] = conceptOf(c.getValue());
        keyOf[f.getSymName().str()] = c.getValue().str();
        if (f->hasAttr("pia.certified"))
          certifiedOf[conceptOf(c.getValue())].push_back(f);
      }
    for (size_t i = 0; i < outcomes.size(); ++i)
      if (auto c = conceptOfFn.find(outcomes[i].function);
          c != conceptOfFn.end())
        checksOf[c->second].push_back(i);
  }
  // Whether the use check `check` may be one an instance with the types
  // `args` rests on: a concept's arguments are built from the instance's
  // types, so one of them is spelled in its key. Without its types, any.
  auto atTypes = [&](const std::string &check, mlir::ArrayAttr args) {
    if (!args)
      return true;
    llvm::StringRef key(keyOf[check]);
    llvm::StringRef types = key.split('<').second;
    for (mlir::Attribute a : args)
      if (types.contains(mlir::cast<mlir::StringAttr>(a).getValue()))
        return true;
    return false;
  };
  // The concepts each generic's proof takes laws and requirement
  // contracts of, as axioms (`pia.concepts`).
  std::map<std::string, std::set<std::string>> conceptsOf;
  for (auto f : module.getOps<mlir::func::FuncOp>())
    if (auto g = f->getAttrOfType<mlir::StringAttr>("pia.generic_proof"))
      if (auto cs = f->getAttrOfType<mlir::ArrayAttr>("pia.concepts"))
        for (mlir::Attribute c : cs)
          conceptsOf[g.getValue().str()].insert(
              conceptOf(mlir::cast<mlir::StringAttr>(c).getValue()));
  // A use check its concept's module proved rests on the contracts it
  // calls, which that module's interface marks if they are trusted.
  auto certifiedTrusted = [&](mlir::func::FuncOp u) {
    bool found = false;
    u.walk([&](mlir::func::CallOp c) {
      auto callee = symbols.lookup<mlir::func::FuncOp>(c.getCallee());
      found |=
          callee && (callee->hasAttr("pia.trusted_contract") ||
                     callee->hasAttr("pia.extern") || isTrustedAxiom(callee));
    });
    return found;
  };
  auto itemsOf = [&](const Outcome &o) {
    std::set<std::string> out;
    if (!o.narrowed)
      for (const std::string &a : o.axioms)
        if (trustedAxiom(a))
          out.insert(cat("the axiom '", a, "'"));
    for (const std::string &p : o.premises) {
      llvm::StringRef r(p);
      if (r.starts_with("assume ")) {
        out.insert(cat("the '", r.split('#').first.str(), "'"));
        continue;
      }
      if (r.consume_front("axiom ")) {
        if (trustedAxiom(r.str()))
          out.insert(cat("the axiom '", r.str(), "'"));
        continue;
      }
      // A goal of the function the proof used is as good as its own
      // proof: it carries over what that rests on.
      if (r.consume_front("goal ")) {
        int64_t id = 0;
        if (r.getAsInteger(10, id))
          continue;
        auto it = byGoal.find({o.function, id});
        if (it != byGoal.end())
          for (size_t j : it->second)
            out.insert(items[j].begin(), items[j].end());
        continue;
      }
      if (!r.consume_front("contract "))
        continue;
      std::string callee = r.str();
      auto f = symbols.lookup<mlir::func::FuncOp>(callee);
      if (f && f->hasAttr("pia.extern"))
        out.insert(cat("the contract of the extern '", callee, "'"));
      // A lowering not proved to refine its body (ADR 0065, section 3).
      else if (trustedFunctions.count(callee) ||
               (f && f->hasAttr("pia.lower") &&
                !f->hasAttr("pia.lower_proved")))
        out.insert(cat("the lowering of '", callee, "'"));
      else if (trusted.count(callee))
        out.insert(cat("the contract of '", callee, "'"));
      // An import whose interface marks it trusted in its own module.
      else if (f && f->hasAttr("pia.trusted_contract"))
        out.insert(
            cat("the contract of '", callee, "', trusted in its module"));
    }
    // An instance discharged by a generic's proof is as good as that proof,
    // and as the use checks that proved its laws and requirement contracts
    // at the instance's types, which the proof took as axioms.
    if (o.goal < 0)
      if (auto f = symbols.lookup<mlir::func::FuncOp>(o.function))
        if (auto inst = f->getAttrOfType<mlir::StringAttr>("pia.instance_of")) {
          std::string generic = inst.getValue().str();
          for (const std::string &g : proofsOf[generic])
            if (trusted.count(g))
              out.insert(cat("the generic proof of '", generic, "'"));
          auto args = f->getAttrOfType<mlir::ArrayAttr>("pia.type_args");
          for (const std::string &c : conceptsOf[generic]) {
            for (size_t j : checksOf[c])
              if (!items[j].empty() && atTypes(outcomes[j].function, args))
                out.insert(
                    cat("the use check of '", outcomes[j].function, "'"));
            for (mlir::func::FuncOp u : certifiedOf[c])
              if (atTypes(u.getSymName().str(), args) && certifiedTrusted(u))
                out.insert(cat("the use check of '", u.getSymName().str(),
                               "', proved in its module"));
          }
        }
    return out;
  };
  // Items only grow, so this ends.
  for (bool changed = true; changed;) {
    changed = false;
    for (size_t i = 0; i < outcomes.size(); ++i) {
      if (outcomes[i].status != Status::Proved)
        continue;
      std::set<std::string> now = itemsOf(outcomes[i]);
      if (now.size() != items[i].size()) {
        items[i] = std::move(now);
        changed = true;
      }
      if (!items[i].empty() && trusted.insert(outcomes[i].function).second)
        changed = true;
    }
  }
  return items;
}

void classifyTrust(mlir::ModuleOp module, const std::vector<Outcome> &outcomes,
                   const std::set<std::string> &trustedFunctions) {
  mlir::MLIRContext *ctx = module.getContext();
  mlir::SymbolTable symbols(module);
  std::vector<std::set<std::string>> items =
      trustItems(module, outcomes, trustedFunctions);
  // Each goal op, and each function with a trusted goal about it as a
  // whole, lists the trusted items its proofs may rest on.
  std::map<std::string, llvm::DenseMap<int64_t, Operation *>> ops;
  auto opFor = [&](const Outcome &o) -> Operation * {
    auto f = symbols.lookup<mlir::func::FuncOp>(o.function);
    if (!f)
      return nullptr;
    if (o.goal < 0)
      return f;
    auto inserted = ops.try_emplace(o.function);
    llvm::DenseMap<int64_t, Operation *> &byGoal = inserted.first->second;
    if (inserted.second)
      f.walk([&](Operation *op) {
        if (auto g = op->getAttrOfType<mlir::IntegerAttr>("pia.goal"))
          byGoal[g.getInt()] = op;
      });
    return byGoal.lookup(o.goal);
  };
  for (size_t i = 0; i < outcomes.size(); ++i) {
    if (items[i].empty())
      continue;
    Operation *op = opFor(outcomes[i]);
    if (!op)
      continue;
    std::set<std::string> all = items[i];
    if (auto old = op->getAttrOfType<mlir::ArrayAttr>("pia.trusted"))
      for (mlir::Attribute a : old)
        all.insert(mlir::cast<mlir::StringAttr>(a).str());
    llvm::SmallVector<mlir::Attribute> list;
    for (const std::string &t : all)
      list.push_back(mlir::StringAttr::get(ctx, t));
    op->setAttr("pia.trusted", mlir::ArrayAttr::get(ctx, list));
  }
}

std::set<std::string> trustBehind(mlir::ModuleOp module,
                                  const std::vector<Outcome> &outcomes,
                                  const std::string &function) {
  std::set<std::string> out;
  if (auto f = module.lookupSymbol<mlir::func::FuncOp>(function)) {
    if (f->hasAttr("pia.extern"))
      out.insert(cat("the contract of the extern '", function, "'"));
    else if (f->hasAttr("pia.trusted_contract"))
      out.insert(
          cat("the contract of '", function, "', trusted in its module"));
  }
  std::vector<std::set<std::string>> items = trustItems(module, outcomes, {});
  for (size_t i = 0; i < outcomes.size(); ++i)
    if (outcomes[i].function == function)
      out.insert(items[i].begin(), items[i].end());
  return out;
}

std::string solverVersion() {
  unsigned major = 0, minor = 0, build = 0, revision = 0;
  Z3_get_version(&major, &minor, &build, &revision);
  return cat(major, ".", minor, ".", build);
}

}  // namespace pia::verify
