// The class that turns a function into one SMT query. Its methods are
// defined in the files of this directory by concern; see src/CODEMAP.md
// for which holds what.
#ifndef PIA_VERIFY_ENCODER_H
#define PIA_VERIFY_ENCODER_H

#include <algorithm>
#include <chrono>
#include <functional>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <set>
#include <string>
#include <type_traits>
#include <unordered_map>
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
#include "sema/State.h"
#include "support/Cat.h"
#include "transforms/ScalarizeRecords.h"
#include "verify/Checks.h"
#include "verify/CoreFile.h"
#include "verify/GoalFile.h"
#include "verify/GoalKey.h"
#include "verify/Jobs.h"
#include "verify/Presburger.h"
#include "verify/Queries.h"
#include "verify/Reindex.h"
#include "verify/Repeats.h"
#include "verify/Solve.h"
#include "verify/Strategy.h"
#include "verify/Triggers.h"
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

std::string shownCallee(llvm::StringRef callee);

constexpr unsigned kBoundWidth = 128;

// The bits of an interval's bounds: enough for the product of any two values
// that an encoding holds (kMaxWidth in Queries.h).
constexpr unsigned kRangeBits = 2 * kMaxWidth + 2;

// The SMT-LIB sort of `real` (see Encoder::realType).
constexpr llvm::StringLiteral kRealSort = "Real";

// The solving library (ADR 0115).
using solve::coreAxioms;
using solve::goalHash;
using solve::keyed;
using solve::kTheoryCheckRlimit;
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

void dropUnusedSpecFuns(mlir::Block &block);

void addSymbols(llvm::StringRef text, llvm::StringSet<> &out);

std::string withoutUnusedSymbols(const std::string &script);

std::string interpretedSMTLIB(const std::string &smtlib);

inline APInt bound(const APInt &v, unsigned width) {
  return v.sextOrTrunc(width);
}

std::string opSpelling(Operation *op);

template <typename T> std::optional<OverflowMode> overflowMode(Operation *op) {
  if (auto o = mlir::dyn_cast<T>(op))
    return o.getOverflow();
  return std::nullopt;
}

std::optional<OverflowMode> arithMode(Operation *op);

// The storage width of a shift's left operand: the amount must be below it.
inline unsigned shiftWidth(Operation *op) {
  return mlir::cast<IntType>(op->getOperand(0).getType()).getStorageWidth();
}

Value rootBuffer(Value buffer);

Value anchoredBuffer(Value buffer, const llvm::DenseMap<Value, Value> &arrays);

// The largest amount of a contract's shift or rotation whose result the
// encoding holds (encodingWidth, Encoder::shiftedInWidth).
unsigned contractShift(Operation *op);

inline std::string shiftClaim(Operation *op) {
  return cat("the shift amount is less than ", shiftWidth(op));
}

std::string floatFitsClaim(FloatToIntOp op);

bool isContractSink(Operation *op);

bool insideQuantifier(Operation *op);

std::string smtSymbol(llvm::StringRef name);

bool closureParam(mlir::func::FuncOp f, Type t);

bool contractOnly(mlir::func::FuncOp f);

bool returnsScalars(mlir::func::FuncOp f);

bool pureScalar(mlir::func::FuncOp f, llvm::DenseMap<Operation *, bool> &memo,
                const FunctionIndex *index = nullptr);

bool specCall(mlir::func::CallOp call, mlir::func::FuncOp caller,
              llvm::DenseMap<Operation *, bool> &memo,
              const FunctionIndex *index = nullptr);

bool pureCallUncached(Operation *op, const FunctionIndex *index);

bool pureCall(Operation *op, llvm::DenseMap<Operation *, bool> &memo,
              const FunctionIndex *index);

llvm::DenseSet<Operation *> specOps(mlir::func::FuncOp fn,
                                    const FunctionIndex *index = nullptr);

bool holdsRecursive(Type t);

bool touchesRecursive(mlir::func::FuncOp fn);

llvm::SmallVector<Value> buffersWritten(mlir::ModuleOp module, Operation *op);

std::optional<std::string> recursiveAliasing(mlir::ModuleOp module,
                                             mlir::func::FuncOp fn);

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

  void run();

  // How the arguments of a function's calls were made (coreArgs), of the ones
  // whose definitions the goals assume.
  using CalledAs = std::set<std::string>;
  // Of `calls`, how all of them are made, only what those in `of` state, and
  // with `known` what one states whose arguments are known to be in their
  // types.
  void runMeaning(const CalledAs &calls, const CalledAs &of, bool known);

  void runAbstract(bool meaning);

  bool ownName(llvm::StringRef name) const;
  // The constant or function `v` declares as a core file names it: a program's
  // function by its own symbol, `spec.pick(u8)#3`, which nothing else has. Its
  // SMT name is not one function's alone, since signs SMT-LIB has no room for
  // are replaced (#2300).
  std::string coreName(Value v) const;
  // The constant that `v` is in the other of the two runs that the target goal
  // is about, where `v` is one of the second's, or null.
  Value firstRun(Value v) const { return firstRuns_.lookup(v); }
  // The constants of runContract that stand for what a call makes.
  llvm::ArrayRef<Value> made() const { return made_; }
  // What runContract has for each parameter, then for each result, then for
  // each parameter again as the call leaves it: its type, its term or, for a
  // buffer, that of its contents, a buffer's length, and what innerLengths_
  // has for it. Null for none.
  struct Stated {
    Type type;
    Value term, length, inner;
  };
  llvm::ArrayRef<Stated> stated() const { return stated_; }
  // The specification functions called, when the steps are kept.
  const std::map<Operation *, CalledAs> &calledAs() const { return calledAs_; }
  // The buffers whose elements the walk read, when the steps are kept: their
  // constants' names, with the elements' type as text and as it is.
  using Buffers = std::map<std::pair<std::string, std::string>, Type>;
  const Buffers &buffers() const { return buffers_; }
  void runContract(const Buffers &read);

  // Its constant that any index may be put for.
  Value anyIndex() const { return anyIndex_; }

  bool reachedTarget() const { return done_; }
  // The assertions about default heaps the target goal does not reach
  // (#2112), which buildQuery leaves out of the query.
  const std::vector<Operation *> &unrelated() const { return unrelated_; }
  // The assertion of the target goal's negation, once it is reached.
  mlir::smt::AssertOp goalAssertion() const { return goalAssert_; }
  // The term of each value of the code that is one number or `bool`.
  const llvm::DenseMap<Value, Value> &env() const { return env_; }
  // The term of the length of each buffer of the code.
  const llvm::DenseMap<Value, Value> &lengths() const { return lengths_; }
  // The negated goal with its witnesses named, if it has any (#1264).
  Value leadTerm() const { return leadTerm_; }
  const Race &race() const { return race_; }
  const std::vector<Decl> &leads() const { return leads_; }
  void dropLeads();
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
  // What a loop does with one value: the constant for it where an
  // iteration starts, its first value, the one an iteration leaves, and the
  // constant for it after the loop.
  struct Carried {
    Value at, first, next, left;
  };
  // A loop as the core file states it: the path to it and to an iteration,
  // what a `while` loop goes on by, over the constants of the iteration, what
  // it carries, and the other constants there that the iteration made. And the
  // last assertion before the loop, and the last at the end of an iteration.
  struct LoopTerms {
    Operation *loop;
    Value path, round, test;
    llvm::SmallVector<Carried> carried;
    llvm::SmallVector<Value> made;
    Operation *enter = nullptr, *again = nullptr;
  };
  // Those that ended before the target, kept when the steps are.
  llvm::ArrayRef<LoopTerms> loops() const { return loops_; }
  // Whether to keep the operation that each assertion was made at.
  void setTrackSteps(bool v) { trackSteps_ = v; }
  Operation *stepOf(Operation *assertion) const {
    return steps_.lookup(assertion);
  }
  bool wantsParamDefs() const { return wantsParamDefs_; }

  void assertTheory(const std::string &theory);
  void runLaws(llvm::ArrayRef<mlir::func::FuncOp> axioms);
  enum class Division { Any, Positive, Unsigned, Quotient, Remainder };
  void runDivision(Division of);
  void runRecursive(RecType t);
  static std::string recSort(llvm::StringRef name) {
    return (kRecPrefix + smtSymbol(name)).str();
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

  void addAxioms(bool all);
  void constantsFirst();
  const std::vector<Decl> &decls() const { return decls_; }
  // What the query calls each parameter, by its index.
  const std::vector<ParamSymbols> &params() const { return params_; }
  const std::vector<Decl> &witnesses() const { return witnesses_; }

private:
  // --- SMT construction -------------------------------------------------

  template <typename OpTy, typename... Args> OpTy create(Args &&...args) {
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

  static llvm::StringRef writtenIn(Operation *quantifier);

  Value constant(mlir::Attribute value, llvm::function_ref<Value()> make);
  Value bvConst(const APInt &v);
  Value intConst(mlir::IntegerAttr a);

  Type bvType() { return mlir::smt::BitVectorType::get(ctx_, width_); }
  Type boolType() { return mlir::smt::BoolType::get(ctx_); }
  Type intType() { return mlir::smt::IntType::get(ctx_); }
  // The upstream smt dialect has no Real sort at our LLVM pin, so `Real`
  // is written as a sort the export would declare, and that declaration is
  // dropped from the SMT-LIB text (interpretedSMTLIB).
  Type realType() { return mlir::smt::SortType::get(ctx_, kRealSort); }

  static Sort sortKind(Type sort);

  Type sortOf(Type t);

  // --- recursive types (ADR 0047) ----------------------------------------

  // A datatype's constructor as SMT fields: a payload leaf is one field, a
  // buffer leaf its contents and its length, and a buffer of slices also
  // its elements' lengths.
  struct RecCtor {
    std::string name;               // the SMT constructor, rec.tree.Node
    llvm::SmallVector<Type> leaves; // the payload's leaves
    llvm::SmallVector<Type> sorts;  // the fields' sorts
    // For a field that holds a buffer, the buffer's array; null for other
    // fields. Z3 does not decide datatypes whose constructors hold arrays
    // well, so the field is a handle of an uninterpreted sort, rec.bufN,
    // with `rec.bufN.of` the handle of an array and `rec.bufN.at` the
    // array of a handle: the walk asserts `at (of a) = a` for each array
    // it puts in a value. Datatypes are then plain, and the depth and size
    // axioms, not Z3's own acyclicity, are what make them well founded.
    llvm::SmallVector<Type> wide;
    // The elements of the payload's slices have a `where`, and its own records.
    bool where = false, own = false;
    // Leaves that are the field buffers of one buffer of records, which
    // share its length: each leaf's group, or -1.
    llvm::SmallVector<int> group;
  };

  static void leafGroups(Type t, llvm::SmallVectorImpl<int> &out, int &next);
  struct RecInfo {
    std::string sort;        // rec.tree
    bool quantified = false; // a quantifier or an axiom ranges over it
    std::vector<RecCtor> ctors;
    std::set<std::string> holds; // the datatypes its fields hold
    bool ok = true;
  };

  std::string bufSort(Type wide);

  const RecInfo *recInfo(llvm::StringRef name);

  static RecType recElement(Type t);

  Value recApply(const std::string &name, llvm::ArrayRef<Value> args,
                 Type range);

  const RecCtor *recCtor(RecType t, llvm::StringRef ctor, unsigned &tag);

  Value recMeasure(llvm::StringRef kind, Value v, RecType t);

  Value intCmp(mlir::smt::IntPredicate p, Value a, Value b) {
    return create<mlir::smt::IntCmpOp>(boolType(), p, a, b);
  }

  void recSmaller(Value child, RecType ct, Value holder, RecType ht,
                  Value cond);

  void recLeast(Value v, RecType t);

  Value recIs(Value v, RecType t, llvm::StringRef ctor);

  bool recQuantified(RecType t);
  Value recOk(Value v, RecType t);
  Value recLent(Value v, RecType t);
  void defineOk(RecType t);
  Value recFact(Value v, Value term);
  void defineWheres(DatatypeOp d, bool own);
  void defineAlls(DatatypeOp d);
  void printOk(llvm::raw_ostream &os, llvm::ArrayRef<std::string> order);
  static Type bufferElement(Type t);
  static bool typedElement(Type t);

  std::string recDecls();

  static void printSort(llvm::raw_ostream &os, Type so);

  Value bv(const APInt &v) { return bvConst(bound(v, width_)); }
  Value bv(int64_t v) { return bv(APInt(64, v, /*isSigned=*/true)); }
  Value boolConst(bool v);
  Value bvBin(mlir::StringRef which, Value a, Value c);
  Value boundAtMost(Value part, Value whole);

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
  Operation *assertTerm(Value t);

  Value inRange(Value t, IntType ty);
  Value elementsInRange(Value array, uint64_t length, Type type);

  std::string specSymbol(mlir::func::FuncOp f, size_t result);
  // Declares the function that result `result` of `f` is, or with `len` that
  // its length is.
  Value declareSpec(mlir::func::FuncOp f, size_t result, Type sort,
                    llvm::StringRef len = "");

  Value declare(Type sort, const std::string &display, bool record = true);

  // --- int and real (ADR 0036) -------------------------------------------

  Value interpreted(llvm::StringRef name, llvm::ArrayRef<Type> domain,
                    Type range);
  Value apply(llvm::StringRef name, llvm::ArrayRef<Value> args, Type range);

  Value intConst(const APInt &v);
  Value toReal(Value i) { return apply("to_real", {i}, realType()); }

  Value exactConst(llvm::StringRef text, bool real);

  Value bvToInt(Value x);

  // How many products deep bvToInt takes a term apart.
  static constexpr unsigned kIntPushDepth = 4;

  Value bvToInt(Value x, unsigned depth, llvm::DenseMap<Value, Value> &done);

  Value wrappedToInt(Value x);

  Value within(Value v, unsigned bits);

  Value productToInt(mlir::smt::BVMulOp m, Value whole, unsigned depth,
                     llvm::DenseMap<Value, Value> &done);

  Value exactArith(Operation *op, Value a, Value c, bool real);

  Value exactCmp(CmpPredicate p, Value a, Value c, bool real);

  std::optional<Value> havoc(Type t, const std::string &display = "",
                             Value of = {});
  std::optional<Value> havocFor(Value v, const std::string &display = "");
  bool recKept(Value v);
  bool recsKept(Value claim, mlir::func::CallOp call = {});

  IntType indexRange();

  // --- parameters and buffers ------------------------------------------

  std::string argName(unsigned index);

  void declareParam(mlir::BlockArgument arg, unsigned index);

  static std::string declaredName(Value v);

  ParamSymbols &symbolsOf(unsigned index);

  static bool holdsSlices(Type t);

  Value selectElement(Type sort, Value arr, Value at);

  void setArray(Value root, Value arr);

  void writeArray(Value root, Value arr);
  bool preciseWrite_ = false;

  void refreshChildren(Value p, Value except);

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

  bool onlyInOld(Operation *u, unsigned depth = 0);
  llvm::DenseMap<Operation *, bool> onlyInOld_;

  bool usersOnlyInOld(Operation *u, unsigned depth);

  ModuleScan::BufferUses &bufferUses();
  ModuleScan::BufferUses *bufferUses_ = nullptr;

  bool usedAfter(Value b, Operation *at);

  static llvm::DenseSet<Value> liveAfter(const ModuleScan::BufferUses &code,
                                         Operation *at, Operation *again);

  void noteAlias(Value b, Value cond, Value source, bool exact, Operation *at,
                 bool live = false);

  Value bytesOf(Value r);

  bool passedOn(contract::HavocOthersOp h);

  bool tracksAlias(Value b, Value other);

  void aliasWritten(Value root);

  // Set while a call that stores nothing to a buffer gives it the new
  // contents its contract speaks of.
  bool keepAliases_ = false;

  void refreshAliases(Value root, Value except);

  void refreshAliases(llvm::ArrayRef<Value> written, Value except);
  // The buffers with an alias, in the order they were made.
  llvm::DenseMap<Value, unsigned> aliasOrder_;

  void forgetInner(Value b, bool slots = false);

  void slotsChanged(Value root);

  // Values in program order, for a loop over a pointer-keyed map or set
  // whose body declares fresh constants: the constants are numbered in
  // the order the loop makes them, and a goal file must not depend on where
  // the heap put each value (#1531). A value's place is its path of
  // indices from the outermost block, the face keys' block first.
  using Path = llvm::SmallVector<unsigned, 8>;
  const Path &pathOf(mlir::Block *block);
  Path pathOf(Operation *op);
  Path pathOf(Value v);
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

  void havocArray(Value root);
  void forgetRange(Value root, Value off, Value len);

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
  // A buffer's address. A byte buffer's is only read modulo 8, but where the
  // program takes it (ADR 0147).
  llvm::DenseMap<Value, Value> align_;
  llvm::DenseSet<Value> placed_; // those said to be addresses

  static Value castSource(Value v);

  Value faceKey(Value view);

  Value faceArray(Value key, Type sort);

  Value newFace(Value key, Type sort);

  std::pair<Value, Value> bytesAt(Value actual,
                                  llvm::DenseMap<Value, Value> &views);

  Value rootBuf(Value b);
  llvm::DenseMap<Value, Value> sameAs_;
  Value same(Value v);

  Value rootOf(Value buffer);

  unsigned strideOf(Value buffer);

  Value alignOf(Value bytes);
  static bool asksWhere(mlir::func::FuncOp f);
  static llvm::DenseSet<Value> placesAsked(mlir::func::FuncOp f);
  Value startOf(Value buffer, llvm::DenseMap<Value, Value> &views);

  Value faceElementAt(Value bytes, unsigned size, Value at);

  void forgetCell(Value root, Value at);

  void forgetOverlap(Value bytes, Value written, Value at, unsigned size);

  void forgetOverlapRange(Value bytes, Value written, Value lo, Value n);

  void forgetFacesOf(Value root);
  bool forgettingFaces_ = false;

  Value zeroOf(Type sort);
  Value fillOf(Type t, Value first);

  Value emptyLengths();

  // Which slots of `root` are full before anything here touched them
  // (#1227): a parameter's on entry, every slot of an `out` buffer empty,
  // and anything else, or a buffer written since, unknown.
  Value heldBaseline(Value root) { return heldBaseline(root, heldWritten_); }
  Value heldBaseline(Value root, const llvm::DenseSet<Value> &written);

  Value heldOf(Value root);

  Value calleeHeld(Value actual);

  bool testsAnySlot(mlir::func::FuncOp callee);

  bool testsMoved(mlir::func::FuncOp callee, unsigned i);

  bool hasModifier(unsigned index, llvm::StringRef modifier);

  bool isWritable(Value buffer);

  // --- path conditions and goals ---------------------------------------

  Value pathCondition();

  Operation *assume(Value t);

  void labelPremise(Operation *as, const std::string &premise);

  void assumeInvariant(contract::InvariantOp inv, Value p);

  // What a goal before the target assumes, when not its own term: an
  // invariant on entry is proved with its loads' ranges as hypotheses but
  // assumed as written, so the queries after it are the same as without.
  Value assumeAs_;

  Value witnessed(Value t, bool positive);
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

  void recordAccess(contract::AssertOp a);

  static Race::Kind kindOf(contract::AssertOp a) {
    return {a->hasAttr("pia.writes"), a->hasAttr("pia.passes")};
  }

  std::string parameterOf(Value array);

  Value raceWitness(Operation *op, Value negated);

  // What two runs of the function that are told the same have in common
  // (ADR 0104, section 2): its public parameters, the public results of its
  // calls, the lengths of buffers, and every function of the logic.
  llvm::DenseSet<Value> bothRuns_;
  // Each constant that a second run has for one of the first (secondRun).
  llvm::DenseMap<Value, Value> firstRuns_;
  // A value a run makes public or says it tells, as the run has it: a
  // number, or a buffer's elements with its length. Null when it could not be
  // encoded.
  struct Told {
    Value value, length;
    std::vector<Value> path; // under which it is told
    Operation *by = nullptr; // the function's own clause that says so
  };
  // What the function's own clauses tell, and what its calls told so far.
  std::vector<Told> ownTells_, earlierTold_;
  // The goal that asks about `told` now, if one does.
  const std::vector<Told> *asksTold_ = nullptr;

  struct Demand;
  Told toldOf(Value v);
  void toldGoal(Operation *op, std::string claim, std::vector<Told> told);
  bool tellsNoMore(mlir::func::CallOp call, mlir::func::FuncOp callee,
                   Demand &pre);
  mlir::IRMapping secondRun();
  Value sameTold(const Told &t, const mlir::IRMapping &second);
  Value toldNegated(Value path);

  unsigned witnessDepth_ = 0;
  llvm::DenseSet<Value> witnessReads_;
  // The witnesses and the calls' values at them, which only the lead query
  // declares; the equalities that name the calls' values; the negated goal
  // with them; and the ops built for it alone.
  std::vector<Decl> leads_;
  llvm::SmallVector<Value> leadValues_;
  Value leadTerm_;
  std::vector<Operation *> leadOps_;

  void goal(ObligationKind kind, Operation *op, std::string claim, Value term,
            bool byIntervals,
            const std::vector<std::pair<std::string, Value>> &witnesses = {},
            int probeArm = -1);

  // Assertions that only say what a fresh constant is, each with that
  // constant, in the order they are made: the cells a spread's iteration
  // owns, when that is a tile, and the tile's ends (#76), and the bytes after
  // a cast that fills its view (#2296). Some value of the
  // constant always meets its definition, so where nothing else in a query
  // reads it, the query holds just as well without it. The queries of a
  // spread with no tiles stay as they are: dropping it there made them slower.
  std::vector<std::pair<Value, Operation *>> definitions_;

  static bool readElsewhere(Value v, Operation *except);

  void dropUnusedDefinitions();

  static bool yields(Operation *op) { return op->hasAttr("pia.yielded"); }

  static std::string overflowClaim(Operation *op);

  // A field buffer's copy of a load, store or slice whose bound the first
  // field's copy carries (transforms/ScalarizeRecords.cpp).
  static bool boundsShared(Operation *op) {
    return op->hasAttr(PiaDialect::getBoundsSharedAttrName());
  }

  static bool movesOwner(StoreOp store);

  Value slotBeforeFill(StoreOp slice, Value at);

  Value slotFull(LoadOp slice);

  void boundsGoal(Operation *op, std::string claim, Value term,
                  bool byIntervals,
                  const std::vector<std::pair<std::string, Value>> &witnesses);

  void skipped(ObligationKind kind, Operation *op, std::string claim,
               std::string reason);

  bool skipLoop(Operation *loop);

  std::vector<std::pair<ObligationKind, std::string>> describe(Operation *op);

public:
  // --- intervals ---------------------------------------------------------

  using Interval = std::pair<APInt, APInt>; // kRangeBits, signed

  static Interval rangeOf(IntType t) {
    return {t.getLo().sextOrTrunc(kRangeBits),
            t.getHi().sextOrTrunc(kRangeBits)};
  }
  static bool within(const Interval &i, IntType t);

  static Interval valueRange(Value v);

  static Interval clip(const Interval &i, const Interval &to);

  static std::optional<Interval> exactRange(Operation *op);
  static std::optional<Interval> exactRange(Operation *op, const Interval &a,
                                            const Interval &c,
                                            std::optional<unsigned> most = {});

private:
  bool arithByIntervals(Operation *op);

  bool indexByIntervals(Value buffer, Value index);

  // --- the walk ----------------------------------------------------------

  Value term(Value v) { return env_.lookup(v); }

  static bool reveals(llvm::StringRef name, llvm::StringRef sym);

  bool walkBlock(mlir::Block &block, llvm::SmallVectorImpl<Value> *yields);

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

  Value specBodyGuard(Operation *op);

  bool step(Operation *op);

  Value exactArith(Operation *op, Value a, Value c);

  Value shiftedInWidth(Operation *op, llvm::ArrayRef<Value> in, Value r);

  Value bitSemantics(Operation *op, llvm::ArrayRef<Value> in);

  std::optional<Interval> everywhere(Value v);
  llvm::DenseMap<Value, std::optional<Interval>> everywhere_;

  std::optional<Interval> everywhereIndex(Value index, IntType type);

  bool maybeOutsideIndex(Value index);

  std::optional<Interval> computedRange(Value v, IntType type);

  bool maybeOutside(Value v);

  Value typedOn(Value v);

  Value heldTo(Value t, Value v, IntType type);

  Value rebuilds(Value a, Value c, Value q, Value m);
  Value divided(Value a, Value c, Value r, bool remainder);
  Value signedQuotient(Value facts, Value a, Value c, Value q);
  Value signedRemainder(Value facts, Value a, Value c, Value m);
  void divisionLemma(Operation *op, Value a, Value c, Value r);

  static bool wholeWidth(IntType t);

  static std::optional<std::pair<APInt, APInt>> sumRange(Operation *op);

  Value applyMode(Value x, IntType t, OverflowMode mode,
                  std::optional<std::pair<APInt, APInt>> range = std::nullopt);

  Value elementIndex(Value buffer, Value i,
                     llvm::DenseMap<Value, Value> &views);

  Value forallIndex(llvm::function_ref<Value(Value)> body);

  void refuseChosenWrite(Operation *op);

  static bool isZeroBV(Value v);

  static bool sameTerm(Value a, Value b, unsigned depth = 8);

  static bool distinctConstants(Value a, Value b);

  static bool encloses(mlir::Block *outer, mlir::Block *inner);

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

  // Who may hold memory (ADR 0141, section 2; Holders.cpp).
  struct Holder {
    Value any, toWrite; // whether it holds it at all, and to write it
  };
  llvm::DenseMap<int64_t, Holder> holders_;
  Operation *askedOf_ = nullptr; // the call whose contract is being encoded
  enum class Edge { None, Entry, After, Exit } edge_ = Edge::None;

  Value nobody(mlir::ArrayAttr events, bool toWrite);
  Value writableTerm(contract::WritableOp w, bool stepped, bool afterCall);
  void noteHolders(mlir::func::CallOp call);
  bool viewSpec_ = false;

  Value viewArray(Value root, Value off, Value len, bool reuse = false,
                  unsigned stride = 1);

  // The slices of `root` that quantified claims pass, each `stride` apart,
  // as one function from an offset and a length to an array (boundView).
  struct BoundView {
    Value root, fun;
    unsigned stride;
  };
  std::vector<BoundView> boundViews_;
  // The slices from 0 outside quantifiers, which are their root.
  llvm::SmallVector<std::pair<Value, Value>> wholeViews_;

  Value boundView(Value root, Value off, Value len, unsigned stride);

  Value applyBoundView(const BoundView &v, Value off, Value len);

  const BoundView *boundViewOf(Value arr);

  void throughBoundView(Value &arr, Value &at);

  Value writtenThrough(Value root, Value off, Value len);

  void writtenByLambda(Value buffer, Value now);

  Value floatSemantics(Operation *op, llvm::ArrayRef<Value> in);

  Value floatBits(Operation *op, llvm::ArrayRef<Value> in);

  Value floatOrder(std::optional<mlir::smt::BVCmpPredicate> p, Value a,
                   Value c);

  Value deviceOrder(mlir::arith::CmpFPredicate pred, Value a, Value c);

  Value floatMagnitude(Value x, unsigned w);

  Value floatNaN(Value x, unsigned w);

  Value floatKey(Value x, unsigned w);

  Value floatFits(Value x, Type ft, IntType rt);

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

  static std::optional<std::string> floatRational(const APInt &bits);

  Value realConst(llvm::StringRef text);
  Value realAdd(Value a, Value c) { return apply("+", {a, c}, realType()); }
  Value realSub(Value a, Value c) { return apply("-", {a, c}, realType()); }
  Value realMul(Value a, Value c) { return apply("*", {a, c}, realType()); }
  Value realDiv(Value a, Value c) { return apply("/", {a, c}, realType()); }
  Value realLe(Value a, Value c) { return apply("<=", {a, c}, boolType()); }
  Value realLt(Value a, Value c) { return apply("<", {a, c}, boolType()); }
  Value realAbs(Value x);

  Value floatEps(unsigned w);
  Value floatTiny(unsigned w);
  Value floatNormal(unsigned w);
  // What flushing adds to the error of a sum or difference on the device:
  // each operand may be off by a smallest normal, and so may the result,
  // with room for the relative error of what the operands lost.
  Value deviceSumSlack(unsigned w) {
    return realMul(realConst("4"), floatNormal(w));
  }
  Value deviceProductSlack(Value a, Value c, unsigned w);
  Value floatMax(unsigned w);

  Value floatOverflow(unsigned w);

  Value floatFinite(Value x, unsigned w);

  Value floatToReal(Value x, unsigned w);

  void powerOfTwoFacts(Value x, unsigned w);

  void roundingFacts(Value pre, Value e, Value r, unsigned w,
                     bool subnormal = true, Value slack = Value());

  static mlir::arith::FastMathFlags fastMath(Operation *op);
  static bool licensed(Operation *op) {
    return fastMath(op) != mlir::arith::FastMathFlags::none;
  }
  static bool hasReassoc(Operation *op);
  static bool hasContract(Operation *op);

  bool isGhostOp(Operation *op, unsigned depth = 6);

  bool hasOnlyRuntimeUser(Value v, Operation *only);

  bool isIsolatedProduct(Operation *op);

  void floatFacts(Operation *op, llvm::ArrayRef<Value> in, Value r);

  bool computedArray(ArrayOfOp a, llvm::ArrayRef<Value> elements,
                     llvm::ArrayRef<Value> lens,
                     llvm::DenseMap<Value, Value> &arrays,
                     llvm::DenseMap<Value, Value> &lengths,
                     llvm::DenseMap<Value, Value> &inner);

  bool semantics(Operation *op, llvm::ArrayRef<Value> in,
                 llvm::DenseMap<Value, Value> &arrays,
                 llvm::DenseMap<Value, Value> &lengths,
                 llvm::DenseMap<Value, Value> &views,
                 llvm::SmallVectorImpl<Value> &out,
                 llvm::DenseMap<Value, Value> *inner = nullptr);

  static bool isTagTest(Value c);

  void probeArm(mlir::scf::IfOp ifOp, int arm);

  void probePlace(ViewOp view, Value at, Value count);

  bool yieldedTwice(mlir::scf::YieldOp y, unsigned i, Value root);

  bool stepIf(mlir::scf::IfOp ifOp);

  // Encodes a value from its definition, under substitutions. Used for a
  // callee's contract at a call, for `old`, and for quantifier bodies.
  struct Demand {
    llvm::DenseMap<Value, Value> values;
    llvm::DenseMap<Value, Value> arrays;
    llvm::DenseMap<Value, Value> lengths;
    llvm::DenseMap<Value, Value> views; // a slice's offset in its root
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
    Operation *envOutside = nullptr; // values defined outside it use env_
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
    // Where a callee's buffer starts, by its parameter or what it returns, if
    // its contract asks (asksWhere, ADR 0147).
    llvm::DenseMap<Value, Value> place;
    // A spec call whose result is a cast view (inlineFacedView): the face
    // it reads; its byte offset is in `views`.
    llvm::DenseMap<Value, Value> faced;
    // The arrays are memory before a call (`old`): a face not among them
    // is unknown, not the walk's current one.
    bool before = false;
    // A spec call's parameters whose arguments are elements read from a
    // buffer, which meet their type's invariant (#1504).
    llvm::DenseSet<Value> loaded;
    // A spec call's slice parameters whose arguments' ends read a
    // quantifier's variables: that the slice is inside its buffer
    // (sliceWithin).
    llvm::DenseMap<Value, Value> within;
  };
  llvm::SmallVector<Value> made_;
  llvm::SmallVector<Stated> stated_;
  Value anyIndex_;        // see runContract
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
    for (OpTy op : block.getOps<OpTy>())
      out.push_back(op);
    return out;
  }

  static std::optional<contract::DecreasesOp> measureOf(mlir::func::FuncOp f);

  static bool sameRecursiveGroup(mlir::func::FuncOp a, mlir::func::FuncOp b);

  Value decreasesTerm(Value now, Value next);

  bool callWrites(mlir::func::CallOp call, unsigned i);

  llvm::SmallVector<Value>
  writtenBuffers(Operation *loop, llvm::DenseSet<Value> *heldOnly = nullptr);

  bool callStores(mlir::func::CallOp call, unsigned i);

  bool calleeStores(mlir::func::CallOp call, unsigned i);

  bool storesThrough(mlir::func::FuncOp f, unsigned i);

  bool wroteNothing(contract::HavocOthersOp h);

  bool onlyLends(mlir::func::CallOp call, unsigned i);
  // The answers of the search under way.
  llvm::DenseMap<std::pair<Operation *, unsigned>, bool> stores_;

  bool storesTo(Value b);

  void addSources(Operation *loop, llvm::SetVector<Value> &out,
                  const llvm::DenseSet<Value> &stored);

  llvm::SmallVector<Value> carriedTerms(llvm::ArrayRef<Value> terms,
                                        mlir::ValueRange from,
                                        llvm::ArrayRef<Value> written);
  static void noteCarriedTerms(LoopTerms &says, llvm::ArrayRef<Value> starts,
                               llvm::ArrayRef<Value> firsts,
                               llvm::ArrayRef<Value> nexts,
                               llvm::ArrayRef<Value> ends);
  static bool mayStartAs(Value b, unsigned j, Operation *loop);
  void noteCarried(mlir::ValueRange now, mlir::ValueRange inits,
                   Operation *loop);

  void havocBuffers(llvm::ArrayRef<Value> buffers,
                    const llvm::DenseSet<Value> &heldOnly = {});

  Value demandPredicate(Value p, Demand &d);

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
  Value elementRange(LoadOp ld, Value x, IntType it);
  Value anyElement(Type t, Value buffer);
  Value anyOf(Type element, Value buffer);
  void noteElements(Value buffer, Type element);
  Value anyLength(Value lengths);
  static bool feedsCall(LoadOp ld);
  llvm::SmallVector<Value> bodyLoadRanges_;
  llvm::DenseMap<Value, Value> goalVersion_;
  llvm::DenseMap<Value, Value> plainVersion_; // goalVersion_ reversed
  // Whether a goal shows its specs by their bodies (showByBody). Where it
  // does not, the bools whose goal versions would have, and whether the
  // goal is one of them.
  bool showBodies_ = true;
  llvm::DenseSet<Value> unshown_;
  bool leftUnshown_ = false;

  void eraseTerm(Operation *op);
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

  Value goalTerm(Value t);

  static bool goalHas(Value t, llvm::function_ref<bool(Value)> is);
  bool hasUnshown(Value t) const;

  void dropFrom(Value root);
  Value demandInvariant(Value p, Demand &d, Value &plain);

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

  Value fromView(const Shares &s, Value c);

  std::optional<Shares> sharesOf(contract::HavocOthersOp h);

  void keepUnowned(mlir::Block &body, Value lb, Value ub,
                   const llvm::DenseMap<Value, Value> &before);

  // `a && b`, where a null `a` says nothing.
  Value andIf(Value a, Value b) { return a ? andOf(a, b) : b; }

  static bool mayBeNegative(Value bound);

  void freshBuffer(Value b, mlir::ValueRange group, mlir::Attribute shares);
  bool isCarriedPublic(Value v);
  std::optional<Value> carriedAny(Value v);
  Value sharedLength(Value b, mlir::ValueRange group, mlir::Attribute shares);

  bool stepFor(mlir::scf::ForOp forOp);

  bool stepWhile(mlir::scf::WhileOp w);

  bool needsReplay(mlir::Block &before);

  Value calleeArray(Value actual);

  Value calleeInner(Value actual);

  Value innerArg(Value actual, Demand &d, Value len);

  Value contractGuard(Operation *op, bool build = true);
  // Guards that all hold.
  using Guards = llvm::SmallVector<Value, 2>;
  Value allOf(const Guards &guards);
  Guards anyOf(llvm::ArrayRef<Guards> ways, bool build);
  Guards contractGuards(Operation *op, bool build,
                        llvm::DenseMap<Operation *, Guards> &known);
  Guards resultGuards(Value v, bool build,
                      llvm::DenseMap<Operation *, Guards> &known);
  Guards readerGuards(Value v, Operation *u, bool build,
                      llvm::DenseMap<Operation *, Guards> &known);

  bool stepCall(mlir::func::CallOp call);

  // --- spec functions ----------------------------------------------------
  //
  // A spec function `f` is an uninterpreted function `F` with one argument
  // per scalar parameter and two (the array and its length) per buffer. Each
  // call `f a` is `F a`, with its definition as a fact:
  // `pre(a) ==> F a = body(a)`, where a recursive call in the body is `F`
  // again, unfolded no further. `@fuel(n)` unfolds n levels. The
  // precondition guards the definition because termination is proved only
  // where it holds (docs/verifier.md, "Spec functions and lemmas").

  Value threadedFrom(mlir::func::CallOp call, unsigned result);

  void noteReturned(mlir::func::CallOp call, mlir::func::FuncOp callee);

  void sameResult(Value first, Value second);

  bool ensuresReadMemory(mlir::func::FuncOp f);
  llvm::DenseMap<Operation *, bool> ensuresReadMemory_;

  // A module's lookupSymbol scans its operations, and a query asks for
  // the same callees again and again, so each encoder remembers them.
  mlir::func::FuncOp calleeOf(mlir::func::CallOp call) {
    return funcNamed(call.getCalleeAttr().getAttr());
  }
  mlir::func::FuncOp funcNamed(llvm::StringRef name) {
    return funcNamed(b_.getStringAttr(name));
  }
  mlir::func::FuncOp funcNamed(mlir::StringAttr name);
  // The lemma that holds the guard of a theory's step (Gen::genGuard), whose
  // preconditions are goals at each of its calls, or null.
  mlir::func::FuncOp guardOf(mlir::func::FuncOp step) {
    auto g = step->getAttrOfType<mlir::FlatSymbolRefAttr>("pia.guard");
    return g ? funcNamed(g.getAttr()) : mlir::func::FuncOp();
  }
  llvm::DenseMap<mlir::StringAttr, mlir::func::FuncOp> callees_;

  bool namesCost(mlir::func::FuncOp callee);

  static bool isSpecFunction(mlir::func::FuncOp f) {
    return f && !f.isExternal() && f->hasAttr(PiaDialect::getSpecAttrName());
  }
  // A theory's spec function with no body (ADR 0036).
  static bool isAbstract(mlir::func::FuncOp f) {
    return f && f->hasAttr(PiaDialect::getAbstractAttrName());
  }
  bool hasSpecDecl(mlir::func::FuncOp f);

  static bool canEncodeType(Type t);

  bool isPureFunction(mlir::func::FuncOp f);

  bool flatSpecArgs(mlir::func::FuncOp callee, const Demand &args,
                    llvm::SmallVectorImpl<Value> &flat);

  Value applySpecFun(mlir::func::FuncOp callee, unsigned k,
                     llvm::ArrayRef<Value> flat);

  bool ensurePureSpecFun(mlir::func::FuncOp callee);

  void emitPureCallEqs(mlir::func::FuncOp callee, const Demand &args,
                       llvm::ArrayRef<Value> results, llvm::ArrayRef<Value> pc);

  void bindPureCall(mlir::func::FuncOp callee, const Demand &args,
                    llvm::ArrayRef<Value> results, Value guard);

  bool definesValue(mlir::func::FuncOp f);
  bool definesFields(mlir::func::FuncOp f);

  static bool projectsValue(mlir::func::FuncOp f);
  llvm::DenseMap<Operation *, bool> definesValue_;
  // The one value of each record type with no fields, by name.
  std::map<std::string, Value> unitValues_;

  Value abstractCall(mlir::func::FuncOp callee, llvm::ArrayRef<Value> args,
                     unsigned k = 0);

  // The terms of a call's result, each null when it has none.
  struct Result {
    Value value, array, length;
  };
  void abstractResult(mlir::func::FuncOp callee, llvm::ArrayRef<Value> args,
                      unsigned k, const Result &made,
                      llvm::function_ref<void(Value)> say);

  Value abstractLen(mlir::func::FuncOp callee, llvm::ArrayRef<Value> args,
                    unsigned k = 0);

  std::string targetModelOf(mlir::func::FuncOp callee);
  mlir::func::FuncOp targetConstant(mlir::func::FuncOp constant);

  void noteTheoryUse(mlir::func::FuncOp f) {
    if (!theoryOf(f).empty())
      theoryFuns_.insert(f.getSymName().str());
  }

  static unsigned fuelOf(mlir::func::FuncOp f);

  void declareSpecFunctions();

  llvm::SmallVector<Value> *specFunsOf(mlir::func::FuncOp f);

  bool specVisible(mlir::func::FuncOp f);

  void declareSpecFunction(mlir::func::FuncOp f);

  void define(Value fact);

  Value argsInRange(mlir::Block &entry, Demand &args, bool exact = false);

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

  void frameLink(mlir::func::FuncOp callee, unsigned k, Demand &args,
                 Value app);

  Value costSum(Value a, Value b);

  Value specCall(mlir::func::FuncOp callee, unsigned k, Demand &args);

  bool sameEachTime(mlir::func::FuncOp callee, const Demand &args);

  void stateValue(llvm::ArrayRef<Value> results, const Demand &pre);

  void stateMeaning(Value pre, Value fact);
  static std::string coreArgs(mlir::Block &entry, const Demand &args);

  Value specCallAnew(mlir::func::FuncOp callee, unsigned k, Demand &args);

  void showByBody(Value app, Value pre, Value def);
  Value orShown(Value app, Value shown);
  void setGoalVersion(Value plain, Value goal);

  static bool readsAny(Value v, const llvm::DenseSet<Value> &values);

  static bool readsBound(Value v);

  bool definableOverParams(mlir::func::FuncOp callee);

  void defineOverParams(mlir::func::FuncOp callee, unsigned k);

  std::pair<Value, Value> bufferArg(Value actual, Demand &d);

  Value sliceWithin(Value actual, Value len, Demand &d);

  bool outsideIn(Value v, Demand &d);

  void inheritFaces(Demand &from, Demand &to);

  Value inlineFacedView(mlir::func::CallOp call, unsigned k, Demand &d);

  void walkFacedView(mlir::func::CallOp call, Value r);
  llvm::DenseMap<Value, Value> walkFaced_; // walkFacedView's results

  Value effectCall(mlir::func::CallOp call, unsigned k, Demand &d);

  Value demandSpecCall(mlir::func::CallOp call, unsigned k, Demand &d);

  static bool cannotContradict(mlir::func::FuncOp f);

  // --- demand encoding ---------------------------------------------------

  bool steppedOldCall(mlir::func::CallOp call, Value v, const Demand &d);

  Value chosenBuffer(mlir::scf::IfOp ifOp, unsigned i, Value c, Demand &d);

  Value demand(Value v, Demand &d);

  static bool readsOnly(contract::RequiresOp r, mlir::Block &entry,
                        const llvm::DenseSet<Value> &loaded);

  static bool readsOnlyLoads(contract::RequiresOp r, mlir::func::CallOp call,
                             mlir::Block &entry,
                             llvm::SmallVectorImpl<LoadOp> *owned = nullptr);

  Value boundUnknown(Operation *op, Value v, Demand &d);

  void bindQuantified(Demand &d, mlir::Block &body, mlir::ValueRange vars,
                      Value &range);

  Value quantifier(Operation *op, Demand &outer);

  void assertAxiom(mlir::func::FuncOp axiom, const AxiomTriggers &triggers);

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

  bool isSpecOp(Operation *op);
  mlir::Block *solverBlock_; // where interpreted functions are declared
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
  std::set<std::string>
      recOk_; // whether the query tells a type's values (recOk)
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
  llvm::DenseMap<Value, Value> entryInner_; // innerLengths_ on entry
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

  // The state, where it was read, of the slot that a load of an element that
  // owns slices reads, by the element's first load (#2060).
  llvm::DenseMap<Operation *, Value> heldWhenRead_;
  llvm::DenseMap<Value, std::pair<Value, Value>> parent_;
  llvm::DenseMap<Value, llvm::SmallVector<Value>> children_;
  llvm::DenseMap<Value, Value> views_; // a slice's offset in its root buffer
  llvm::DenseSet<Value> chosen_;       // buffers an `if` chose between branches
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
  // What coreName gives for the ones above.
  llvm::DenseMap<Value, std::string> coreNames_;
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
  // For a spec function's result that is an array of slices, the function that
  // gives its elements' lengths, and for each application of the function that
  // gives its contents, that of this one (#2616).
  llvm::DenseMap<std::pair<Operation *, unsigned>, Value> specInner_;
  llvm::DenseMap<Value, Value> innerOfCall_;
  // How many of pc_'s guards come from something other than an `if` that
  // yields a value: a statement `if`, a loop or an iteration.
  unsigned statementGuards_ = 0;
  struct FirstPureCall {
    Demand args;
    llvm::SmallVector<Value> results;
    llvm::SmallVector<Value> pc;
    Operation *after = nullptr;
    Operation *step = nullptr; // the call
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
  std::map<Operation *, CalledAs> calledAs_;
  Buffers buffers_;
  // What a name that `declare` gives starts with.
  llvm::StringRef prefix_ = "pia_";
  // Whether this query states those definitions, and whether it met a
  // call that would have one: the goal's attempt with them (#618).
  bool paramDefs_ = false, wantsParamDefs_ = false;
  llvm::DenseSet<Value> definedApps_;
  size_t defsFrom_ = 0;
  // The definitions of quantifiers nested in another (see `quantifier`):
  // facts for the enclosing quantifier's definitions, never hypotheses.
  llvm::DenseSet<Value> nestedDefs_;
  unsigned unknowns_ = 0; // values demand() could not encode
  bool done_ = false;
  // Each assertion's op of the function (#2112): the op being stepped,
  // or the goal's own op for a goal assumed.
  llvm::DenseMap<Operation *, Operation *> origins_;
  Operation *origin_ = nullptr;
  std::vector<Operation *> unrelated_;
  void findUnrelated(Operation *goalOp);
  // Theories (ADR 0036): the theory functions the query applies, the
  // negated goal (axioms are asserted before it, so it stays last for
  // slicing), and the axioms sent.
  std::set<std::string> theoryFuns_;
  std::set<std::string> sorts_; // the theory sorts the query uses
  mlir::smt::AssertOp goalAssert_;
  // For the core file: the operation being stepped through, and the one
  // each assertion was made at.
  bool trackSteps_ = false;
  llvm::SmallVector<LoopTerms, 0> loops_;
  Operation *step_ = nullptr;
  Operation *lastAssert_ = nullptr;
  llvm::DenseMap<Operation *, Operation *> steps_;
  std::vector<std::string> sentAxioms_;
  bool quantifiesBuffers_ = false; // an axiom sent binds a buffer
  std::vector<std::string> sentAssumes_;
  std::vector<std::string> sentContracts_; // callees whose ensures it assumed
  std::vector<std::string> untrackedContracts_; // those as definitions
  unsigned minFuel_ = 0;   // a lemma's @fuel (ADR 0036, tactics)
  bool truncated_ = false; // an unfolding stopped at the fuel (#188)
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
  bool probes_ = false;        // reachability probes on match arms (#685)
  bool trackPremises_ = false; // label derived premises (#758)
  unsigned premiseLabels_ = 0;
  llvm::DenseMap<Operation *, unsigned> invariantIds_;
  bool lostAxiom_ = false;
  bool vacuity_ = false; // the target's hypotheses, without its negation
};

} // namespace pia::verify

#endif // PIA_VERIFY_ENCODER_H
