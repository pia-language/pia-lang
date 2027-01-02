// The generator's class: syntax tree to the pia and pia_contract dialects.
// Its methods are defined in the files of this directory by concern; see
// src/CODEMAP.md for which holds what.
#ifndef PIA_IRGEN_GEN_H
#define PIA_IRGEN_GEN_H

#include "irgen/Access.h"
#include "irgen/Boxes.h"
#include "irgen/Generators.h"
#include "irgen/IRGen.h"
#include "irgen/Memory.h"
#include "irgen/Refinements.h"
#include "irgen/Regions.h"
#include "irgen/Suspends.h"
#include "irgen/Target.h"
#include "irgen/Theories.h"
#include "verify/Strategy.h"
#include "verify/Triggers.h"

#include <algorithm>
#include <cctype>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <functional>
#include <limits>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#include "dialect/ContractDialect.h"
#include "dialect/PiaDialect.h"
#include "meta/Expand.h"
#include "meta/Interpreter.h"
#include "meta/Totality.h"
#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/BuiltinTypes.h"
#include "mlir/IR/IRMapping.h"
#include "mlir/IR/SymbolTable.h"
#include "mlir/IR/Verifier.h"
#include "sema/Sema.h"
#include "support/Cat.h"
#include "syntax/Init.h"
#include "syntax/Interfaces.h"
#include "syntax/Parser.h"
#include "transforms/Generators.h"
#include "transforms/ScalarizeRecords.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSwitch.h"
#include "llvm/Config/llvm-config.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SaveAndRestore.h"
#include "llvm/Support/raw_ostream.h"
#include "llvm/Support/xxhash.h"

namespace pia::irgen {

using mlir::Block;
using mlir::Location;
using mlir::OpBuilder;
using mlir::Type;
using mlir::Value;
using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

constexpr unsigned kWidth = 128;

inline llvm::APInt widen(const llvm::APInt &v) { return v.sextOrTrunc(kWidth); }

// A lowered expression: its value and its type. Unit-typed expressions have
// no value and the type `none`.
struct TV {
  Value value;
  Type type;
};
using R = std::optional<TV>;

// A local name. Mutable locals are SSA values too: an assignment rebinds
// `value`, and structured control flow threads the binding through
// `scf.if` results and loop-carried values (docs/irgen.md).
struct Binding {
  // A static's buffer: module state, in the region `program` (ADR 0120,
  // section 3), so what is read from it may outlive every local.
  bool state = false;
  std::string name;
  Value value;
  Type type;
  bool isMutable = false;
  std::string modifiers; // a parameter's modifiers, empty for locals
  bool isParam = false;
  bool isValueParam = false; // `n` in an instance for a `row 8 r`
  // For a read-only parameter that holds slices, which point into what
  // its caller lent: the loan a value read from it holds, so storing one
  // in an `inout` parameter needs `borrowed(w)` there (#1456). It stands
  // apart from the parameter itself, which other checks name as a lender
  // where a call's result or a record's lent field says so.
  std::shared_ptr<Binding> selfLoan;
  // Whether this is such a loan. Only what an `inout` parameter keeps is
  // checked against it, and what a result that names another lender holds:
  // the other checks skip it.
  bool selfLent = false;
  // Whether this is a state's loan: every read of the state holds it.
  bool ofState = false;
  // Whether this stands for storage of a region that a call was given in one
  // value and may have returned in another (#1957). A write through either
  // is seen by the other. Where the call says that it returns fresh memory,
  // `borrowed(r) out`, that is apart from all but what the allocator holds:
  // the field `allocatorAt` of `allocator`.
  bool shared = false;
  bool fresh = false;
  std::weak_ptr<Binding> allocator;
  std::vector<std::string> allocatorAt;
  // The sequence a generator's body yields (Generators.h). It is only for the
  // proof, so a write into it writes nothing that it is lent from.
  bool isSequence = false;
  // Whether it is one of a parameter this function may write or was given to
  // keep. A value that holds only this loan names nothing of this function's
  // that a write to the parameter could be checked against (`onlyOwnLoans`).
  bool selfOwned = false;
  // The loans of a value moved into a call whose result borrows them,
  // `: borrowed(v)` of a `moved` v, stand together as one more lender, whose
  // own lenders they are. The callee may hold them where no caller can see,
  // as a coroutine does on its stack, so nothing can forget what it knows
  // of them, and what they lend may not be written while the result lives.
  bool kept = false;
  // The same for a fixed array parameter, whose storage is its caller's: a
  // slice of it holds this loan, and a copy of the array holds none (#1763).
  // A record with a fixed array in it has one too; a local's ends with it.
  std::shared_ptr<Binding> arrayLoan;
  // Whether `arrayLoan` is that of the value this names, or names a part of.
  bool arraysOf = false;
  // An array with no name, such as a call's result, whose storage is in this
  // frame: a slice of it is lent from this (#1766).
  bool temporary = false;
  // Whether it is the bytes that a contract lends at an address (takeLent).
  bool atAddress = false;
  // Such bytes that a call may keep (`ensures unsafe lent at n = false`).
  bool mayGive = false;
  // A match's binder of a part of a value this function only borrows: it
  // borrows that part too, so its scope's end does not drop it (#1241).
  bool borrowedPart = false;
  // For a local array whose elements have one owner: where one was moved
  // out, or may have been, so that its end does not drop them all (#1986).
  std::set<const syntax::Node *> slotsTaken;
  // A parameter's value on entry, which `old` reads: a mutable scalar or
  // record parameter is threaded as SSA values, so its current value is
  // the one after the body's assignments.
  Value entry;
  unsigned loopDepth = 0; // the loops open where it was bound
  // The locals and parameters its value is borrowed from (#70): it holds
  // the result of a call whose result type is `borrowed(m) ...`, or a part
  // of one.
  std::vector<std::shared_ptr<Binding>> lenders;
  // For a buffer, those of `lenders` that only its elements borrow from, as
  // after `words.[0] <- env.[0]`. Its own storage is not theirs, so a write
  // of an element does not write them (#1842).
  std::vector<std::shared_ptr<Binding>> elementLoans;
  // The locals and parameters whose buffers its value holds as a copy,
  // such as `x` for `{ data = x }`: not a borrow, but not apart (#677).
  std::vector<std::shared_ptr<Binding>> holds;
  // The locals and parameters whose buffers the slices in its elements may
  // view, or, with `fromCells`, a slice that was read from an element
  // (#1715): a write to one of them reaches those slices unseen.
  std::vector<std::shared_ptr<Binding>> cells;
  bool fromCells = false;
  // For a record with such elements: the bindings its other fields' buffers
  // came from, and whether an element may view one of those buffers, as
  // after `r.ls.[0] <- r.data`.
  std::vector<std::shared_ptr<Binding>> buffers;
  bool viewsSelf = false;
  // A buffer borrowed with a result type that lets it be written,
  // `borrowed(m) out mutable [u8]`.
  bool writable = false;
  // A `with_arena`'s arena, which lends its own memory (#70).
  bool arena = false;
  // A local array with storage of its own in the function's frame: a
  // slice of it is lent from it, so the slice cannot outlive the frame
  // (#960).
  bool frame = false;
  // The hidden scrutinee of a record `match` that took apart a value
  // owning its slices, such as a lease: the arm owns the fields, so a
  // slice read from it is lent from what the value was lent from.
  bool taken = false;
  // A lambda's closure, which borrows what it captures (ADR 0044).
  bool closure = false;
  // A mutable function reference's arrow, which every function bound to
  // it is checked against (ADR 0071).
  const Node *arrowType = nullptr;
  // Its referenced captures: each field, and the variable that sees the
  // field's value after each call.
  std::vector<std::pair<std::string, std::shared_ptr<Binding>>> refs;
  // For such a closure, what it may write: the type of each capture it does
  // not only borrow, and what that is lent from. Null where it is not known.
  using Written =
      std::vector<std::pair<Type, std::vector<std::shared_ptr<Binding>>>>;
  std::shared_ptr<const Written> written;
  // A region (ADR 0042, step 2): what a parameter whose type mentions it
  // borrows from, outside the function.
  bool region = false;
  // For a region with no name, the parameter whose type holds it, as `v`
  // in `(v : borrowed vec u8)`.
  std::string regionOf;
  // A local's scope, the body of its `let`: a loan it holds ends at its
  // last use there (ADR 0042).
  const syntax::Node *scope = nullptr;
  // A `let spec` local or a spec parameter (ADR 0058): code may write it,
  // and only contracts, invariants, asserts and lemma calls may read it.
  bool spec = false;
  // `(@keeps m : inout mutable t)`: no buffer it holds may be replaced, so
  // its caller's loans from it survive the call (ADR 0103).
  bool keeps = false;
  // `(xs : [t; r])`: the range parameter whose positions index it, so
  // `xs.[k]` is its cell `k - r.lo` (ADR 0086).
  std::shared_ptr<Binding> over;
  // `let r = m.[k]`: the container and key a ref was lent for, which
  // `r <- y` passes to the container's `set` (ADR 0103).
  const syntax::Node *refMap = nullptr;
  const syntax::Node *refKey = nullptr;
  // A pattern's `borrowed` or `inout` binder (ADR 0112, section 2): a ref
  // to an element of its lender, in place, which it may not consume.
  std::string refMode;
  // Such a binder's loans of the places it refers through, where all that
  // the source holds is from `program`. They keep the source as it is while
  // the binder is used, and a value read from the binder does not carry them:
  // it borrows what it would if read from the source itself.
  std::vector<std::shared_ptr<Binding>> refPlaces;
};
using BindingPtr = std::shared_ptr<Binding>;

inline std::string plural(size_t n, const std::string &word) {
  return cat(n, " ", word, (n == 1 ? "" : "s"));
}

inline bool isLiteral(const Node &n) {
  auto lit = [](const Node &k) {
    return k.kind == NodeKind::IntLit || k.kind == NodeKind::FloatLit;
  };
  return lit(n) ||
         (n.kind == NodeKind::Neg && n.kids.size() == 1 && lit(*n.kids[0]));
}

// A literal with a decimal point or an exponent, such as `0.5` or `1.0e3`,
// as an exact rational in lowest terms: "n" or "n/d". Null if malformed.
inline std::optional<std::string> realLiteral(llvm::StringRef text,
                                              bool negate) {
  std::string digits;
  int exp10 = 0;
  size_t i = 0;
  bool point = false;
  for (; i < text.size(); ++i) {
    char c = text[i];
    if (syntax::isDigitSeparator(c))
      continue;
    if (c == '.') {
      if (point)
        return std::nullopt;
      point = true;
      continue;
    }
    if (c < '0' || c > '9')
      break;
    digits.push_back(c);
    if (point)
      --exp10;
  }
  if (i < text.size() && (text[i] == 'e' || text[i] == 'E')) {
    int e = 0;
    if (text.substr(i + 1).getAsInteger(10, e))
      return std::nullopt;
    if (e > 4000 || e < -4000)
      return std::nullopt;
    exp10 += e;
  } else if (i != text.size()) {
    return std::nullopt;
  }
  if (digits.empty())
    return std::nullopt;
  unsigned bits =
      64 + static_cast<unsigned>(digits.size() * 4 + std::abs(exp10) * 4);
  llvm::APInt num(bits, digits, 10), den(bits, 1);
  llvm::APInt ten(bits, 10);
  for (; exp10 > 0; --exp10)
    num *= ten;
  for (; exp10 < 0; ++exp10)
    den *= ten;
  if (!num.isZero()) {
    llvm::APInt g = llvm::APIntOps::GreatestCommonDivisor(num, den);
    num = num.udiv(g);
    den = den.udiv(g);
  } else {
    den = llvm::APInt(bits, 1);
  }
  std::string out =
      (negate && !num.isZero() ? "-" : "") + llvm::toString(num, 10, false);
  if (!den.isOne())
    out += cat("/", llvm::toString(den, 10, false));
  return out;
}

inline bool isComparison(const std::string &op) {
  return op == "=" || op == "<>" || op == "<" || op == "<=" || op == ">" ||
         op == ">=";
}

// The operator a core builtin stands for (src/syntax/Prelude.cpp), or null.
inline const char *builtinOperator(const std::string &name) {
  static const std::map<std::string, const char *> ops = {
      {"add", "+"},
      {"sub", "-"},
      {"add_sat", "+|"},
      {"sub_sat", "-|"},
      {"mul", "*"},
      {"div", "/"},
      {"rem", "%"},
      {"eq", "="},
      {"ne", "<>"},
      {"lt", "<"},
      {"gt", ">"},
      {"le", "<="},
      {"ge", ">="},
      {"and", "&&"},
      {"or", "||"},
      {"implies", "==>"},
      {"iff", "<==>"},
      {"band", "&"},
      {"bor", "|"},
      {"bxor", "^"},
      {"shl", "<<"},
      {"shr", ">>"},
      {"join_literals", "++"},
  };
  auto it = ops.find(name);
  return it == ops.end() ? nullptr : it->second;
}

inline bool isLogic(const std::string &op) {
  return op == "&&" || op == "||" || op == "==>" || op == "<==>";
}

inline bool isArith(const std::string &op) {
  return op == "+" || op == "-" || op == "*" || op == "/" || op == "%" ||
         op == "mod" || op == "+|" || op == "-|" || op == "&" || op == "|" ||
         op == "^" || op == "<<" || op == ">>";
}

inline bool isShift(const std::string &op) { return op == "<<" || op == ">>"; }

// Every name assigned with `x <- ...` inside `n`.
inline void collectAssigned(const Node &root, std::set<std::string> &out) {
  // Its own stack: an operand can be a chain of thousands of operators.
  std::vector<const Node *> todo{&root};
  while (!todo.empty()) {
    const Node &n = *todo.back();
    todo.pop_back();
    if (n.kind == NodeKind::Assign && !n.kids.empty()) {
      const Node &place = *n.kids[0];
      if (place.kind == NodeKind::Name)
        out.insert(place.text);
      // `p.r <- v` rebinds the record `p`.
      if (place.kind == NodeKind::Field && !place.kids.empty() &&
          place.kids[0]->kind == NodeKind::Name)
        out.insert(place.kids[0]->text);
    }
    for (const syntax::NodePtr &k : n.kids)
      todo.push_back(k.get());
  }
}

// A concrete instantiation of a generic type that carries a `with` theory
// clause (ADR 0088, section 3): `simd f32 4` records {"simd", {"f32", "4"}}.
struct TypeTheoryReq {
  std::string generic;
  std::vector<std::string> args;
  std::vector<bool> isValue;
  syntax::SourceLoc at;
};

// The flag of a `moved` test that a loop is given for a static its calls
// reach (Gen::prepareStatics).
inline constexpr const char *kHeldState = "held";

// Makes the goals that each guarded step a contract applies is applied under
// its guard, where no call that the verifier walks has one (Guards.cpp).
void askGuards(mlir::ModuleOp module);

class Gen {
public:
  Gen(mlir::MLIRContext &ctx, std::string_view filename,
      syntax::Diagnostics &diags, const Options &options)
      : options_(options), ctx_(ctx), b_(&ctx),
        file_(mlir::StringAttr::get(&ctx, filename)), diags_(diags),
        types_(ctx, diags), interp_([](const std::string &) { return true; }) {}

  void setTheoryInfo(TheoryInfo info) { theoryInfo_ = std::move(info); }
  void setTypeTheoryRequests(std::vector<TypeTheoryReq> *reqs) {
    discoveredTypeTheories_ = reqs;
  }

  // Whether `sig` is a constant of the built-in theory `Target`, such as
  // `Target.page_size`, which code may use as a value (ADR 0049). Proofs
  // see only the axioms about it, outside `@target`.
  bool isTargetValue(const sema::FuncSig &sig) const {
    return sig.item && sig.params.empty() &&
           llvm::StringRef(sig.name).starts_with("Target.") &&
           hasFlag(*sig.item, "abstract") &&
           theoryInfo_.modelled.count("Target");
  }
  void setRegionInfo(RegionInfo info) { regionInfo_ = std::move(info); }
  // The invariants of the module's states and statics with the names of
  // theories' functions resolved, by `state s` and `family f` (#2415).
  void setStateInvariants(
      std::map<std::string, std::shared_ptr<syntax::Node>> resolved) {
    stateInvariants_ = std::move(resolved);
  }
  // Whether the file is marked `@trusted` (ADR 0023): only then may it use
  // `assume`.
  void setTrusted(bool trusted) { trusted_ = trusted; }

  // A function's symbol, and which of its parameters.
  using Argument = std::pair<std::string, unsigned>;
  // Whether `run` met calls that may keep an argument, and that it could not
  // tell yet, since their functions came later. Then what it made is not to
  // be used, and a run that is given the answers makes it again.
  bool leftKeptOpen() const { return !openKept_.empty(); }
  // Whether a call keeps an argument, and where it does not, the marks of other
  // modules' functions, worked out by piac, that say so.
  struct Keeps {
    bool kept = false;
    std::set<Argument> by;
  };
  std::map<Argument, Keeps> settleKept();
  void setKnownKept(std::map<Argument, Keeps> known) {
    knownKept_ = std::move(known);
  }

  mlir::OwningOpRef<mlir::ModuleOp> run(const Node &program);

private:
  void declareDatatypes();

  // --- helpers --------------------------------------------------------

  // `OpTy::create(builder, ...)` replaced `builder.create<OpTy>(...)` in
  // LLVM 21; the second still works but is deprecated.
  template <typename OpTy, typename... Args>
  OpTy create(Location l, Args &&...args) {
#if LLVM_VERSION_MAJOR >= 21
    auto op = OpTy::create(b_, l, std::forward<Args>(args)...);
#else
    auto op = b_.create<OpTy>(l, std::forward<Args>(args)...);
#endif
    // Every op of a spread's body that reaches a buffer is checked once the
    // body is known (checkSpreadAccesses).
    if constexpr (std::is_same_v<OpTy, LoadOp> ||
                  std::is_same_v<OpTy, StoreOp> ||
                  std::is_same_v<OpTy, CopyOp> ||
                  std::is_same_v<OpTy, mlir::func::CallOp>)
      noteSpreadAccess(op);
    // So is every op of code that may run beside a task (checkTaskCells).
    if constexpr (std::is_same_v<OpTy, LoadOp> ||
                  std::is_same_v<OpTy, StoreOp> ||
                  std::is_same_v<OpTy, CopyOp> ||
                  std::is_same_v<OpTy, mlir::func::CallOp> ||
                  std::is_same_v<OpTy, mlir::func::CallIndirectOp> ||
                  std::is_same_v<OpTy, BoxCallOp>)
      noteTaskAccess(op);
    return op;
  }

  Location loc(const Node &n) { return loc(n.loc); }

  Location loc(const syntax::SourceLoc &l);

  R fail(const Node &n, std::string message);

  Type boolType() { return types_.boolType(); }
  Type unitType() { return types_.unitType(); }
  bool isUnit(Type t) { return types_.isUnit(t); }
  bool isBool(Type t) { return t && t.isInteger(1); }
  TV unit() { return {Value(), unitType()}; }

  Value argument(const TV &v, const Node &n);

  std::string typeName(Type t) { return sema::typeName(t); }
  // Where each function's added static invariants are written, as
  // "file:first:last" lines, for an instance of a generic from a module
  // other than the static's, or its copy in another proof: the verifier
  // leaves their calls out when it matches either to the generic's proof
  // (setStaticSpans).
  std::map<std::string, std::vector<std::string>> staticSpans_;

  void setStaticSpans(mlir::func::FuncOp fn, const std::string &name);

  std::string spanOf(const Node &p);

  // Spec-only state in code (ADR 0041): a value whose type is spec-only
  // (`int`, `real` or a theory's sort), or a record holding one. The
  // verifier sees it and codegen erases it. A buffer of records is one
  // buffer per field, so a spec-only field of its elements is a buffer
  // codegen erases, as `box`'s state is in a `vec (box t)`, and so is one
  // in a buffer nested in an element. A buffer whose elements are wholly
  // spec-only cannot be, since its length is in code.
  static bool isSpecScalar(Type t) {
    return mlir::isa_and_nonnull<UnboundedIntType, RealType, SortType,
                                 NamesType>(t);
  }
  static bool hasCodeLeaf(Type t);
  static Type specInElement(Type e);
  static Type specInBuffer(Type t);
  std::string specInBufferMessage(Type t);

  // The spec-only `int` and `real` (ADR 0036).
  static bool isExact(Type t) {
    return mlir::isa_and_nonnull<UnboundedIntType, RealType>(t);
  }
  TV exactConst(Location l, Type t, const std::string &value) {
    return TV{create<ExactConstantOp>(l, t, b_.getStringAttr(value)), t};
  }

  std::string specOnlyMessage(Type t);

  static std::string specReadMessage(const Binding &b);

  IntType join(IntType a, IntType b);

  R coerce(const TV &v, Type target, const Node &at);

  bool inErrorSet(Type member, Type set) const;

  R widenError(const TV &v, Type set, const Node &at);

  Value boolConst(Location l, bool v) {
    return create<mlir::arith::ConstantOp>(l, b_.getBoolAttr(v));
  }

  Value implies(Location l, Value a, Value c);

  Value cmp(Location l, CmpPredicate p, Value a, Value c);

  Value toIndex(Location l, Value v) {
    return create<ToIndexOp>(l, b_.getIndexType(), v);
  }

  Value loopBound(Location l, Value v);

  // Cost bounds (ADR 0062): the counters that the function being generated
  // bounds, each with its clause, its bound at the parameters' entry values
  // and the local that `spent c` reads.
  struct Counter {
    std::string name;
    const Node *clause;
    Value bound;
    BindingPtr spent;
    // A function parameter that stays a value, an object or the stand-in
    // of a generic proof: its events are its applications.
    bool param = false;
    // A bound written with `old` reads the parameters at the return, as an
    // ensures does, and `old` at entry: a potential (ADR 0062, step 4).
    // `bound` is then made at the return.
    bool atExit = false;
    // `costs stack <= e` (ADR 0119): a peak, so it has no `spent`. Each
    // call site is a goal of its own, unless `e` is a number, which only
    // the object's frame sizes can meet (src/codegen/StackCheck.h).
    bool peak = false;
    bool inObject = false;
  };
  std::vector<Counter> costs_;
  std::string costSymbol_; // the function they belong to
  bool spentOk_ = false;   // in a loop invariant, an assert or a lemma call
  // The verifier reads this function's counters as `Pia.Math.Cost.sadd`
  // (addCost): it never reads `spent`.
  bool costSadd_ = false;
  // Stack bounds (ADR 0119). `stackSelf_` is the function whose bound is
  // being read at a call, which `frame f` may name; the rest is what
  // resolveStacks checks once every function is made.
  const sema::FuncSig *stackSelf_ = nullptr;
  std::vector<std::pair<std::string, const Node *>> stackLimits_,
      contractLimits_;
  std::vector<std::tuple<std::string, std::string, syntax::SourceLoc>>
      stackCallees_;
  std::set<std::string> closed_;
  // The call each inferred bound's constant stands for, for its error.
  std::map<mlir::Operation *, syntax::SourceLoc> costSites_;

  // --- scopes ---------------------------------------------------------

  void pushScope() { scopes_.emplace_back(); }
  void popScope() { scopes_.pop_back(); }

  BindingPtr bind(const std::string &name, Value v, Type t, bool isMutable);

  static bool frameFunction(const sema::FuncSig &sig);

  bool ownFunction(const std::string &name);

  bool isRequirementName(const std::string &name);

  bool checkFresh(const std::string &name, syntax::SourceLoc at);

  std::string primed(const std::string &name);

  BindingPtr lookup(const std::string &name);

  std::vector<BindingPtr> carried(std::initializer_list<const Node *> nodes);

  // The names whose bindings `collectWrites` reads.
  // `carried` runs at every `if` and loop, so it walks nested code once per
  // level, and a lookup searches every scope out to the function's: each
  // name is looked up once per walk, not once per use (#851).
  struct Pending {
    // Assigned locals not bound in the walk: a ref or spot's container.
    std::set<std::string> refMaps;
    // Arguments that may be closures: what a closure writes.
    std::set<std::string> closures;
    // Calls by the name they call: a local's `apply` says what they write.
    std::map<std::string, std::vector<const Node *>> calls;
  };

  void resolve(const Pending &pending, std::set<std::string> &out);

  void collectWrites(const Node &root, std::set<std::string> &out,
                     Pending &pending);

  void collectCall(const Node &n,
                   std::map<std::string, std::vector<size_t>> &byCallee,
                   std::set<std::string> &out, Pending &pending);

  std::vector<size_t> threadedArgs(const std::string &name);

  static llvm::SmallVector<Value> values(const std::vector<BindingPtr> &bs);

  void setValues(const std::vector<BindingPtr> &bs, mlir::ValueRange vs);

  static void restoreValues(const std::vector<BindingPtr> &bs,
                            mlir::ValueRange vs);

  std::vector<mlir::Attribute> debugSets_; // this function's `debugSet`s
  const Node *debugRegion_ = nullptr;      // see DebugRegion
  mlir::Operation *debugMerge_ = nullptr;  // see debugMerged

  void debugName(Value v, llvm::StringRef name, Type t,
                 const Node *where = nullptr, const Node *init = nullptr);

  std::string debugShown(llvm::StringRef name) const;

  mlir::DictionaryAttr debugMeta(Type t);

  void debugYield(const Node &n);

  bool checkWait(const Node &n, const sema::FuncSig &sig);

  void debugSet(Value v, llvm::StringRef name, mlir::DictionaryAttr meta,
                Type t, const Node &where, bool kills);

  void debugSetPiece(Value v, const std::string &name,
                     mlir::DictionaryAttr meta, Type t,
                     llvm::SmallVectorImpl<mlir::Attribute> &pieces);

  void debugMerged(const std::vector<BindingPtr> &bs, mlir::scf::IfOp ifOp,
                   const Node &n);

  Location lastLoc(const Node &n);

  // The part of the program being generated that may not run, or run more
  // than once: a branch or a loop's body.
  struct DebugRegion {
    const Node *&region, *outer;
    DebugRegion(const Node *&region, const Node *n)
        : region(region), outer(std::exchange(region, n)) {}
    ~DebugRegion() { region = outer; }
  };

  static Location lineOf(Location at);

  bool computedHere(Value v);

  void debugPlace(Value v, llvm::StringRef name, mlir::DictionaryAttr meta,
                  Location at);

  void debugIndex(mlir::BlockArgument iv, Value named);

  void debugCases(Type t, llvm::SmallVectorImpl<mlir::NamedAttribute> &out);

  void debugPiece(Value v, const std::string &name, mlir::DictionaryAttr meta,
                  Type t);

  // --- functions ------------------------------------------------------

  void collectConstants(const Node &program);

  void collectEmbeds(const Node &program);

  Value ownArrays(Location l, Value v);

  bool makesArrays(const Node &n);

  bool holdsArray(Type t);

  // Inside `pia_test_value`: a case file's row, in a test build.
  bool rowValue_ = false;

  static bool holdsArrays(Type t, unsigned depth = 0);

  static bool constantElements(const Node &lit);

  R genLocalArray(const Node &value, ArrayType arr);

  bool isZeros(const Node &n);

  std::optional<mlir::ArrayAttr> constValues(const Node &lit, ArrayType arr);

  static bool isByte(Type t);

  mlir::ArrayAttr byteValues(llvm::StringRef text);

  R genString(const Node &n, Type expected);

  // Literals.cpp: the type `literal` (ADR 0145, section 3).
  using Texts = std::map<std::string, std::string>;
  static std::optional<std::string> literalBytes(Value v);
  R textValue(const Node &n, llvm::StringRef text, bool plain = false,
              mlir::StringAttr label = {});
  const sema::FuncSig *literalFunction(const Node &n);
  std::optional<uint64_t> literalIndex(const Node &n, const Texts *names,
                                       unsigned depth);
  std::optional<std::string>
  literalText(const Node &n, const Texts *names = nullptr, unsigned depth = 0);
  const Node &notLiteral(const Node &n);
  std::optional<std::string> needLiteral(const Node &n,
                                         const std::string &what);
  static std::string literalKey(llvm::StringRef text);
  Type literalType(llvm::StringRef text);
  static std::string textOf(Type literal);
  bool bindLiteral(const sema::FuncSig &sig, const sema::Param &p);

  struct Constant {
    ArrayType type;
    mlir::ArrayAttr values;
  };

  struct EmbedEntry {
    SliceType type;
    std::string symbol;
    int64_t length = 0;
  };

  bool isStructuralEq(const sema::FuncSig &sig) const;

  bool bindStates(const Node &item);

  const Node &resolvedInvariant(const std::string &key,
                                const Node &written) const;
  bool noBytes(const std::string &name, Type t) const;
  bool bindState(const Node &item, const sema::StateDecl &decl, bool fresh);

  bool capturedHere(const std::string &name);

  const Node *staticArgument(const Node &n, const std::string &name);

  bool bindReached(const Node &n, const sema::FuncSig &sig, size_t written);

  // Whether an element of type `elem` has a slot state, `moved s.[i]`
  // (#1227): it is linear or something is dropped with it, and it owns no
  // slices.
  bool hasSlotState(Type elem) {
    return elem && hasOneOwner(elem) && !ownsSlices(elem);
  }

  // Whether the slot of a state of type `elem` has one. The verifier keeps a
  // slot's state on the element's first leaf, as the tag of a variant, even
  // where the element owns slices; one that starts with a slice says it by
  // that slice's length alone (#2053).
  bool stateHasSlot(Type elem) {
    if (!elem || !hasOneOwner(elem))
      return false;
    Type leaf = firstLeaf(elem);
    return !leaf || !mlir::isa<SliceType>(leaf);
  }

  // The first field of `t` that is no record, or null if it has none.
  static Type firstLeaf(Type t);

  // Whether `t` is a fixed array whose elements have one owner each. It is
  // only ever a local's own storage: its slots are filled and emptied one at
  // a time, and it is never copied or moved whole (#1986).
  bool ownerArray(Type t) {
    auto a = mlir::dyn_cast_or_null<ArrayType>(t);
    return a &&
           (hasOneOwner(a.getElementType()) || ownerArray(a.getElementType()));
  }

  R genSlotsEnd(const Node &n);

  void slotTaken(const Node &place, const Node &at, bool taken);

  std::string ownerArrayMessage(Type t);

  // Whether an array literal being generated is a `let`'s own storage.
  bool letStorage_ = false;

  // Whether what is read from a slot is what a scope's end drops, so the
  // array need not be `mutable`.
  bool dropsSlots_ = false;

  std::vector<size_t> heldStates(const sema::FuncSig &sig);

  void holdInLoops(mlir::func::FuncOp fn, const Node &item,
                   const sema::FuncSig &sig);

  Value stateHeld(const Node &at, Value buf);

  bool assumeStateHeld(const Node &at, Value buf, Type bufType, bool held);

  // --- Statics of generic types (ADR 0120, section 2) -------------------
  // One state per instance, `box.cache u8` apart from `box.cache node`.
  // A use is a Name flagged `static_ref` (sema::moduleState); a function's
  // copy names each instance's buffer by its key, `box.cache<u8>`.
  using StaticInstance = Options::StaticFootprints::Instance;

  std::string staticKey(const StaticInstance &i);

  const sema::StaticFamily *staticFamily(const std::string &n) const;
  // Whether each thread has its own of the state, or the instance of a
  // generic type's static, whose buffer is the parameter `key`.
  bool perThread(const std::string &key) const;
  bool lockedState(const std::string &key) const;
  // Whether tasks share the state, and each takes only the steps of a side that
  // it holds (ADR 0144, section 4).
  bool sidedState(const std::string &key) const;

  static bool hasStaticRef(const Node &n);

  static bool isStateEntry(const Node &item);
  // The function that steps a task's frame. The task runs where its caller
  // cannot say what it does to a static, and is stopped while others change
  // it, so the step binds the statics the task's code takes (#78).
  static bool stepsTask(const Node &item) { return hasFlag(item, "task_next"); }
  // What a REPL session enters itself: an expression, or a state's initial
  // value. It binds the statics it reaches, as an entry wrapper does, and
  // takes the states, which are the session's.
  static bool isSessionEntry(const Node &item) {
    return item.flags.find("session_entry") != std::string::npos;
  }

  void noteApplied(Type t);

  Type typeNow(Type t);

  bool nameInstances(syntax::NodePtr &n,
                     std::map<std::string, StaticInstance> &found);

  static void assignedInstances(const Node &n,
                                const std::map<std::string, StaticInstance> &in,
                                std::set<std::string> &out);

  syntax::NodePtr instanceInvariant(const sema::StaticFamily &f,
                                    const std::string &key);

  bool constantLeaves(const Node &e, Type t,
                      llvm::SmallVectorImpl<int64_t> &out);

  const Node &familyType(const sema::StaticFamily &f);

  Type instanceType(const sema::StaticFamily &f, const StaticInstance &inst);

  bool reachesStatics(const sema::FuncSig &sig) const;

  Type stateType(const sema::StateDecl &d);

  void ensureStaticParams(const sema::FuncSig &csig);

  bool prepareStatics(sema::FuncSig &sig,
                      std::map<std::string, StaticInstance> &entry);

  static const Node *resultAttr(const Node *item, llvm::StringRef name);

  static bool saysReenters(const Node *item);

  void noteReenters();

  bool shareStatics(const Node &n, const sema::FuncSig &sig, bool after);

  bool bindInstances(const Node &item,
                     const std::map<std::string, StaticInstance> &insts);

  void genFunction(const std::string &name);

  // --- cost bounds (ADR 0062) -------------------------------------------

  // What `spent c` counts in: a usize, not an `int`. Z3 relates an `int`
  // to a loop's machine integers through bv2int, which times out even on
  // `spent = int i` (docs/verifier.md, "Cost bounds").
  Type counterType() { return types_.usize(); }

  Value counterConst(Location l, uint64_t v);

  Value exactWrap(mlir::Operation *op);

  Value addCost(Location l, Value spent, Value k);

  static const Node *costClause(const sema::FuncSig &sig,
                                llvm::StringRef counter);

  static bool hasMeasure(const sema::FuncSig &sig);

  R genBound(const Node &e, llvm::StringRef counter);

  bool genCostClauses(const Node &contracts, bool ghost);

  static bool isEventCounter(llvm::StringRef counter) {
    return counter == "iterations" || counter == "calls";
  }

  bool isCounter(const std::string &name);

  bool isCountedFunction(const std::string &name);

  bool isParamCounter(const std::string &name);

  static bool isApplication(const sema::FuncSig &sig);

  static bool mayHold(Value v, Value p, unsigned depth = 0);

  bool isWrapper(const std::string &symbol) const;

  bool isTransparent(const std::string &symbol) const;

  // Whether `f`'s calls go to code its caller does not see: through a
  // function reference, or through a box.
  static bool callsThrough(mlir::Operation *op) {
    return mlir::isa<mlir::func::CallIndirectOp, BoxCallOp, BoxDropOp>(op);
  }

  static bool isEvent(const sema::FuncSig &sig, const std::string &counter);

  bool mayReach(mlir::Region &r, const std::string &counter,
                std::set<std::string> &seen);

  bool mayReach(const std::string &symbol, const std::string &counter,
                std::set<std::string> &seen);

  // --- stack bounds (ADR 0119, section 2) --------------------------------
  //
  // `costs stack <= e` bounds the bytes from the function's entry to the
  // deepest point below it, its own frame included. `frame f`, the bytes
  // of f's frame, is a constant the proof knows only the range of, and
  // the object gives it (src/codegen/StackCheck.h).

  // Whether a clause's counter is the stack. A module that has a function,
  // a parameter or a requirement called `stack` goes on counting its calls.
  bool isStackCounter(const std::string &name) {
    return name == "stack" && !isCountedFunction(name) && !isParamCounter(name);
  }

  mlir::func::FuncOp stackFunction();

  // The function that proves a definition or an instance honours the bound
  // of its interface or concept: it calls it once and has no frame itself.
  bool provesContract() const {
    return llvm::StringRef(costSymbol_).ends_with(".contract");
  }

  static std::optional<uint64_t> provedStack(const sema::FuncSig &sig);

  bool genStackLimit(const Node &clause);

  Value stackConstant(Location l, const std::string &symbol);

  bool cannotSuspend(Type t, unsigned depth = 0);

  bool runsApart(const sema::FuncSig &sig);

  bool takesNoCode(const sema::FuncSig &sig);
  // Whether it is lent a value that a task waits with (`@waits`), to write.
  bool mayWait(const sema::FuncSig &sig);

  static std::optional<uint64_t> foreignStack(const sema::FuncSig &sig);

  static std::optional<uint64_t> framePromise(const sema::FuncSig &sig);
  static std::optional<uint64_t> entryFrame(const Node &entry);
  static const Node *attributeOf(const Node &attrs, std::string_view name);
  static std::optional<uint64_t> frameBytes(const Node &a);

  Value stackDepth(const Node &n, const sema::FuncSig &sig);

  R genFrame(const Node &n);

  void genStackGoal(const Counter &k, Location l, Value below,
                    const std::string &where);

  bool genStackCall(const Node &n, const Counter &k, const sema::FuncSig &sig,
                    llvm::ArrayRef<Value> operands, mlir::Operation *call);

  bool isErasedCallee(mlir::func::FuncOp callee);

  bool stackCloses(const std::string &symbol, std::set<std::string> &visiting,
                   std::string &why);

  void resolveStacks();

  void genCostGoal(const Counter &k);

  void countIteration(Location l);

  bool countCall(const Node &n, const sema::FuncSig &sig,
                 llvm::ArrayRef<Value> operands, mlir::Operation *call);

  std::string sourceName(const std::string &symbol);

  std::optional<Value>
  boundAt(const Node &n, const Node &clause, const sema::FuncSig &sig,
          llvm::ArrayRef<Value> operands, mlir::Operation *call,
          const Node *written = nullptr,
          const std::vector<std::pair<std::string, Value>> *paths = nullptr,
          bool raw = false);

  bool contractNamesCost(const sema::FuncSig &sig) const;

  static bool namesCost(const Node &bound, const sema::FuncSig &sig);

  bool namesCostThrough(const Node &bound, const sema::FuncSig &sig) const;
  bool namesCostThrough(const Node &bound, const sema::FuncSig &sig,
                        std::set<const Node *> &seen) const;

  static bool costArithmetic(const Node &e);

  static bool sameNode(const Node &a, const Node &b);

  static void costInputs(const Node &e, const sema::FuncSig &sig,
                         std::vector<const Node *> &inputs);

  static void renameInputs(Node &e, const std::vector<const Node *> &inputs);

  bool isPromised(const sema::FuncSig &sig) const;

  std::optional<Value> unstatedCost(const Node &n, const sema::FuncSig &sig,
                                    const std::string &counter,
                                    llvm::ArrayRef<Value> operands,
                                    mlir::Operation *at);

  std::optional<Value> namedCost(const Node &n, const sema::FuncSig &sig,
                                 const std::string &counter,
                                 llvm::ArrayRef<Value> operands,
                                 mlir::Operation *at = nullptr);

  static void markCostBound(Value v);

  std::optional<uint64_t> inferredCost(const std::string &symbol,
                                       const std::string &counter,
                                       std::set<std::string> &visiting,
                                       std::string &why);

  static uint64_t satAdd(uint64_t a, uint64_t b) {
    return a > UINT64_MAX - b ? UINT64_MAX : a + b;
  }

  std::optional<uint64_t> regionCost(mlir::Region &r,
                                     const std::string &counter,
                                     std::set<std::string> &visiting,
                                     std::string &why);

  void resolveCosts();

  void genImport(const Node &item, const sema::FuncSig &sig,
                 mlir::func::FuncOp fn);

  bool refined(Type t);

  // The refined records an instance's type arguments are or hold in their
  // fields. What they say holds of any value of the type parameter, which a
  // generic's body only passes on, so its proof covers it.
  std::set<const void *> argRecords_;
  void noteArgRecords(Type t);

  void markArgCalls(mlir::Operation *before);

  std::pair<Value, Type> shapeConstant(Location l,
                                       llvm::ArrayRef<llvm::APInt> extents);

  // With `facts`, what the type says is added there, for a quantifier's
  // range, and no contract clause is made.
  bool refine(Value v, Type t, bool ensures, Value absent = {},
              bool loop = false, llvm::SmallVectorImpl<Value> *facts = nullptr);

  // `refined`, with the elements of fixed arrays counted too.
  bool holdsRefined(Type t);
  Value allOf(Location l, llvm::ArrayRef<Value> facts);
  bool typeFacts(Value v, Type t, llvm::SmallVectorImpl<Value> &facts,
                 Value absent = {});
  // Where a value of a type goes (keepsType): a buffer's slot, a recursive
  // value's payload, or memory or a payload that starts with a default.
  enum class Keep { slot, payload, made, madePayload };
  Value slotHeld(Location l, Value v);
  bool keepsType(Location l, Value v, Type t, llvm::StringRef where,
                 Keep how = Keep::slot, bool spec = false);
  bool keepsRecs(Location l, Value v, Type t, llvm::StringRef where, Keep how,
                 bool spec);
  bool keepsFacts(Location l, Value v, Type t, llvm::StringRef where, Keep how);
  bool keepsZeros(Location l, Type t);

  bool zeroCalls(Type t);

  void keepsZeroCalls(Location l, Type t);
  bool keepsDefault(Location l, Type t, llvm::ArrayRef<int64_t> leaves);
  bool quantifyRecursive(Type t);
  bool fieldRefined(RecordType rec, unsigned i,
                    llvm::function_ref<bool()> says);
  bool refinesElements(Type t);
  bool statesPayload(const std::string &name, Type payload);
  static std::string whereOf(RecType rec, const sema::Ctor &c,
                             bool own = false);

  bool keepSealed(llvm::ArrayRef<BindingPtr> vars);
  bool keepSealed(Value v, Type t);

  bool genGuard(const Node &item, const sema::FuncSig &sig,
                mlir::func::FuncOp fn);
  void genAxiom(const Node &item, const sema::FuncSig &sig);

  void genLeanLemma(const Node &item, const sema::FuncSig &sig);

  static bool hasFlag(const Node &item, llvm::StringRef flag);

  syntax::SourceLoc sourceLoc(Location l);

  static bool scalarish(mlir::Type t);
  static bool definesValue(mlir::func::FuncOp f);
  static bool definesValue(mlir::func::FuncOp f,
                           std::set<mlir::Operation *> &visiting);

  void checkGhosts();

  void checkRefutable();

  void checkModels();

  void checkAxioms();

  bool genCase(const Node &a, bool isLemma, mlir::func::FuncOp fn);

  bool genAttributes(const Node &attrs);

  // --- expressions ----------------------------------------------------

  static void spentCounters(const Node &n, std::set<std::string> &out);

  static bool lambdaReadsCost(const Node &n, bool inLambda = false);

  R genPredicate(const Node &n);

  R genSpecBody(const Node &body, Type result);

  R genContractExpr(const Node &n, Type expected, bool ownMode = false);

  // The overflow mode of arithmetic written here. A contract means exact
  // mathematics whatever the function's mode, so its arithmetic is
  // `proof`, which the verifier reads exactly, unless the contract states
  // a mode itself. Code keeps its mode wherever its value goes, even only
  // into an assert or a cost counter, so the verifier reads what it
  // computes (#1235).
  OverflowMode arithMode() const {
    return contract_ && !modeStated_ ? OverflowMode::proof : overflow_;
  }

  R genExpr(const Node &n, Type expected);

  R genExprOf(const Node &n, Type expected);

  R genIntConst(const Node &n, const llvm::APInt &v, const std::string &suffix,
                Type expected);

  R genRealConst(const Node &n, llvm::StringRef text, bool negate,
                 Type expected);

  R genName(const Node &n, Type expected);

  std::optional<std::pair<TV, TV>> genOperands(const Node &lhs, const Node &rhs,
                                               Type expected,
                                               const std::string &op = "");

  Type rhsType(const TV &l, const Node &rhs, const std::string &op);

  // Notes that `n` is an operand, whose value an operator takes: arithmetic
  // there need not have the type its context expects (exactArithType).
  void markOperand(const Node &n) { operands_.insert(&n); }

  static bool isRangeTyped(Type t);

  // Whether arithmetic here on a value of a range type has the exact range
  // of its result (#151): code whose overflow is a goal. A contract's
  // arithmetic is exact already, and `wrap`, `saturate` and `trap` act at
  // the range they are written on.
  bool exactRanges() const {
    return !contract_ && !ghost_ && arithMode() == OverflowMode::proof;
  }

  Type exactArithType(const Node &n, llvm::StringRef mnemonic, IntType a,
                      IntType c, Type expected, unsigned shiftWidth = 0);

  Type within64(const llvm::APInt &lo, const llvm::APInt &hi, bool isSigned);

  Type exactBeside(const Node &lit, Type t, bool arith = false);

  static std::string recordOpName(const std::string &op, llvm::StringRef type);

  const sema::FuncSig *recordOpSig(const std::string &op, RecordType rt);

  std::optional<std::pair<TV, TV>> unify(TV a, TV c, const Node &n,
                                         const std::string &op, const Node &lhs,
                                         const Node &rhs);

  R genBinary(const Node &n, const std::string &op, const Node &lhsNode,
              const Node &rhsNode, Type expected);

  static Type arithOperandType(Type expected);

  R genArithChain(const Node &n, const std::string &op, const Node &lhsNode,
                  const Node &rhsNode, Type expected);

  R genArith(const Node &n, const std::string &op, TV first, TV second,
             const Node &lhsNode, const Node &rhsNode, Type expected);

  static llvm::StringRef arithMnemonic(const std::string &op);

  Value createArith(Location l, const std::string &op, Type t, Value a,
                    Value c);

  // --- floats (M11; ADR 0004, ADR 0012) ----------------------------------
  //
  // f32 and f64 are IEEE 754 binary32 and binary64, strict by default: each
  // operation is one correctly rounded arith op with no fast-math flags, so
  // codegen neither reassociates nor contracts, and never flushes
  // subnormals. No float operation raises a goal: overflow is an infinity
  // and 0/0 a NaN, as IEEE defines them. The verifier's real-valued
  // encoding of them is ADR 0038's step 1.

  static bool isFloat(Type t) {
    return mlir::isa_and_nonnull<mlir::FloatType>(t);
  }

  Type floatSuffix(llvm::StringRef text);

  R genFloatConst(const Node &n, llvm::StringRef text, bool negate, Type t);

  std::optional<std::pair<mlir::StringAttr, Type>> distinctField(Type t);

  std::optional<TV> unwrapDistinct(Location l, const TV &v, bool wantFloat);

  std::optional<R> genDistinctMake(const Node &n, const std::string &name,
                                   Type expected);

  // A type whose arithmetic `@fp` licenses (ADR 0012): its record, its
  // float field, and the fast-math flags its operations carry.
  struct FloatLicence {
    RecordType record;
    Type field;
    mlir::arith::FastMathFlags flags;
  };
  std::optional<FloatLicence> floatLicence(Type t);
  std::optional<FloatLicence> floatLicence(Type a, Type c);

  std::optional<TV> licensedOperand(const Node &n, const std::string &op,
                                    const FloatLicence &lic, const TV &v);

  R genLicensedArith(const Node &n, const std::string &op,
                     const FloatLicence &lic, TV a, TV c);

  R genFloatArith(const Node &n, const std::string &op, TV a, TV c);

  R genFloatCmp(const Node &n, const std::string &op, TV a, TV c);

  static std::string floatMixHint(Type a, Type c);

  R genExactArith(const Node &n, const std::string &op, TV lhs, TV rhs,
                  const Node &lhsNode, const Node &rhsNode);

  R genToFloat(const Node &n, const std::string &to, const Node &arg);

  R genFromFloat(const Node &n, const std::string &to, const Node &arg);

  // The unsigned integer of a float's width: u32 for f32, u64 for f64.
  Type bitsOf(Type f) {
    return types_.builtin(f.getIntOrFloatBitWidth() == 32 ? "u32" : "u64");
  }

  R genFloatBits(const Node &n, const std::string &fn, const Node &arg,
                 Type expected);

  R genExactConversion(const Node &n, const std::string &to, const Node &arg);

  R genShift(const Node &n, const std::string &op, TV lhs, TV rhs,
             const Node &lhsNode, Type expected);

  Type instanceFor(const std::string &name, Type expected);

  const sema::Ctor *ctorFor(const Node &at, const std::string &name,
                            Type expected, std::optional<Type> payload);

  void shownVariants(Type t, std::set<std::string> &seen,
                     llvm::SmallVectorImpl<mlir::NamedAttribute> &out);

  R genCtor(const Node &n, const sema::Ctor &c, std::optional<TV> payload);

  std::optional<unsigned> oneAddressTag(Type t);

  mlir::DenseI64ArrayAttr oneAddresses(Type t);

  bool elementsLendToWrite(Type t, unsigned depth = 0);
  mlir::DenseI64ArrayAttr mayWriteLeaves(const sema::Param &p);

  const Node &asGiven(const Node &clause, const sema::FuncSig &sig);

  Value placeholderReference(Location l, mlir::FunctionType ft);

  Value defaultValue(Location l, Type t);
  Value makeRec(Location l, RecType rec, llvm::StringRef ctor,
                mlir::ValueRange payload);
  Value fromLeaves(Location l, Type t, llvm::ArrayRef<int64_t> &leaves,
                   llvm::SmallVectorImpl<Value> *made = nullptr);
  llvm::SmallVector<int64_t> startingLeaves(Location l, Type t);
  // The recursive types defaultValue is making a value of.
  llvm::DenseSet<Type> defaulting_;

  R genMatch(const Node &n, Type expected);

  bool temporary(const Node &n);

  R withOwned(const Node &n, const TV &s, Type expected);

  R genRecordMatch(const Node &n, const TV &s, RecordType rt, Type expected);

  // A name a record pattern binds: the field path it reads from the matched
  // value, and the type written on it, if any.
  struct RecordBind {
    std::string name;
    std::vector<std::string> path;
    const Node *type = nullptr;
    syntax::SourceLoc at;
    std::string mode; // "", "moved", "borrowed" or "inout"
    Type elem;        // the type of what it binds
  };

  std::string noField(RecordType rt, const std::string &name);

  static bool isText(Type t);
  static syntax::NodePtr textTest(const std::function<syntax::NodePtr()> &value,
                                  const Node &lit);
  R genTextMatch(const Node &n, const TV &s, Type expected);
  static syntax::NodePtr literalOf(const Node &lit);

  bool recordPattern(
      const Node &p, RecordType rt, const std::vector<std::string> &path,
      bool top, std::vector<RecordBind> &binds,
      std::vector<std::pair<std::vector<std::string>, const Node *>> &tests);

  static syntax::NodePtr writtenBack(const Node &body, const Node &back,
                                     const std::string &name);

  syntax::NodePtr withArmContracts(const Node &contracts, syntax::NodePtr body);

  static syntax::NodePtr renamed(const Node &n, const std::string &from,
                                 const std::string &to);

  R genMatchBuiltin(const Node &n);

  Value tagTest(Value c);

  void passPayloadLenders(const Node &n, const Binding &b);

  R genAbort(const Node &n, Type expected);

  R genBNot(const Node &n, const Node &operand, Type expected);

  R genBitBuiltin(const Node &n, const std::string &name);

  // --- atomics (ADR 0052) ----------------------------------------------

  static bool isAtomicBuiltin(const std::string &name);

  static const char *orderName(MemoryOrder o);

  static std::string orderList(llvm::ArrayRef<MemoryOrder> orders);

  std::optional<MemoryOrder> orderOf(const Node &n, const std::string &op,
                                     llvm::ArrayRef<MemoryOrder> allowed,
                                     const char *which = "");

  static bool refinedCell(AtomicType cell);

  bool isMeasure(const TV &m, const Node &n);

  R genPlace(const Node &n);

  std::optional<std::pair<Value, AtomicType>> genCell(const Node &n,
                                                      const std::string &op);

  std::optional<Value> genCellValue(const Node &n, AtomicType cell);

  std::optional<std::pair<AtomicType, int64_t>>
  cellsStart(const sema::CellState &c);
  // A state made of atomic cells, where it is named (ADR 0132, section 9).
  R genCells(const Node &n);
  // What names the global of the instance `key` of a static.
  std::string staticSymbol(const std::string &module, const std::string &key);

  R genAtomic(const Node &n, const std::string &name, Type expected,
              std::optional<OverflowMode> mode);

  R genAtomicRmw(const Node &n, const std::string &name,
                 std::optional<OverflowMode> mode);

  R genOrderedExpr(const Node &n, Type expected);

  R genMovedExpr(const Node &n);

  R genModeExpr(const Node &n, Type expected);

  // `m` as `l op r`, when generating it would reach genBinary with `op` and
  // nothing else on the way: the infix form, or the core builtin a quote or
  // the parser wrote (`and l r`), when no local, overload, imported
  // function or constructor of that name takes the call first (see
  // genApply), and genExpr has nothing to do for it first.
  struct BinaryParts {
    std::string op;
    const Node *lhs, *rhs;
  };
  std::optional<BinaryParts> binaryParts(const Node &m);

  std::optional<std::pair<const Node *, const Node *>>
  logicOperands(const Node &m, const std::string &op);

  R genLogicChain(const Node &n, const std::string &op, const Node &lhsNode,
                  const Node &rhsNode);

  // `a ==> b ==> c` in code, which the parser nests on the right: `c` is
  // evaluated only when `a` and `b` hold, so it is `(a && b) ==> c`, a flat
  // sequence of `scf.if` like genShortCircuit's and one more for the last
  // operand. A chain nested on the left, `(a ==> b) ==> c`, as a
  // metaprogram's fold makes it, takes the value so far as each link's
  // left operand.
  template <typename Operand, typename Enter>
  R genImplies(const Node &n, const Node &lhsNode, const Node &rhsNode,
               Operand &operand, Enter &enter) {
    // The left spine under `n`'s left operand, innermost last, each link
    // with its right operand.
    std::vector<std::pair<const Node *, const Node *>> left;
    const Node *first = &lhsNode;
    while (auto inner = logicOperands(*first, "==>")) {
      enter(*first);
      left.push_back({first, inner->second});
      first = inner->first;
    }
    // The right spine: n = l0 ==> (l1 ==> (... ==> last)), each link with
    // its left operand; `n`'s own is the value of `first` and `left`.
    std::vector<std::pair<const Node *, const Node *>> right;
    const Node *last = &rhsNode;
    while (auto inner = logicOperands(*last, "==>")) {
      enter(*last);
      right.push_back({last, inner->first});
      last = inner->second;
    }
    R a = operand(*first);
    if (!a)
      return a;
    for (auto it = left.rbegin(); it != left.rend(); ++it) {
      a = genGuarded(*it->first, "==>", *a, *it->second, /*whenFalse=*/true,
                     operand);
      if (!a)
        return a;
    }
    for (auto &[link, lhs] : right) {
      a = genGuarded(*link, "==>", *a, *lhs, /*whenFalse=*/false, operand);
      if (!a)
        return a;
    }
    return genGuarded(n, "==>", *a, *last, /*whenFalse=*/true, operand);
  }

  // `a && b && c` in code: each operand after the first is evaluated only
  // when the ones before it leave the result open, so it lowers to one
  // `scf.if` per operand, in sequence: `t = if a then b else false`, then
  // `if t then c else false`. That is the same as nesting the ifs, which
  // the parser's right-nested chain would give, since `&&` and `||` are
  // associative, but keeps every pass after this one as flat as the source.
  template <typename Operand, typename Enter>
  R genShortCircuit(const Node &n, const std::string &op, const Node &lhsNode,
                    const Node &rhsNode, Operand &operand, Enter &enter) {
    // The operands in order, each with the link before it.
    std::vector<std::pair<const Node *, const Node *>> leaves;
    std::vector<std::pair<const Node *, const Node *>> todo{
        {&rhsNode, &n}, {&lhsNode, nullptr}};
    while (!todo.empty()) {
      auto [e, before] = todo.back();
      todo.pop_back();
      if (auto inner = logicOperands(*e, op)) {
        enter(*e);
        todo.push_back({inner->second, e});
        todo.push_back({inner->first, before});
        continue;
      }
      leaves.push_back({e, before});
    }
    R a = operand(*leaves[0].first);
    if (!a)
      return a;
    for (size_t i = 1; i < leaves.size(); ++i) {
      // && : if a then rhs else false;  || : if a then true else rhs.
      if (op == "&&")
        a = genGuarded(*leaves[i].second, op, *a, *leaves[i].first,
                       /*whenFalse=*/false, operand);
      else
        a = genGuarded(*leaves[i].second, op, *a, *leaves[i].first,
                       /*whenFalse=*/true, operand, /*rhsWhen=*/false);
      if (!a)
        return a;
    }
    return a;
  }

  // `if a then rhs else whenFalse` at `link`, or with `rhsWhen` false, `if
  // a then true else rhs`: one short-circuit step of `op`.
  template <typename Operand>
  R genGuarded(const Node &link, const std::string &op, TV a, const Node &rhs,
               bool whenFalse, Operand &operand, bool rhsWhen = true) {
    Location l = loc(link);
    auto rhsBlock = std::make_unique<Block>();
    auto constBlock = std::make_unique<Block>();
    // The right operand runs on one path only, so what it writes comes out
    // of the `scf.if` with its value, as from an `if` branch: the locals it
    // assigns, the variables it passes to an `inout` parameter (#865), and
    // what a function with a cost clause spends (ADR 0062). On the other
    // path they keep their values from before.
    std::vector<BindingPtr> spent = carried({&rhs});
    llvm::SmallVector<Value> before = values(spent);
    {
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointToEnd(rhsBlock.get());
      DebugRegion region(debugRegion_, &rhs);
      R c = operand(rhs);
      if (!c)
        return c;
      llvm::SmallVector<Value> yields{c->value};
      yields.append(values(spent));
      create<mlir::scf::YieldOp>(l, yields);
      restoreValues(spent, before);
      b_.setInsertionPointToEnd(constBlock.get());
      Value k = boolConst(l, rhsWhen ? whenFalse : true);
      yields = {k};
      yields.append(before.begin(), before.end());
      create<mlir::scf::YieldOp>(l, yields);
    }
    llvm::SmallVector<Type> types{boolType()};
    for (const BindingPtr &b : spent)
      types.push_back(b->type);
    auto ifOp = makeIf(l, types, a.value,
                       rhsWhen ? std::move(rhsBlock) : std::move(constBlock),
                       rhsWhen ? std::move(constBlock) : std::move(rhsBlock));
    setValues(spent, ifOp.getResults().drop_front(1));
    debugMerged(spent, ifOp, rhs);
    return TV{ifOp.getResult(0), boolType()};
  }

  R genLogic(const Node &n, const std::string &op, const Node &lhsNode,
             const Node &rhsNode);

  mlir::scf::IfOp makeIf(Location l, mlir::TypeRange types, Value cond,
                         std::unique_ptr<Block> thenBlock,
                         std::unique_ptr<Block> elseBlock);

  R genNeg(const Node &n, Type expected);

  bool boundName(const Node &n);

  Type boundOperandType(const Node &a);

  std::optional<R> genTypeBound(const Node &n, Type expected);

  std::optional<R> genFloatBound(const Node &n);

  R genFinite(const Node &n, const Node &arg);

  R genToReal(const Node &n, const Node &arg);
  R genNames(const Node &n, Type expected);

  std::optional<std::vector<std::string>> revealed(const Node &n);

  R genReveal(const Node &n, Type expected);

  static bool isOpaqueItem(const Node &item);

  RecordType firstRecord(const Node &call);

  bool mayTakeFirst(llvm::ArrayRef<sema::FuncSig *> set, RecordType t);

  static llvm::StringRef shortName(llvm::StringRef name);

  std::string containerCallee(const Node &n);

  std::string requirementCallee(const Node &n);

  R genQualifiedCall(const Node &n, const std::string &q, Type expected);

  R genApply(const Node &n, Type expected);

  void markApart(mlir::func::FuncOp fn, const sema::FuncSig &sig);

  bool isScalar(Type t) {
    return mlir::isa<IntType, mlir::FloatType>(t) || isBool(t);
  }

  unsigned buffersOfPlainRecord(Type t);

  // Whether the callee may write through parameter `p`: `out`, `inout` or
  // `mutable`.
  static bool mayWriteThrough(const sema::Param &p) {
    return writes(p) || sema::hasModifier(p.modifiers, "mutable");
  }

  bool holdsBuffer(Type t);

  bool onlyReferences(Type t, unsigned depth = 0);

  BindingPtr rootOf(const Node &a);

  std::vector<BindingPtr> heldBy(const Node &a);

  std::vector<BindingPtr> storageOf(const Node &a);

  // A buffer argument as elements [lo, hi) of a buffer that is not itself
  // a slice of one, in `usize`: `zs.[2 .. 6].[1 .. 3]` is [3, 5) of `zs`.
  struct Span {
    Value buffer, lo, hi;
  };
  static Value bufferOf(Value v);

  static Value castSource(Value v);
  // An address's place in a buffer the program has (ADR 0147): the call that
  // gave the address, the buffer, and what was added to it, or taken away.
  struct Place {
    Value call, buffer;
    std::vector<std::pair<bool, Value>> steps;
    // What it is borrowed from.
    std::vector<BindingPtr> lenders;
    // What it was known to be in when an `assume` said that its bytes are lent.
    std::shared_ptr<Place> over;
  };

  // What an address is known to be the start of.
  struct Known {
    Value buffer;
    std::vector<BindingPtr> lenders;
    std::shared_ptr<Place> over;
  };

  // The bytes that a call lends for an `unsafe lent` of its callee (ADR 0148),
  // the parameter that it is about, the elements of the buffer that they lie
  // in, and what they are borrowed from.
  struct Lent {
    size_t param;
    Value part, elements;
    std::vector<BindingPtr> lenders;
    std::shared_ptr<Place> over;
    // Where the callee does not give them back: what they were lent from.
    BindingPtr gone;
  };

  static std::vector<const Node *> lentClauses(const Node *item);
  static std::vector<const Node *> givenClauses(const Node *item);
  static bool givesAway(const Node *item, llvm::StringRef param);
  static bool saysGivenAway(const Node &n);
  bool stillLent(const Node &n, const Place &at);

  bool checkLentForms(const Node &item, const sema::FuncSig &sig, bool noCode);

  R genLent(const Node &n);

  bool takeLent(const Node &clause, Value at, const std::optional<Place> &over,
                bool mayGive, bool asked = false);

  bool takeLentParams(const Node &item);
  bool sayLentParams(const Node &item);

  bool assumeLent(const Node &predicate);

  bool lendBytes(const Node &n, const sema::FuncSig &sig,
                 const std::vector<const Node *> &args,
                 llvm::ArrayRef<Value> operands, std::vector<Lent> &out);

  bool takeBack(const std::vector<const Node *> &args,
                llvm::ArrayRef<Lent> lents, const sema::FuncSig &sig);

  Value bytesOf(Location l, const Place &at);

  static bool anyPattern(Type t);

  R genPointer(const Node &n);

  std::vector<BindingPtr> lentBy(const Node &b);

  Value startOf(Location l, Value buffer);

  static Value sameNumber(Value v);
  std::optional<Place> placeOf(Value address);

  bool elementsAreFields(Type t);

  bool sizeUnknown(Type t);

  Value elementSize(Location l, Type t);

  Value bytesOfRecords(Location l, const Place &at);

  std::pair<uint64_t, uint64_t> placeNeeds(Type elem);
  R viewWithin(const Node &n, SliceType sl, const Place &at, Value len);
  void sayEach(mlir::Operation *view, Value ratio);

  static Value storageBuffer(Value v);

  static Value commonView(Value a, Value b);

  std::pair<uint64_t, bool> castRatio(Type from, Type to);

  Span spanOf(Location l, Value v, Value base = {}, bool *scaled = nullptr);

  static bool sameStorage(Value a, Value b);

  // Where a buffer value's storage is: a value no field read or slice
  // made, and the fields read from it, outermost first. Reads through
  // records rebuilt from their fields, as a call that writes `m.a` rebuilds
  // `m`, follow the field each was built from, so `m.b.s` read before and
  // after the call name one storage.
  using StorageKey = std::pair<Value, std::vector<llvm::StringRef>>;
  static StorageKey storageKey(Value v);

  static bool storageKeys(Value v, std::vector<llvm::StringRef> path,
                          std::vector<StorageKey> &out);

  static bool mayBeChosen(Value a, Value b);

  static Value fieldSource(Value v);

  static bool sameField(Value x, std::vector<std::string> p, Value y,
                        std::vector<std::string> q);

  void notePlaceRead(const Node &a);

  static std::string placeName(const BindingPtr &b,
                               const std::vector<std::string> &path);

  static bool distinctFields(Value a, Value b);

  static bool distinctArrays(Value a, Value b);

  bool apartOwned(Value a, Value b);

  bool checkApartFields(
      const RecordType &rt,
      const std::vector<std::tuple<std::string, const Node *, Value>> &fields,
      size_t firstNew);

  // Whether the callee's signature says one of two parameters is borrowed
  // from the other (`borrowed(m)`), so that its proof already allows for
  // them to share storage.
  static bool lent(const sema::Param &p, const sema::Param &q) {
    return p.lender == q.name || q.lender == p.name;
  }

  static bool shareRegion(const sema::Param &p, const sema::Param &q);

  // The lambdas that capture passed for borrowed references in the call
  // being made (borrowedWrites_): the closure's address, its type, the function
  // that reads it, and the variables it writes.
  struct BorrowedWrite {
    Value env;
    Type closureType;
    std::string unpack;
    std::vector<std::pair<std::string, BindingPtr>> refs;
    // The argument it was passed for, and the closure's record literal and
    // value: what the lambda captures, for the checks that arguments share
    // no storage (#1735).
    size_t arg;
    const Node *literal;
    Value closure;
  };

  // What an argument passes the callee: itself, or, for a lambda passed
  // for a borrowed reference, which the callee holds as two words, each
  // variable the lambda captures (#1735).
  struct Passed {
    size_t arg;
    const sema::Param *param;
    const Node *node;
    Value value;
    Type type;
    // Whether the call may write through it.
    bool written;
    // The variable's name, for a capture.
    std::string capture;
    // What the bytes at an address are borrowed from (lendBytes).
    std::optional<std::vector<BindingPtr>> lenders = std::nullopt;
  };

  std::vector<Passed> passedBy(const sema::FuncSig &sig,
                               const std::vector<const Node *> &args,
                               llvm::ArrayRef<Value> operands,
                               llvm::ArrayRef<BorrowedWrite> lambdas);

  static std::string argumentsFor(const Passed &x, const Passed &y,
                                  const sema::FuncSig &sig);

  static std::string mayBeWritten(const Passed &x);

  bool checkDisjointArguments(const Node &n, const sema::FuncSig &sig,
                              const std::vector<const Node *> &args,
                              llvm::ArrayRef<Value> operands,
                              llvm::ArrayRef<BorrowedWrite> lambdas,
                              llvm::ArrayRef<Lent> lents);

  // The function whose body is generated, when what it returns is new memory
  // of a region (lendsFresh), and how many of its results were
  // checked.
  const sema::FuncSig *freshResult_ = nullptr;
  unsigned freshChecked_ = 0;
  // What its calls returned as such memory, and for each other value that a
  // call returned, or left in an argument, those it may hold buffers of.
  llvm::DenseSet<Value> lentOut_;
  // The buffers of which a task was lent a slice, `xs.[a .. b]`: what writes
  // them while it may run is asked to keep to other cells (checkTaskCells).
  std::set<const Binding *> lentInParts_;
  llvm::DenseMap<Value, std::vector<Value>> givenBack_;

  static void sourceKeys(Value v, std::vector<llvm::StringRef> path,
                         std::vector<StorageKey> &out, bool &chosen,
                         std::set<std::pair<void *, size_t>> &seen);

  static bool noElements(Value v);
  bool lendsFresh(const sema::FuncSig &sig);

  bool checkFreshResult(const Node &n, const TV &result);

  // The function whose body is generated, when it returns slices that its
  // caller may write, how many of its results were checked, and what calls
  // lent it for writing.
  const sema::FuncSig *handsOut_ = nullptr;
  unsigned handoutsChecked_ = 0;
  llvm::DenseSet<Value> lentToWrite_;
  // What a call's result, or the new value of its argument, may hold slices of.
  llvm::DenseMap<Value, std::vector<Value>> borrowedFrom_;

  // Checks to run once the function is generated, each at its place in it.
  std::vector<
      std::pair<mlir::UnrealizedConversionCastOp, std::function<bool(Value)>>>
      whenGenerated_;

  bool lendsToWrite(Type record, llvm::StringRef field);

  bool lendsToWrite(Type t, llvm::ArrayRef<llvm::StringRef> path);

  void writableLeaves(Location l, Value v, Type t, bool lent,
                      llvm::SmallVectorImpl<Value> &out,
                      llvm::SmallVectorImpl<mlir::Operation *> &made,
                      unsigned depth = 0);

  BindingPtr stateAt(Value b);

  bool readCaptureIn(Value v, llvm::SmallVectorImpl<mlir::Operation *> &made,
                     std::string &name, unsigned depth = 0);

  void writesNoCapture(const Node &at, Value v);

  BindingPtr readOnlyRecordOf(Value v, bool plain = false);

  bool readOnlyRecord(const Binding &b);

  bool readOnlyElement(Value v, const std::vector<llvm::StringRef> &path);
  bool mayWriteAt(Type t, llvm::ArrayRef<llvm::StringRef> path, bool changes);
  void heldInElements(LoadOp load, std::vector<llvm::StringRef> path,
                      std::vector<StorageKey> &out);
  void placesLent(Value v, bool lent, std::vector<StorageKey> &out);
  void writesOwnRecords(const Node &at, Value v, bool moved = false);

  std::optional<bool> mayWriteSource(Value v, std::set<void *> &followed);

  bool mayHandOut(bool named, Value v);

  void heldInSlot(Value slot, const std::vector<llvm::StringRef> &path,
                  mlir::Operation *at, std::vector<StorageKey> &out,
                  bool lentToWrite = true);

  void noteBorrowed(const sema::FuncSig &sig, llvm::ArrayRef<Value> operands,
                    Value result, llvm::ArrayRef<Value> threadedTo);

  void placesOf(Value v, const std::vector<llvm::StringRef> &path,
                std::vector<StorageKey> &out, bool lentToWrite = true);

  bool checkHandedOut(const Node &n, const TV &result);

  bool checkLeftRecords(const Node &n, const sema::FuncSig &sig);

  void mayKeep(const Node &a, Value v, const sema::FuncSig &sig, unsigned i);

  void whenGenerated(const Node &n, Value v, std::function<bool(Value)> check);

  // What a function's body does with an argument: whether it keeps it itself,
  // and what it gives it to (Stores.cpp).
  struct Stored {
    bool kept = false;
    bool derived = false; // its module's piac says that it does not
    std::set<Argument> through;
  };
  Stored storedBy(mlir::func::FuncOp fn, const sema::FuncSig &sig,
                  unsigned param);
  bool isStateParam(const sema::Param &p) const;
  std::optional<Keeps> keeps(const Argument &at);
  static Stored saidOf(const sema::FuncSig &sig, const sema::Param &p);
  void relyOn(const std::set<Argument> &marks, const Node &at);
  void checkStores(const Node &program);
  std::map<Argument, Stored> stored_;
  // What an earlier run of the program found, and what this one leaves to
  // the next: a call may keep an argument or not, and code hangs on which.
  std::map<Argument, Keeps> knownKept_;
  std::set<Argument> openKept_;

  // What a call may have kept, marked where its argument was made (#2085).
  struct Kept {
    mlir::UnrealizedConversionCastOp at;
    const Node *node;
    std::string param;
    bool lent;    // to be written, as the parameter or its type says
    bool toWrite; // as the parameter's modifier does
    Argument to;
    bool open = false;     // whether the call keeps it is not known yet
    std::set<Argument> by; // else it does not, as these marks say
  };
  std::vector<Kept> kept_;
  // Where the body returns a value, and the expression whose value it is.
  std::vector<std::pair<mlir::UnrealizedConversionCastOp, const Node *>>
      returned_;

  // Where each `writable` or `readable` of the program's own functions stands.
  llvm::DenseMap<mlir::Operation *, syntax::SourceLoc> asserting_;

  // A `read` block (ADR 0141): `x`, whose value is that of `begin`, is only
  // read from there to `end`, which is null while the block is generated.
  struct Reading {
    BindingPtr x;
    const Node *node;
    mlir::UnrealizedConversionCastOp begin, end;
  };
  std::vector<Reading> readings_;

  void noteKept(const Node &a, Value v, llvm::StringRef param, bool lent,
                bool toWrite, Argument to);

  void noteMayKeep(mlir::func::CallOp call, const Kept &k);

  void noteReturned(const Node &n, Value v);

  void noteAsserted(contract::WritableOp w, std::string name, bool needless,
                    bool fresh);

  struct MemoryUses;
  struct ReadUses;

  bool checkReadings(const Node &body, mlir::func::FuncOp fn,
                     const std::vector<Kept> &kept);

  bool usesKept(mlir::Operation *op, unsigned i, bool lent);

  bool readPartApart(const Reading &r, mlir::Operation *op, unsigned i);

  bool keptPartApart(const Kept &k, mlir::Operation *call, mlir::Operation *op,
                     unsigned i);

  bool checkMemory(const Node &body, mlir::func::FuncOp fn,
                   const sema::FuncSig &sig, Value result, bool apart,
                   std::function<void()> &atEnd);

  static bool asksIn(const sema::FuncSig &sig, NodeKind kind);

  static bool asksInRequires(const sema::FuncSig &sig);

  bool asksWho(mlir::func::FuncOp fn, const sema::FuncSig &sig);

  R genWritable(const Node &n, bool readable);

  R genReading(const Node &n, Type expected);

  bool notRead(const BindingPtr &b, const Node &at, const std::string &how);

  struct Views;

  bool forgetOtherNames(const Node &code, const sema::FuncSig &sig,
                        mlir::func::FuncOp fn);

  bool mayHold(Type to, Type from);

  bool mayFill(Type t);

  std::vector<sema::FuncSig *> calledBy(const Node &call);

  static std::vector<bool> writtenArguments(const sema::FuncSig &sig);

  static bool mayReturnHeld(const sema::FuncSig &sig);

  void enterWithStates(const Node &loop);

  bool mixStates(const std::vector<BindingPtr> &states);

  void shareTaken(const BindingPtr &s, Type t, const BindingPtr &taker,
                  std::vector<BindingPtr> &out);

  static std::set<const Binding *> storageLent(std::vector<BindingPtr> from);

  void lentByState(const BindingPtr &s, Location l, Value v, const Node &n);

  void sharedPaths(Type t, access::Path &path, std::vector<access::Path> &out);

  void writablePaths(Type t, bool lent, access::Path &path,
                     std::vector<access::Path> &out);

  bool runWhenGenerated();

  void keepsWritable(const Node &value, Value v, Type record,
                     llvm::StringRef field);

  bool checkViewsApart(const sema::FuncSig &sig,
                       const std::vector<const Node *> &args,
                       llvm::ArrayRef<Passed> passed);

  bool viewsWritten(const BindingPtr &x, Type to, const BindingPtr &y,
                    Type from);

  Value spansApart(Location l, const Span &x, const Span &y);

  void apartGoal(Location l, Value a, Value b, const std::string &claim,
                 const std::string &of, Value index = {});

  std::set<std::string> lemmaCounters(const sema::FuncSig &sig,
                                      const std::vector<const Node *> &args);

  R genCall(const Node &n, const sema::FuncSig &sig,
            const std::vector<const Node *> &written,
            const std::vector<std::optional<TV>> *early = nullptr);

  // A temporary that a call borrows, and the parameter that borrows it.
  struct BorrowedTemp {
    TV value;
    const Node *arg;
    std::string param;
  };
  std::vector<BorrowedTemp> borrowedTemps_;

  R genCallTo(const Node &n, const sema::FuncSig &sig,
              const std::vector<const Node *> &written,
              const std::vector<std::optional<TV>> *early);

  R genGenericCall(const Node &n, const sema::FuncSig &generic,
                   const Node *targs, const std::vector<const Node *> &args,
                   Type expected,
                   const std::map<std::string, Type> *preBound = nullptr);

  // --- function values (ADR 0044, step 1) ----------------------------
  //
  // A higher-order function, one with parameters of function type, is
  // never lowered itself. Each call that passes a lambda or a top-level
  // function for those parameters goes to a specialisation: a copy of the
  // function without them, in which each one's name is the symbol of a
  // function made from the argument. The copy keeps the type parameters,
  // so a generic one is then called like any generic. A lambda becomes a
  // private top-level function, `lambda@file.pia:12:9`, whose body the
  // verifier knows wherever it is called, as for any pure function.

  struct Capture {
    std::string name;
    BindingPtr binding;
    // "" copied, "borrowed" a shared loan, "inout" an exclusive one
    // (ADR 0044, section 6).
    std::string mode;
    // What a copy of a module state is a copy of, `st.[0]`.
    const Node *copied = nullptr;
  };
  using Captures = std::vector<Capture>;

  bool takesOver(const Node &item, const Captures &caps, const Capture &one);

  // A function type as written: its parameters, its result, and the
  // contracts on its innermost arrow.
  struct Arrow {
    std::vector<const Node *> domains; // Domain: modifiers, type, where?
    const Node *result = nullptr;
    const Node *contracts = nullptr; // Contracts, or null
    // `inout` before the first arrow: a call may have an effect.
    bool effectful = false;
  };
  static Arrow arrowOf(const Node &type);

  // Whether `n` is `f ()`, a call that passes nothing.
  static bool passesNothing(const Node &n) {
    return n.kids.size() == 2 && n.kids[1]->kind == NodeKind::Unit;
  }

  static bool takesUnit(const Node &d);

  static bool takesNothing(const Node &arrow);

  std::string placeOf(const Node &n) const;

  static std::string lambdaText(const Node &lam);

  std::string lambdaCounterFor(const Node &lam) const;

  std::string lambdaPlace(const Node &lam);

  std::string lambdaName(const Node &lam, const Arrow *arrow,
                         const std::vector<std::string> &typeParams,
                         const std::map<std::string, Type> &bound,
                         const Captures *caps);

  // `f()` with the errors it reports dropped.
  template <typename F> Type quietly(F f) {
    size_t errors = diags_.count();
    Type t = f();
    diags_.truncate(errors);
    return t;
  }

  static NodePtr annotOf(const Node &type, syntax::SourceLoc at);

  static NodePtr retAnnotNode(NodePtr annot, syntax::SourceLoc at);

  static void relocateTree(Node &root, syntax::SourceLoc at);

  static void
  arrowContracts(const Arrow &arrow, NodeKind kind,
                 const std::map<std::string, std::string> &rename, Node &to,
                 std::optional<syntax::SourceLoc> at = std::nullopt);

  std::optional<std::string>
  liftLambda(const Node &lam, const Arrow *arrow,
             const std::vector<std::string> &typeParams,
             const std::string &what, const Captures *caps = nullptr,
             const std::map<std::string, Type> *bound = nullptr);

  void addOverload(const std::string &name, const std::string &symbol);

  // A pending entry that checks a generic's definition, not an instance.
  static constexpr const char *kDefinition = "#definition ";

  void pushTypesOf(const sema::FuncSig &sig);

  Type resolveUnder(const Node &type, const std::map<std::string, Type> &bound);

  std::string writtenName(Type t);

  std::string typeAlias(Type t, const std::string &name);

  bool inferResult(sema::FuncSig &sig, const Node &at);

  // What the body of `sig` gives when it is generated on its own, and whether
  // it had no errors; nothing of it stays. `asParams` holds it to what its
  // parameters' modifiers let it do with them.
  std::pair<Type, bool> tryBody(const sema::FuncSig &sig, const Node &at,
                                bool asParams, bool report = false);

  bool settleViewResult(sema::FuncSig &sig, const Node &at);

  static bool hasBody(const Node &item);

  static std::string viewResultUnseen(const std::string &name);

  // --- captures (ADR 0044, section 6) ---------------------------------

  static constexpr const char *kSelf = "closure#";

  static void throughSelf(NodePtr &n, const Captures &caps);

  std::optional<Captures> capturesOf(const Node &lam);

  static bool effectful(const Captures &caps);

  // Whether a function type says it may have an effect: `inout` before
  // the arrow, `(f : inout t -> unit)` (ADR 0044, section 6).
  static bool effectfulArrow(const Arrow &a) { return a.effectful; }

  bool capturesApart(const Node &lam, const Captures &caps);

  // A lambda as a value: its closure type, a record of its captures named
  // after the lambda, which meets `Function` through its `apply`, and the
  // record literal that makes the closure. Buffers are captured by
  // borrowing, so the closure borrows from them.
  struct Closure {
    Type type;
    std::string apply;
    const Node *value = nullptr;
    std::vector<BindingPtr> lenders;
    // The referenced captures: each field and the variable it writes back.
    std::vector<std::pair<std::string, BindingPtr>> refs;
    // What a call of it may write (Binding::written).
    std::shared_ptr<const Binding::Written> written;
  };
  std::optional<Closure>
  closureOf(const Node &lam, const Arrow *arrow,
            const std::vector<std::string> &typeParams, const std::string &what,
            const Captures &caps,
            const std::map<std::string, Type> *bound = nullptr);

  std::optional<std::string> functionArgument(const Node &value,
                                              const Arrow &arrow,
                                              const std::string &what,
                                              bool reference = false);

  bool namesFunction(const Node &n);

  const sema::FuncSig *namedInstance(const Node &n,
                                     const sema::FuncSig &generic);

  const sema::FuncSig *applyFor(Type t, size_t arity);

  std::optional<std::string>
  objectApply(const Node &site, const sema::FuncSig &ap, const Arrow &arrow);

  static void renameSpent(Node &root,
                          const std::map<std::string, std::string> &to);

  // The flag of a call `apply g x` made from `g x`, for a function object
  // `g`, or for a concept's requirement: it means the object's own `apply`,
  // or the requirement, never a higher-order function the program gives the
  // same name (#1833).
  static constexpr const char *kAppliesObject = "object";

  static void applyThrough(Node &root, const std::string &p,
                           const std::string &via);

  std::vector<sema::FuncSig *> hofsCalleesFirst();

  std::string proveOnce(const sema::FuncSig &hof);

  static std::string onlyInstanceKnows(const sema::FuncSig &generic);

  bool headClash(const Node &p, Type t, const std::vector<std::string> &tps);

  R genMixedCall(const Node &n, const std::string &name,
                 std::vector<sema::FuncSig> &hofs, const Node *targs,
                 const std::vector<const Node *> &args, Type expected);

  std::map<std::string, Type>
  deduceFromArguments(const sema::FuncSig &hof,
                      const std::vector<const Node *> &valueParams,
                      const std::vector<const Node *> &args);

  Type quietResolve(const Node &annot);

  const sema::FuncSig *partialOf(const Node &n);

  static size_t writtenParams(const sema::FuncSig &sig);

  bool refuseStateValue(const Node &at, const sema::FuncSig &f);
  void failStateValue(const Node &at, const sema::FuncSig &f);

  const Node *partialLambda(const Node &n, const sema::FuncSig &f);

  R genHigherOrderCall(const Node &n, const sema::FuncSig &hof,
                       const Node *targs, const std::vector<const Node *> &args,
                       Type expected);

  std::map<std::string, std::vector<sema::FuncSig>>::iterator
  findHof(const std::string &name);

  std::vector<sema::FuncSig *> valuesOf(const Node &a);

  std::vector<sema::FuncSig *> overloadSet(const std::string &name);
  std::vector<sema::FuncSig *> meetingSet(const std::string &name);

  static std::string fromModule(const Node &item);

  static std::string scopeModule(const Node &item);

  void keepScope(Node &item) const;

  static std::vector<std::string> recordModules(llvm::ArrayRef<Type> types);

  // Sets the module whose functions code may call by their own names,
  // while it is generated, and restores the one before. An empty module
  // keeps the one already set.
  struct AdlScope {
    std::string &slot;
    std::string saved;
    AdlScope(std::string &s, std::string module) : slot(s), saved(s) {
      if (!module.empty())
        slot = std::move(module);
    }
    ~AdlScope() { slot = std::move(saved); }
  };

  R genOverloadedCall(const Node &n, const std::string &name,
                      const std::vector<sema::FuncSig *> &set,
                      const Node *targs, const std::vector<const Node *> &args,
                      Type expected);

  // What overload resolution knows of a function's name or a lambda passed
  // where a candidate takes a borrowed reference: how many parameters it
  // takes, and its function type when every type is written.
  struct Callable {
    size_t arity = 0;
    mlir::FunctionType type;
  };
  std::optional<Callable> callableOf(const Node &a);

  bool takesBorrowed(Type want, const std::optional<Callable> &c,
                     const std::optional<TV> &e);

  static bool converts(Type from, Type to);

  static std::vector<const Node *> valueParamsOf(const sema::FuncSig &sig);

  static const Node *retAnnotOf(const sema::FuncSig &sig);

  // --- concepts (ADR 0034) -------------------------------------------

  // Adapters by name: the concept and arguments each adapts, `Same<u8>`,
  // and its functions by name.
  struct AdapterInfo {
    std::string name;
    std::string key;     // `Same<u8>`
    std::string spelled; // `Same u8`
    std::map<std::string, std::vector<std::string>> fns;
  };
  std::map<std::string, AdapterInfo> adapters_;
  // What a call's use check chose: the adapter for each concept and
  // arguments, and the names that call the adapters' functions.
  struct Choice {
    std::map<std::string, std::vector<std::string>> adapted;
    std::map<std::string, std::string> adapterFor;
  };

  // --- type-level metaprograms (ADR 0035, step 1) ---------------------

  bool substitute(sema::FuncSig &sig, std::optional<std::string> &soft);

  void collectTypeFunctions(const Node &program);

  std::optional<std::string> resolveTheoryInstanceMember(const Node &field);

  void checkTotality();

  bool reportNotTotal(const std::string &name, syntax::SourceLoc at,
                      const char *use);

  void metaNamesIn(const Node &root, std::vector<const Node *> &out) const;

  // A metaprogram error, unless it ran out of steps, which no
  // metaprogram that is proved to terminate should, so that is the
  // compiler's fault (ADR 0035).
  static bool isInternal(const meta::MetaError &e) {
    return e.message.rfind("the metaprogram ran out of fuel", 0) == 0;
  }

  std::string metaFailure(const meta::MetaError &e);

  meta::TypeInfo typeInfo(Type t);

  meta::ValuePtr typeValue(Type t);

  std::optional<int64_t> byteSize(Type t);

  Type callTypeFunction(const std::string &name, llvm::ArrayRef<Type> args,
                        syntax::SourceLoc at);

  static std::string predicateText(const Node &n, bool nested = false);

  std::optional<std::string>
  predicateUnmet(const Node &q, const std::map<std::string, Type> &bound,
                 const std::set<std::string> &valueNames = {});

  void collectConcepts(const Node &program);

  void checkConceptUse(
      const std::string &name, size_t given, syntax::SourceLoc at,
      std::vector<std::pair<syntax::SourceLoc, std::string>> &errors);

  static const Node *wherePredicate(const Node &param);

  bool constraintsOf(const Node &pred, std::vector<const Node *> &out,
                     std::vector<const Node *> *preds = nullptr);

  const Node *conceptIn(const Node &root) const;

  // The first node of `root`, in source order, for which `pred` holds, or
  // null; found with syntax::preorder, so a long chain cannot overflow the
  // stack (#642).
  template <typename Pred>
  static const Node *firstNode(const Node &root, Pred &&pred) {
    const Node *found = nullptr;
    syntax::preorder(root, [&](const Node &n) {
      if (found)
        return false;
      if (pred(n))
        found = &n;
      return !found;
    });
    return found;
  }

  bool isPredicate(const Node &n) const;

  static std::string spellTypes(const std::vector<Type> &ts);

  std::optional<std::string>
  constraintsUnmet(const sema::FuncSig &generic,
                   const std::map<std::string, Type> &bound,
                   const std::map<std::string, std::string> &named = {},
                   Choice *choice = nullptr);

  std::optional<std::string>
  meetOrAdapt(const sema::FuncSig &generic, const std::string &cname,
              const std::vector<Type> &args,
              const std::map<std::string, std::string> &named, Choice *choice);

  bool isBlanketSubject(Type t);

  std::optional<std::string> unmet(const std::string &cname,
                                   const std::vector<Type> &args,
                                   const AdapterInfo *via = nullptr);

  void certify(const std::string &from, const std::vector<Type> &args,
               size_t queued, size_t matched);

  void proveExportedConcepts(const std::vector<std::string> &concepts);

  std::optional<std::string>
  requirementsUnmet(const Node &item, const std::string &key,
                    const std::map<std::string, Type> &scope,
                    const AdapterInfo *via);

  bool modesMeet(const std::string &have, const std::string &want, Type t);

  bool dropsNothing(const Node &req, llvm::ArrayRef<Type> ptypes,
                    llvm::ArrayRef<std::string> mods, Type result);

  bool dropsNothing(Type t);

  std::optional<std::string>
  sigValUnmet(const Node &req, const std::string &key,
              const std::map<std::string, Type> &scope, const AdapterInfo *via,
              std::string *matched, bool strict = false);

  void deduceFromConstraints(const sema::FuncSig &generic,
                             std::map<std::string, Type> &bound, int depth = 0);

  bool deduceFromConstraint(const sema::FuncSig &generic, const Node &c,
                            std::map<std::string, Type> &bound, int depth);

  static bool bindWanted(const std::map<std::string, Type> &found,
                         const std::map<std::string, std::string> &wanted,
                         std::map<std::string, Type> &bound);

  Type requirementResult(const std::string &name,
                         const std::vector<Type> &ptypes, int depth);

  sema::FuncSig *genericMeeting(const sema::FuncSig &generic,
                                const std::vector<Type> &ptypes,
                                const std::vector<std::string> &mods,
                                Type result);

  std::string changesBeyond(const sema::FuncSig &fn, const Node &req);
  void queueContractLemma(const Node &req, const std::string &key,
                          const std::vector<std::string> &names,
                          const sema::FuncSig &found,
                          const std::map<std::string, Type> &scope,
                          const AdapterInfo *via);

  void queueContractCall(const Node &req, const std::string &key,
                         const std::vector<std::string> &names,
                         const sema::FuncSig &found,
                         const std::map<std::string, Type> &scope,
                         const AdapterInfo *via);

  static void renameNames(Node &root,
                          const std::map<std::string, std::string> &to,
                          const Node *call);

  void queueLemma(const std::string &symbol, NodePtr params, NodePtr contracts,
                  NodePtr body, const std::map<std::string, Type> &scope,
                  syntax::SourceLoc at, const AdapterInfo *via);

  // --- modules (ADR 0039) ---------------------------------------------

  void checkMain(const sema::FuncSig &sig);

  void checkExitStatus(const sema::FuncSig &sig);

  static bool isStrings(const sema::Param &p);

  bool isExitStatus(Type t);
  R genMainStatus(const Node &n);

  void checkModule(const Node &program);

  void checkInterfaceAttrs(const Node &iface);

  static const Node &attrsOf(const Node &iface);

  static bool hasAbiC(const Node &iface);

  void checkInterface(const Node &header, const Node &iface,
                      const std::set<std::string> &shown);

  void checkListedState(const Node &entry, const std::string &unmet);
  bool checkChanges(const Node &mark, bool entry);
  static bool sameContract(const Node &def, const Node &req);

  void checkGenericInterface(const Node &req, const std::string &key,
                             const sema::FuncSig &generic);

  bool isGenericSig(const Node &type);

  static bool sameSignature(const Node &sigVal, const Node &def);

  // Whether an interface's entry `r` says `@suspends` as `def`, which meets
  // it, does.
  bool listsWait(const Node &r, const Node &def);

  static bool hasEnsures(const Node &sigVal);

  static bool writesParam(const Node &type);

  std::optional<std::string> privateType(const Node &type,
                                         const std::set<std::string> &shown);

  const Node *typeItem(const std::string &name) const;

  bool typeItemWithPrefix(const std::string &prefix) const;

  static bool sameDefinition(const Node &own, const Node &shown);

  static bool sameTree(const Node &a0, const Node &b0);

  // --- the definition check (ADR 0034) --------------------------------

  bool mayBeSelected(const sema::FuncSig &generic) const;

  const std::map<std::string, std::string> &
  promisesOf(const sema::FuncSig &generic);

  static bool builtFrom(Type t, Type part);

  static bool inName(char c) {
    return llvm::isAlnum(c) || c == '_' || c == '\'';
  }

  void nameStandIns(llvm::ArrayRef<const sema::FuncSig *> generics);

  const std::string &standInName(const std::string &t,
                                 const std::string &promises);

  void checkDefinition(const std::string &symbol);

  void checkCompares(const std::string &key);

  // The facts of theories over types that checkCompares went over.
  std::set<std::string> comparesChecked_;

  // --- generic proofs (ADR 0043, step 1) ------------------------------

  Value standInEq(Location l, Value a, Value b, Type t);

  Value standInSize(Location l, Type t);
  Value saySize(Value v, Type t);
  bool ofInstance(Type t);
  mlir::Operation *lastMade();
  void markSizeFacts(mlir::Operation *size, mlir::Operation *before);
  Value sizeSymbol(Location l, Type t);

  void notParametric(const sema::FuncSig &generic, const std::string &why);

  void unmarkStandInSlots(mlir::func::FuncOp f);

  std::string notAbstract(mlir::func::FuncOp f);

  bool mentionsStandIn(Type t);

  std::string unboundedCost(mlir::func::FuncOp f,
                            const mlir::SymbolTable &symbols);

  std::string unboundedRequirement(const std::string &symbol,
                                   const std::string &counter,
                                   std::set<std::string> &seen,
                                   const mlir::SymbolTable &symbols);

  void keepGenericProof(const sema::FuncSig &generic, const std::string &key,
                        const std::map<std::string, Type> &bound,
                        size_t pending, std::set<std::string> &kept,
                        std::vector<std::string> &concrete);

  bool isPlainCode(const sema::FuncSig &sig);

  bool isConcreteInstance(const sema::FuncSig &sig);

  void dropProof(const sema::FuncSig &generic,
                 const std::vector<std::string> &made, size_t errors);

  bool queueLawAxiom(const std::string &name, const Node &r,
                     const std::map<std::string, Type> &scope);

  std::map<std::string, Type>
  requirementScope(const std::string &theory,
                   const std::map<std::string, Type> &bound);

  bool effectful(const sema::FuncSig &r);

  bool queueRequirementImport(const sema::FuncSig &r,
                              const std::map<std::string, Type> &scope);

  bool queueRequirementAxiom(const sema::FuncSig &r, const std::string &name,
                             const std::map<std::string, Type> &scope);

  bool promiseConstraints(const sema::FuncSig &generic,
                          const std::map<std::string, Type> &bound);

  bool constraintArgs(const Node &c, const std::map<std::string, Type> &bound,
                      std::vector<Type> &args);

  static syntax::NodePtr conceptArgNode(const Node &a);

  Type conceptArgType(const Node &a, const std::map<std::string, Type> &bound);

  void dropRegionArgs(Node &t, const std::map<std::string, Type> &bound);

  // --- ranking generic overloads (ADR 0034, step 5) --------------------

  std::map<std::string, Type> standIns(const sema::FuncSig &sig);

  bool instanceOf(const sema::FuncSig &a, const sema::FuncSig &b,
                  std::map<std::string, Type> &mapB);

  bool entails(const sema::FuncSig &a, const sema::FuncSig &b,
               const std::map<std::string, Type> &mapB);

  bool entailed(const std::string &cname, const std::vector<Type> &args,
                int depth);

  int moreSpecific(const sema::FuncSig &a, const sema::FuncSig &b);

  void checkGenericOverloads();

  // --- overloads told apart by preconditions (ADR 0034, step 6) --------

  std::set<std::string> requiresOf(const sema::FuncSig &sig);

  void checkPreconditionOverloads();

  void promise(const std::string &cname, const std::vector<Type> &args);

  std::string constraintsText(Type archetype);

  std::string notPromised(const std::string &name,
                          const std::vector<Type> &abstract);

  static bool isTheoryFact(const Node &item);

  static std::string genericNameOf(const sema::FuncSig &sig);

  static std::string itemNameOf(const sema::FuncSig &sig);

  sema::FuncSig *genericInstance(const sema::FuncSig &generic,
                                 std::map<std::string, Type> bound,
                                 const Choice &choice = {});

  bool bindTypeArgs(const sema::FuncSig &generic, const Node *targs,
                    std::map<std::string, Type> &bound,
                    std::map<std::string, std::string> *named = nullptr);

  static bool mentionsUnbound(const Node &type,
                              const std::vector<std::string> &params,
                              const std::map<std::string, Type> &bound);

  std::string clashMessage(const Node &annot, Type actual,
                           const std::map<std::string, Type> &bound);

  static bool writes(const sema::Param &p);

  static bool isConstantData(Value v);

  R emitCall(const Node &n, const sema::FuncSig &sig,
             llvm::ArrayRef<Value> operands);

  R emitOneCall(const Node &n, const sema::FuncSig &sig,
                llvm::ArrayRef<Value> operands);

  bool keepsLoans(const sema::Param &p);

  static std::vector<size_t> threaded(const sema::FuncSig &sig);

  R callOperator(const Node &n, const sema::FuncSig &sig, TV a,
                 const Node &lhsNode, TV c, const Node &rhsNode);

  R genRecordOrder(const Node &n, const std::string &op, TV a,
                   const Node &lhsNode, TV c, const Node &rhsNode);

  R genRecordArith(const Node &n, const std::string &op, TV a,
                   const Node &lhsNode, TV c, const Node &rhsNode);

  R genRecordEq(const Node &n, const std::string &op, TV a, const Node &lhsNode,
                TV c, const Node &rhsNode);

  R genBufferEq(const Node &n, const std::string &op, TV a, TV c);

  // Whether `a` and `b`, of type `t`, are the same value: integers and
  // bools compare, records field by field, and variants by tag and then by
  // the payload of the constructor they hold. Null when some part of `t`
  // has no such equality (a buffer).
  // `frame` is for a state's frame, `s = old s`: a field with no equality
  // here, such as a slice, says nothing, so the fields that have one still
  // carry across a call that only reads the state.
  // The `=` in a contract whose records sameValue compares, for the buffer
  // comparisons it makes in their fields.
  const Node *eqNode_ = nullptr;
  Value sameValue(Location l, Value a, Value b, Type t, bool frame = false);

  bool meansSame(const Node &n, Type t);

  static bool holdsFloat(Type t);

  Value genSame(const Node &n, TV a, TV b);

  // The nodes whose `=` or `<>` compares values of a type parameter's type,
  // by number, and whether sameValue is comparing floats bit for bit
  // (meansSame).
  llvm::DenseSet<unsigned> sameNodes_;
  bool same_ = false;
  // The flag of a `=` that irgen makes to say two values are one.
  static constexpr const char *kSameValue = "same_value";

  Type elementType(Type buffer);

  std::optional<Value> genIndexValue(const Node &index);

  static bool isRefType(Type t);

  static bool isSpotType(Type t);

  BindingPtr boundSpot(const Node &at, Type t);

  std::optional<std::pair<const Node *, const Node *>> entryCall(const Node &n);

  std::string spotMaker(const Node &n, bool whole);

  R readRef(const Node &at, const TV &r);

  TV readThrough(Location l, const TV &r);

  R throughRef(const Node &at, const TV &v) {
    return isRefType(v.type) || boundSpot(at, v.type) ? readRef(at, v) : R(v);
  }

  const Node &synthCall(const Node &at, const std::string &fn,
                        const std::vector<const Node *> &args);

  bool stableKey(const Node &k);

  std::optional<R> genContainerIndex(const Node &n, bool wantRef);

  R genRefWrite(const Node &n, const Node &mapNode, const Node &keyNode,
                const std::string &ref);

  R genSpotWrite(const Node &n, const Binding &e);

  R genIndexWrite(const Node &n);

  R genIndex(const Node &n);

  void noteMoveOutOwner(const Node &n, Value buf, Value idx, Value v,
                        Type elem);
  void trustView(Location l, Value buf, Value v, Type elem,
                 mlir::Operation *store);

  void noteMoveOut(const Node &n, Value buf, Value idx, Value v, Type elem);

  Value emptied(Location l, Value v, Type t);

  static bool holdsSlice(Type t);

  static bool holdsOwnSlice(Type t);

  void keepElement(const Node &n);

  R genArrayFor(const Node &n, Type expected);

  std::vector<RecordType> recordsWithFields(const Node &n);

  bool untypedRecord(const Node &n);

  bool hasExactlyFields(Type t, const Node &n);

  // `{ r = x; g = 0 }`: the record type comes from the context or, failing
  // that, from the one record whose fields are exactly these.
  // Set while the value of a `mutable` local is a record literal: each
  // array the literal holds needs storage of its own (#1770).
  bool ownsArrays_ = false;

  R genRecordLit(const Node &n, Type expected);

  R genTuple(const Node &n, const std::string &generic, bool own);

  Value withField(Location l, Value rec, const std::vector<std::string> &path,
                  size_t at, Value v);

  R genField(const Node &n, Type expected = Type());

  R genElementFieldAssign(const Node &n);
  std::optional<R> genPartAssign(const Node &n);
  bool storePart(Location l, Value buffer, llvm::ArrayRef<const Node *> steps,
                 llvm::ArrayRef<Value> indices, Value v, bool spec);
  Value fieldOf(Location l, Value r, llvm::StringRef name);

  std::vector<BindingPtr> lendersBack(const BindingPtr &b, const Node &v);

  R genAssign(const Node &n);

  // A `unit` element has no storage to write until zero-size buffers are
  // built (#828); the store had no value to lower and crashed piac (#1647).
  R unitElementStore(const Node &place) {
    return fail(place, "slices of `unit` are not supported yet");
  }

  void fillElement(StoreOp store, Type elem);

  // --- ownership: `moved` (docs/design.md) ---------------------------

  // A local after it is moved, and where. `maybe` when only some paths to
  // here move it.
  struct Move {
    syntax::SourceLoc at;
    std::string what; // "moved to 'take'"
    bool maybe = false;
    const Node *node = nullptr; // the use that moved it
    // Emptied by `take` or `consume` on every path that moved it, so the
    // box is there, full or empty, and its drop, through its descriptor,
    // is right in either state.
    bool emptied = false;
    // The loops open where it was moved, when that is known: a loop's
    // check skips what was moved before the loop began.
    unsigned depth = ~0u;
    // Not moved, but an `out` parameter that was not assigned yet, so it
    // holds nothing either (#1953).
    bool unset = false;
  };

  R failAt(syntax::SourceLoc at, const std::string &message);

  static bool isElement(const std::string &f);
  static std::string spellPath(const std::string &root,
                               const std::vector<std::string> &path);
  static bool isPrefix(const std::vector<std::string> &a,
                       const std::vector<std::string> &b);

  BindingPtr part(const BindingPtr &b, const std::vector<std::string> &path);

  std::optional<std::pair<BindingPtr, Move>>
  movedPart(const BindingPtr &b, const std::vector<std::string> &path,
            bool inside);

  bool wholeUsable(const BindingPtr &b, const std::vector<std::string> &path,
                   const Node &n);

  bool partsConsumed(const BindingPtr &b, Type t,
                     const std::vector<std::string> &path);

  bool owning(Type t);

  bool markedLinear(Type t);

  BindingPtr placeOf(const Node &n, std::vector<std::string> &path);

  struct Deeper {
    unsigned &depth;
    explicit Deeper(unsigned &d) : depth(d) { ++depth; }
    ~Deeper() { --depth; }
  };

  bool copied(Type t);

  bool usable(const BindingPtr &b, const Node &n);

  bool moveArgument(const Node &arg, Type t, const sema::FuncSig &sig,
                    const sema::Param &p);

  // The box `b` passed to `take` or `consume` over a concept (ADR 0046,
  // the cache-line amendment): emptied when they return `Ok`, so moved
  // from after the call, except in a match's `Err` arms (genMatch). Only
  // a local or a `moved` parameter can be left empty, since the checker
  // tracks nothing else.
  // A fact IRGen derives from the language's own rules, such as that a box
  // just made is full or that a gathered argument is the iteration's own:
  // a fact of the compiler, not a trusted `assume` of the program's (ADR
  // 0023), so the verifier does not count it as a premise (ADR 0098).
  mlir::Operation *derivedAssume(Location l, Value p) {
    mlir::Operation *op = create<contract::AssumeOp>(l, p);
    op->setAttr("pia.derived", b_.getUnitAttr());
    return op;
  }

  bool boxFull(const Node &at, Value v, Type t, const std::string &claim);

  bool fullForGeneric(const Node &arg, const TV &v, const sema::FuncSig &sig,
                      size_t i);

  bool emptyBox(const Node &arg, Type t, const sema::FuncSig &sig,
                const sema::Param &p);

  // --- `@linear` (#56) --------------------------------------------------

  void collectLinear(const Node &program);

  bool isConcurrent(Type t, unsigned depth = 0);

  // --- `@sealed` (#638) --------------------------------------------------

  // The record types marked `@sealed`, by name, with the module that
  // defines each and the modules it names as builders: no other module
  // may build one with a literal or replace one of its fields, so every
  // value of it came from those modules' functions. A lease is sealed so
  // that holding one proves an allocator made it (ADR 0120, step 9).
  struct Sealed {
    std::string module;
    std::vector<std::string> builders;
  };

  void collectSealed(const Node &program);

  // --- `@secret` (ADR 0104) ----------------------------------------------

  // The record types marked `@secret`, by name, with the module that
  // defines each: code of any other module may not read their fields, so
  // it can branch on a secret, index by one or divide by one only through
  // that module's functions. Contracts read them. `releases` are the
  // module's functions that make a secret public, which the attribute
  // names; the trust report lists every call of one.
  struct Secret {
    std::string module;
    std::vector<std::string> releases;
  };

  void collectSecret(const Node &program);

  const Secret *secretElsewhere(Type t);

  bool holdsSecret(Type t, unsigned depth = 0);

  bool secretOfPlain(Type t);

  bool mayRead(RecordType rt, const Node &at);

  bool markSecretRead(RecordType rt, const Node &at, mlir::Operation *read);

  bool isSecret(Type t);

  bool isRelease(llvm::StringRef callee);

  bool genTells(const Node &clause);
  bool genTellsEach(const Node &clause);
  // Whether only a call shows that the function `item` meets a contract: it
  // states a `tells` clause, or asks to be lent bytes (ADR 0148).
  static bool shownByCall(const Node &item) {
    return !lentClauses(&item).empty() ||
           llvm::any_of(item.kids[2]->kids, [](const syntax::NodePtr &c) {
             return c->kind == NodeKind::Tells;
           });
  }
  bool isPublic(Type t, unsigned depth = 0);
  void markPublic(mlir::func::FuncOp f, llvm::function_ref<bool(Value)> held);

  void checkSecrets(const Node &program);
  // Whether a value of type `t` is or holds a secret, of any module.
  bool isOrHoldsSecret(Type t);
  bool keepsSecret(Type t, unsigned depth = 0);
  // Marks each function that has a value of a `@secret` type.
  void markSecretHolders();

  R noSecretOp(const Node &n, const std::string &op, Type t);

  // --- `Sendable` and `Shareable` (#75) ----------------------------------

  // What a type says of itself: whether its values may be moved to another
  // task, and whether several tasks may borrow one at once.
  struct Crossing {
    bool sendable = false;
    bool shareable = false;
  };

  void collectCrossing(const Node &program);

  bool isHandle(Type t) const;

  std::optional<std::string> whyStays(Type t, bool Crossing::*may,
                                      std::set<const void *> inside = {});

  void checkShared(const Node &program);

  bool holdsOne(const std::set<const void *> &marked, Type t,
                unsigned depth = 0);
  bool migrates(Type t);
  bool sharesThread(mlir::func::FuncOp f);

  void checkMigrates(const Node &within, mlir::func::FuncOp f);

  const Sealed *sealedElsewhere(RecordType rt);
  // Whether only some modules may make a `rt`.
  bool isSealed(RecordType rt) const {
    return sealed_.contains(
        llvm::StringRef(rt.getName()).split('<').first.str());
  }

  bool mayBuild(RecordType rt, const Node &at, llvm::StringRef what);

  // --- `@side` (ADR 0144, section 4) --------------------------------------

  // The record types whose values hold a side of a state with a name, by
  // name: the state, the field that says of which name, and whether any number
  // of values may hold the side of one name.
  struct Side {
    std::string state, field;
    bool many = false;
  };

  void collectSides(const Node &program);
  const Side *sideOf(Type t) const;
  // Those that a `t` is, or holds.
  void sidesIn(Type t, llvm::SmallVectorImpl<const Side *> &out,
               unsigned depth = 0);
  bool holdsSide(Type t);
  std::set<std::string> sidesTaken(const sema::FuncSig &sig);
  bool sideMade(RecordType rt, const Node &n, const Node &id);
  void keepSides();
  void eachSide(Value v, Type t, std::set<std::string> &said, unsigned depth,
                llvm::function_ref<void(const Side &, Value)> each);
  bool handSides(const Node &n, Value v, Type t, const std::string &how);
  bool passSides(const Node &n, const sema::FuncSig &sig,
                 llvm::ArrayRef<Value> operands);
  bool captureSides(const Node &lam, const Captures &caps);
  void lambdaSides(const sema::FuncSig &sig);
  void checkSides(const Node &within, mlir::func::FuncOp f);

  bool ownsSlices(Type t, unsigned depth = 0);

  bool viewsSlices(Type t, unsigned depth = 0);

  bool ownsSlicesWithin(Type t);

  void markSlicesLent(Type t, unsigned depth = 0);

  // Calls `visit` on the function references a `t` holds, in itself, in a
  // field or in its elements, until it returns true.
  template <typename Visit>
  bool anyReference(Type t, Visit &&visit, unsigned depth = 0) {
    if (!t || depth > 8)
      return false;
    if (mlir::isa<mlir::FunctionType>(t))
      return visit(t);
    if (auto rt = mlir::dyn_cast<RecordType>(t))
      return llvm::any_of(rt.getFieldTypes(), [&](Type f) {
        return anyReference(f, visit, depth + 1);
      });
    if (Type e = elementType(t))
      return anyReference(e, visit, depth + 1);
    return false;
  }

  void markReferencesLent(Type t);

  bool holdsLentReferences(Type t);

  bool holdsLoans(Type t, unsigned depth = 0);
  static bool holdsSlices(Type t, unsigned depth = 0);

  bool isLinear(Type t);

  // --- lowerings (ADR 0065) -----------------------------------------

  const sema::TypeResolver::TypeLowering *typeLowering(Type t) const;

  bool spliceable(Type t);

  bool markLowering(const Node &attr, const sema::FuncSig &sig,
                    mlir::func::FuncOp fn, bool isExtern);

  mlir::DictionaryAttr loweringAccess(const sema::Param &p);

  mlir::DictionaryAttr loweringView(Type t,
                                    const sema::TypeResolver::TypeLowering &tl);

  bool markTypeLowering(const sema::Param &p,
                        const sema::TypeResolver::TypeLowering &tl,
                        mlir::func::FuncOp fn, unsigned i);

  // --- FFI (#55) -------------------------------------------------------

  static bool externSymbol(const Node &body, std::string &symbol);

  bool foreignType(Type t);

  static bool isStringList(const sema::Param &p);

  std::vector<std::pair<Type, std::string>> oneAddressPath(Type t);

  bool checkVariadic(const sema::FuncSig &sig);

  R genForeign(const Node &body, const std::string &symbol,
               const sema::FuncSig &sig, Block *entry);

  Type foreignRaw(Type t);

  Value toForeign(Location l, Value a);

  Value fromForeign(Location l, Value v, Type t);

  void bindForeignInout(Location l, ForeignOp op, llvm::ArrayRef<size_t> at,
                        llvm::ArrayRef<size_t> params,
                        const sema::FuncSig &sig);

  R genForeignSlice(const Node &body, const std::string &symbol,
                    const sema::FuncSig &sig, Block *entry);

  static std::optional<std::string> generatorOf(const Node &item);

  static std::string movedTo(const sema::FuncSig &sig);

  static std::string usesState(llvm::StringRef name, llvm::StringRef state);

  R genGeneratorOp(const Node &body, const Node &item, const sema::FuncSig &sig,
                   Block *entry);

  static constexpr const char *kYieldInSpread =
      "a 'yield' cannot suspend an iteration of a 'spread', whose iterations "
      "run at once";
  bool keepsAcross(const Node &n);

  // The objects packed into boxes, for checkPacked: where, their type, and
  // its functions as BoxOp has them.
  struct Packed {
    const Node *at;
    std::string type;
    std::vector<std::pair<std::string, std::string>> functions;
  };
  std::vector<Packed> packed_;
  void checkPacked();

  // The boxed types passesNoState has reported.
  std::set<std::string> stateInBox_;

  bool passesNoState(const Node &body, const BoxOp &box,
                     const std::string &entry, const sema::FuncSig &sig,
                     std::string_view what);

  R genBoxOp(const Node &body, const BoxOp &box, const sema::FuncSig &sig,
             Block *entry);

  void markLentLeaves(mlir::Operation *op, Type t);

  R genUnsafe(const Node &n, Type expected);

  R genView(const Node &n, Type expected);

  R genLoan(const Node &n, Type expected);

  static uint64_t plainBytes(Type t);
  bool anyBytes(Type t);

  uint64_t elementBytes(Type t);

  uint64_t recordBytes(Type t, bool raw = false);

  uint64_t rawBytes(Type t);

  uint64_t sliceBytes(Type e);

  uint64_t scalarBytes(Type f);

  uint64_t recordAlign(Type t);

  // A recursive variant's element in a buffer (ADR 0047), as codegen lays
  // it out (CoreTypes::addDatatypes): an LLVM struct of its tag and every
  // constructor's payload leaves, in order, a slice as its address and
  // length and spec-only state as nothing, each at its natural
  // alignment. `fills` is each field's value in the element a cast starts
  // with: the first constructor, its integers at their defaults, its
  // slices empty. None when a leaf is one a cast cannot make from bytes,
  // such as a fixed array. Codegen checks `bytes` against its data
  // layout, so the two cannot drift apart unseen.
  struct RecLayout {
    uint64_t bytes = 0;
    uint64_t align = 1;
    llvm::SmallVector<int64_t> fills;
  };

  std::optional<RecLayout> recLayout(RecType rec);

  static std::string termText(const Node &n, bool nested = false);

  static std::string dottedName(const Node &n);

  syntax::NodePtr typeNodeOf(const Node &a);

  Type appliedOperandType(const Node &a);

  R genSizeOf(const Node &n, Type expected);

  std::pair<Value, Value> countedBytes(Value have, Value size);

  bool fillsOver(const Node &n, const Node &arg, Value bytes);
  R genCast(const Node &n, Type expected);

  // --- `drop` (#85) -----------------------------------------------------

  void checkDrops();

  // A type has a drop when a `drop (x : moved t) : unit` is in scope: the
  // `Drop` concept, met by name like any other (ADR 0034). A generic one,
  // such as `drop (t : type) (b : moved box t)`, gives a drop to each type
  // its parameter deduces, as it would meet a requirement.
  bool hasDrop(Type t) { return !dropFor(t).empty(); }

  std::string dropFor(Type t);

  static std::string moduleOf(Type t);

  bool meetsDrop(const std::vector<sema::FuncSig *> &set, Type t);

  // Whether `name` is one irgen makes for a value whose owner is another
  // binding, or that nothing owns, such as `#match0`. A name a quote binds,
  // `x#derive`, is a local like any other, and so is `#own0`, which irgen
  // gives a value the source leaves without a name (ownedName).
  static bool internalName(llvm::StringRef name) {
    return name.starts_with("#") && !name.starts_with("#own");
  }

  // A fresh name for a value that the source gives none, such as what `_`
  // matches or a temporary, but that its scope owns and so drops.
  std::string ownedName() { return cat("#own", matchCounter_++); }

  // Whether a local of type `t` is dropped at the end of its scope: `t`
  // has a drop, or holds something that does (ADR 0072).
  bool droppable(Type t) {
    return t && !isLinear(t) && !isRefType(t) && (hasDrop(t) || dropsFields(t));
  }

  bool needsDrop(const BindingPtr &b);

  // Whether a value of `t` has one owner, which consumes or drops it: a
  // second copy would be dropped twice (#1805).
  bool hasOneOwner(Type t) {
    return isLinear(t) || hasDrop(t) || dropsFields(t);
  }

  bool dropsFields(Type t);

  void droppedFields(Type t, std::vector<std::string> &path,
                     std::vector<std::vector<std::string>> &out);

  const Node *keep(syntax::NodePtr n);

  // `#region n`, the memory of a `with_arena`: n fresh, zeroed bytes. The
  // arena's `mem` holds a view of them, which is what a value allocated
  // in the arena borrows.
  // Regions live on the stack, so they are kept small; larger ones wait
  // for pages over mmap.
  static constexpr uint64_t kMaxRegion = 1 << 20;
  R genRegion(const Node &n, Type expected);

  // `drop x`, marked so that it runs only where `x` is not consumed. A
  // record with no drop of its own drops each field that has one instead,
  // `drop x.b; drop x.c.d`, each where it was not moved out (#1241).
  const Node &dropNode(const BindingPtr &b, syntax::SourceLoc at) {
    return dropNode(syntax::makeNode(NodeKind::Name, at, b->name), b->type);
  }

  const Node &dropNode(syntax::NodePtr place, Type t);

  bool dropTemporary(const TV &v, syntax::SourceLoc at);

  bool emptiesBox(const Node &n);

  Value valueAt(Location l, const BindingPtr &b,
                const std::vector<std::string> &path);

  bool dropOverwritten(const BindingPtr &b, const Node &place, Type t);

  Value holdsNoLinear(Location l, Value v, Type t);

  bool noLinearLeft(const BindingPtr &b, const Node &place, Value v, Type t,
                    std::vector<std::string> &path, Value &claim);

  bool linearOverwritten(const BindingPtr &b, const Node &place, Type t);

  bool ownsPlace(const sema::Param &p);

  R genArgument(const Node &a, const sema::Param &p, Type expected);

  bool writeOverArguments(const sema::FuncSig &sig,
                          const std::vector<const Node *> &args);

  R dropPlace(const Node &call);

  R genDrop(const Node &n);

  R genFieldDrop(const Node &n);

  // --- Borrows (#70) ----------------------------------------------------

  static std::string withoutBorrowed(llvm::StringRef mods);

  using Lenders = std::vector<BindingPtr>;

  static void addLenders(Lenders &to, const Lenders &from);

  static std::vector<std::string> regionsOfFlags(llvm::StringRef flags);

  BindingPtr regionBinding(const std::string &r, const std::string &of = "");

  // A function that waits is proved as if nobody writes what it borrows until
  // it ends. Whoever runs while it is stopped may write module state, so it
  // borrows none (#75).
  template <typename Args>
  bool checkTaskLoans(const Node &n, const sema::FuncSig &sig,
                      const Args &args) {
    if (!contract_ && !ghost_ && isConcurrent(sig.result))
      for (const auto &a : args)
        if (BindingPtr b =
                a->kind == NodeKind::Index ? bufferNamed(*a) : nullptr)
          lentInParts_.insert(b.get());
    if (contract_ || ghost_ ||
        !(llvm::StringRef(n.flags).contains(kWaitedCall) ||
          (sig.item && hasFlag(*sig.item, "task_start"))))
      return true;
    for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i) {
      const sema::Param &p = sig.params[i];
      if (p.spec || p.isStatic || isConcurrent(p.type) || !holdsSlices(p.type))
        continue;
      BindingPtr root = rootOf(*args[i]);
      if ((root && root->state) ||
          llvm::any_of(lendersBehind(lendersOf(*args[i])),
                       [](const BindingPtr &x) { return x->ofState; })) {
        fail(*args[i],
             "a function that waits cannot borrow module state: others may "
             "change it while the function is stopped; pass it a copy, or let "
             "it read the state itself after each 'wait'");
        return false;
      }
    }
    return true;
  }

  void recordViewWiden(const sema::FuncSig &generic, Type t,
                       syntax::SourceLoc at);

  std::optional<int64_t> viewBoxBytes(Type t);

  static bool holdsLentField(Type t, unsigned depth = 0);

  bool holdsRegionField(Type t, unsigned depth = 0);

  void shareStorage(const sema::FuncSig &sig,
                    const std::vector<const Node *> &args, Lenders &lenders);
  bool sharesSlices(Type t, bool sealedOnly, unsigned depth = 0);
  Lenders sharedWith(const sema::Param &p, const Node &a, Type t, bool fresh);
  Lenders regionLenders(const sema::FuncSig &sig,
                        const std::vector<std::string> &regions,
                        const std::vector<const Node *> &args);

  BindingPtr fieldRoot(const Node &n);

  static void lendState(const BindingPtr &b);

  Lenders lendersOf(const Node &n);

  Lenders loansOf(const Node &n);
  static Lenders heldLenders(const Binding &b);

  static BindingPtr endsEarly(const Lenders &from);

  bool inProgramField(Type record, llvm::StringRef field);

  bool viewsOnlyProgram(Type t, bool program = false, unsigned depth = 0);

  bool keepsProgram(const Node &value, Type record, llvm::StringRef field,
                    const Lenders &from);

  // Whether this is the body of an instance of a generic, whose own check,
  // over unknown types, says what each region's loans are. An instance knows
  // less: what its elements borrow is mixed with them.
  bool instanceOnly() const { return inInstance_ && !defining_; }

  static std::string spellLender(const BindingPtr &x);

  std::string sayProgram(const BindingPtr &x);

  // Whether `from` names no lender but parameters' own loans, of parameters
  // this function may write or was given to keep (#1810).
  static bool onlyOwnLoans(const Lenders &from) {
    return llvm::all_of(from, [](const BindingPtr &x) { return x->selfOwned; });
  }

  BindingPtr frameArray(const Node &n);

  BindingPtr arrayLender(const Node &n, Value v);

  static const Node *wholeOf(const Node *n);

  void nameArrays(const BindingPtr &b, const Node &value);

  BindingPtr arraysWithin(const BindingPtr &b);

  void arrayLenders(const Node &n, Value v, Lenders &out);

  bool outlivesLoop(const BindingPtr &b, const Node &v);

  Lenders frameLenders(const Node &n);

  bool writable(const Node &n);

  static bool writableValue(const Binding &b);

  void passLenders(const Node &n, const Node &other);

  R genInstead(const Node &n, syntax::NodePtr made, Type expected = Type());

  void noteLenders(const Node &n, const TV &r);

  bool mayBorrow(Type t, unsigned depth = 0, bool inCode = false);

  bool writablePath(const Node &n);

  bool writableArgument(const Node &n);

  static bool writableBuffer(const Binding &b);

  static size_t endOffset(const Node &n);

  bool loopNames(const Binding &x, const Node &at);

  const Node *usedAfter(const BindingPtr &x, const Node &at,
                        bool inLoops = false);

  std::pair<BindingPtr, const Node *> writerOf(const BindingPtr &b,
                                               const Node &at);

  std::pair<BindingPtr, const Node *> borrowerOf(const BindingPtr &b,
                                                 const Node &at);

  std::string stillUsed(const BindingPtr &x, const Node &at, const Node *use);

  // Leaves out a buffer that `known` holds of, and says whether there was one.
  bool
  forgetBuffers(Location l, Value v, Type t, Type elem = Type(),
                llvm::ArrayRef<Value> except = {}, Value by = Value(),
                llvm::function_ref<bool(const StorageKey &)> known = nullptr);

  bool namedApart(const Binding &x, const StorageKey &key, Value by,
                  const std::set<Binding *> &written,
                  const std::set<Binding *> *rebound);

  void sliceLeaves(Location l, Value v, Type t,
                   llvm::SmallVectorImpl<Value> &out,
                   llvm::SmallVectorImpl<mlir::Operation *> &made);

  bool holdsEach(Location l, const Binding &x, llvm::ArrayRef<Value> self);

  static void eraseDeadFields(llvm::ArrayRef<mlir::Operation *> made);

  static bool lendsStorage(const BindingPtr &b);

  // --- what the slices in a buffer's elements view (#1715) -----------------
  //
  // The verifier sees a buffer of slices as an array of arrays, so an
  // element holds a copy of what its slice viewed when it was stored, and
  // a write to the viewed buffer does not reach it. Each binding that
  // holds such elements therefore keeps the bindings they may view
  // (`cells`), and a write to one of those forgets the elements' contents.
  // A call's result is the same: it may be a slice the call was given, and
  // the verifier knows of that only what the callee's contract says of its
  // elements at the call (#1810).

  static bool viewsStorage(Type t, unsigned depth = 0);

  bool holdsViews(Type t, bool shared = false, unsigned depth = 0);

  // What the slices in a value may view, as `viewedBy` finds it.
  struct Viewed {
    Lenders from;
    // Whether some slice came out of an element, or of a call that may have
    // passed on one it was given (#1810), so that what it views is known
    // only by `from`.
    bool element = false;
    // `from`, but for a value a call was given only to read its elements,
    // as `v` in `push v (get v 0)`.
    Lenders whole;
  };

  Type placeType(const Node &n, BindingPtr &root, bool &element);

  void viewedBy(const Node &n, Viewed &out, const Node *loop = nullptr,
                bool *inner = nullptr, std::set<std::string> *seen = nullptr,
                bool inCall = false);

  bool passesOn(const sema::FuncSig &sig);

  bool mayPassOn(const Node &f);

  void addViews(const BindingPtr &b, const Viewed &v, bool owned = false);

  static std::set<const Binding *> storageReached(const Lenders &from,
                                                  bool cells);

  static bool meet(const std::set<const Binding *> &a,
                   const std::set<const Binding *> &b);

  void forgetViews(Location l, const Lenders &written, Type elem,
                   Value by = Value(), const Binding *self = nullptr);

  void forgetViewed(Location l, Value v, Type t, Type elem, Value by,
                    bool whole);

  bool holdsElements(Type t, Type elem, unsigned depth = 0);

  void writtenElements(Type t, llvm::SmallVectorImpl<Type> &out,
                       unsigned depth = 0);

  void viewsOf(const BindingPtr &b, const Node &v);

  void noteSelfView(const BindingPtr &b, const Viewed &v, bool buffers = false);

  void rebound(const BindingPtr &b, const Node &v, Type field = Type());

  // The values made so far of a call's arguments, a record's fields or an
  // index's buffer, while the rest are generated. A later one may write
  // storage an earlier one views, and a write forgets what bindings knew, so
  // each that borrows, or may view something unseen, has a hidden binding
  // until then (#1814).
  struct Operands {
    Gen &g;
    std::vector<std::pair<size_t, std::string>> held;
    explicit Operands(Gen &gen) : g(gen) {}
    Operands(const Operands &) = delete;
    Operands &operator=(const Operands &) = delete;
    ~Operands() {
      for (auto &[scope, name] : held)
        if (scope < g.scopes_.size())
          g.scopes_[scope].erase(name);
    }

    void add(const Node &n, const TV &v) {
      if (g.contract_ || g.ghost_ || !v.value || !viewsStorage(v.type))
        return;
      auto b = std::make_shared<Binding>();
      b->name = "an argument";
      b->value = v.value;
      b->type = v.type;
      b->loopDepth = g.loopDepth_;
      g.rebound(b, n);
      // A place's own storage is one the verifier follows, and its name's
      // binding stands for the rest.
      const Node *root = &n;
      while ((root->kind == NodeKind::Field || root->kind == NodeKind::Index) &&
             !root->kids.empty())
        root = root->kids[0].get();
      if (root->kind != NodeKind::Name)
        b->lenders = g.lendersOf(n);
      if (n.kind != NodeKind::Name && !(b->cells.empty() && b->lenders.empty()))
        keep(std::move(b));
    }

    // The storage of an array literal, whose elements `views` adds to.
    BindingPtr array(const TV &v) {
      auto b = std::make_shared<Binding>();
      b->name = "an array literal";
      b->value = v.value;
      b->type = v.type;
      b->frame = true;
      b->loopDepth = g.loopDepth_;
      keep(b);
      return b;
    }

  private:
    void keep(BindingPtr b) {
      std::string name = cat("#operand", g.operandCount_++);
      held.emplace_back(g.scopes_.size() - 1, name);
      g.scopes_.back()[name] = std::move(b);
    }
  };

  void enterLoop(Location l, const Node &body);

  Lenders elementLenders(const Node &n, Type elem);

  static void lendElements(const BindingPtr &b, const Lenders &from);

  BindingPtr bufferNamed(const Node &n);

  void lendInto(const BindingPtr &b, const Lenders &from);

  void forgetBorrowers(Location l, const BindingPtr &lender, Type elem,
                       llvm::ArrayRef<Value> except = {},
                       Binding *skip = nullptr, bool castsOnly = false,
                       Value by = Value());

  void forgetCallLoans(Location l, const BindingPtr &lender, Type elem,
                       Value by, const std::set<Binding *> &rebound);

  // A lender forgetLoans follows.
  struct LoanWork {
    BindingPtr lender;
    bool any;  // its loans are forgotten whatever they view it as
    bool held; // it was reached through storage held without a loan
  };

  void forgetLoans(Location l, const BindingPtr &lender, Type elem,
                   llvm::ArrayRef<Value> except, Binding *skip, bool castsOnly,
                   Value by, const std::set<Binding *> *rebound);

  bool writesCaptures(Type t, unsigned depth = 0);

  bool keptOutOfSight(const sema::FuncSig &sig, size_t i, const Node &a,
                      const std::string &where, Lenders &from);

  void keepsType(Type t);

  bool hidesLoans(Type t, unsigned depth = 0);

  bool canBorrow(Type t, unsigned depth = 0);

  Lenders hiddenLoans(const sema::FuncSig &sig,
                      const std::vector<const Node *> &args);

  void handOnHidden(const sema::FuncSig &sig,
                    const std::vector<const Node *> &args,
                    const Lenders &hidden, Lenders &result);

  BindingPtr readOnlyLender(const Node &a, Type t);

  bool ownsWritable(Value v, Type t, unsigned depth = 0);

  bool holdsPlainSlice(Type t, unsigned depth = 0);

  bool mayView(Type to, Type from);
  void wroteFresh(Location l, const Binding &loan, const BindingPtr &writer,
                  Type elem, llvm::ArrayRef<Value> self, Value by);

  bool mayWriteLent(const Node &a, Value v, Type t);

  bool notKept(const BindingPtr &b, const Node &at,
               const std::set<Binding *> &through = {});

  static std::vector<BindingPtr>
  lendersBehind(const std::vector<BindingPtr> &from);

  static bool lentByParams(const BindingPtr &l);

  bool holdsCells(Type t, unsigned depth = 0);

  void wroteCells(const Node &at, Value buffer);

  static Value plainSlice(Value by);

  void forgetArray(Location l, Value array, Value by);

  bool wroteThrough(const Node &at, const BindingPtr &b, Value buffer,
                    Type elem);

  bool wroteThrough(const Node &at, const BindingPtr &b,
                    llvm::ArrayRef<Value> self, Type elem, Value by = Value(),
                    bool named = false, bool mayWrite = false);

  bool
  capturesWritten(const Node &n,
                  const std::vector<std::pair<std::string, BindingPtr>> &refs,
                  Value closure);

  bool keepsStorage(const Node &place, Type t, const std::string &how);

  bool loanApart(const BindingPtr &b, const Node &at, const std::string &callee,
                 bool writes);

  bool notLent(const BindingPtr &b, const Node &at, const std::string &how);

  bool borrowsEnd(const BindingPtr &b, const Node &n, const Node &body);

  void consumeValue(const BindingPtr &b, const Node &n);

  void consumeField(const Node &n, Type ft);

  void noteLentRead(const Node &n, Type ft);

  static std::string spelled(const Node &n);

  std::string loanIn(const Node &n, bool *captured = nullptr);

  bool readCapture(Type closure, llvm::StringRef field);

  bool notThroughLoan(const Node &n, const std::string &how);

  void unconsume(const Node &n);

  bool consumed(const BindingPtr &b, syntax::SourceLoc at);

  bool checkLoopMoves();

  void mergeMoves(const std::map<BindingPtr, Move> &thenMoves);

  R genIf(const Node &n, Type expected);

  std::optional<std::pair<TV, TV>> genRange(const Node &range);

  std::optional<llvm::APInt> literalValue(const Node &n);

  static std::optional<llvm::APInt> unsuffixedInt(const Node &n);

  std::optional<std::pair<TV, TV>> genLiteralBound(const Node &lit,
                                                   const llvm::APInt &v,
                                                   const Node &other,
                                                   bool litFirst);

  bool genLoopAnnots(const Node &annots);

  static int setOpOf(const Node &n);

  static bool isRangeMove(llvm::StringRef f);

  // A pipeline stage of a walk's source, `filter p v`, `map g v`, `take n
  // v`, `drop n v`, `take_while p v`, `enumerate v` or `zip w v` (`v |>
  // filter p` in the prelude): its kind and argument, or null for any
  // other expression. `next` is set to the view it adapts. `#count n v` is a
  // hidden stage a consumer adds: it counts the entries that reach it
  // into the local n; `#enumerate i v` is a view value's enumerate,
  // which goes on from position i.
  enum class StageKind {
    Filter,
    Map,
    Take,
    Drop,
    TakeWhile,
    Enumerate,
    Zip,
    Count
  };
  struct Stage {
    StageKind kind;
    // The function, count, counter or zip's other view; null for
    // enumerate.
    const Node *fn;
    bool keep() const { return kind == StageKind::Filter; }
    // Whether the entry it gives is the entry it takes.
    bool passes() const {
      return kind != StageKind::Map && kind != StageKind::Enumerate &&
             kind != StageKind::Zip;
    }
    // Whether it is one of filter and map, which fold into a predicate.
    bool folds() const {
      return kind == StageKind::Filter || kind == StageKind::Map;
    }
  };
  static const char *stageName(StageKind k);
  static std::optional<Stage> stageOf(const Node &n, const Node *&next);

  syntax::NodePtr applyStage(const Node &f, const std::string &x,
                             syntax::SourceLoc at);

  // --- views that escape (ADR 0105, section 5, amended 2026-12-11) ---
  //
  // A pipeline used as a value, rather than walked or consumed where it
  // is written, is a record of Pia.Range: `m.[lo .. hi]` is a
  // `range_view c k { src; lo; hi }` that holds m by loan, and each stage
  // wraps it, `filter_view v f { inner; pred }` or `map_view v g { inner;
  // func }`, with the stage's lambda as its closure. Where such a value
  // is walked or consumed, its type is peeled back into the stages over
  // `v.src.[v.lo .. v.hi]`, and the walk is the inlined one.

  // Which Pia.Range view `t` is: 0 a range, 1 a filter, 2 a map, 3 a
  // take, 4 a drop, 5 a take_while, 6 an enumerate, or -1. A stage's
  // kind is `stageOfView` of it.
  static constexpr const char *kViewTypes[] = {
      "Pia.Range.range_view",     "Pia.Range.filter_view",
      "Pia.Range.map_view",       "Pia.Range.take_view",
      "Pia.Range.drop_view",      "Pia.Range.take_while_view",
      "Pia.Range.enumerate_view", "Pia.Range.zip_view"};
  static StageKind stageOfView(int kind) {
    static const StageKind kinds[] = {
        StageKind::Filter,    StageKind::Filter, StageKind::Map,
        StageKind::Take,      StageKind::Drop,   StageKind::TakeWhile,
        StageKind::Enumerate, StageKind::Zip};
    return kinds[kind];
  }
  static const char *viewArgField(StageKind k);
  static bool callsArg(StageKind k);
  int viewKind(Type t);

  bool isFrame(Type t);
  static bool isTaskFrame(Type t);
  bool makesFrame(const sema::FuncSig &s);
  bool overFrame(const Node &v);

  std::vector<Type> walkTypes(RecordType rt, const char *what, size_t arity);

  RecordType rangeViewSource(const Node &n);

  bool escapingView(const Node &n);

  Type viewElement(Type t);

  // `(usize, e)`, the tuple `enumerate` gives (ADR 0112).
  Type indexed(Type e, syntax::SourceLoc at) {
    return types_.instantiate("__pia_tuple2", {types_.usize(), e}, at);
  }

  R genView(const Node &n);

  // A view value `v` (a name, or a field of one) taken back apart for a
  // walk or a consumer: hidden locals for its container, bounds and each
  // stage's closure, and the pipeline over them, innermost stage first.
  struct Expanded {
    std::vector<std::pair<std::string, syntax::NodePtr>> lets;
    syntax::NodePtr source;
  };
  Expanded expandView(const Node &v, Type t, syntax::SourceLoc at);

  static syntax::NodePtr stageNode(StageKind kind, syntax::NodePtr f,
                                   syntax::NodePtr v, syntax::SourceLoc at);
  static syntax::NodePtr stageNode(const Stage &st, syntax::NodePtr v,
                                   syntax::SourceLoc at);

  syntax::NodePtr
  wrapLets(std::vector<std::pair<std::string, syntax::NodePtr>> &lets,
           syntax::NodePtr body, syntax::SourceLoc at);

  Type placeType(const Node &v);
  std::optional<Type> viewValue(const Node &v);

  bool returnsView(const Node &v);
  bool returnsFrame(const Node &v);
  bool resultsAre(const Node &v,
                  llvm::function_ref<bool(const sema::FuncSig *)> is);

  syntax::NodePtr
  bindViewCall(const Node &call, const std::vector<Stage> &stages,
               llvm::function_ref<syntax::NodePtr(syntax::NodePtr)> replace,
               syntax::SourceLoc at);

  bool viewStagesCallable(const Node &at, Type t);

  R consumeByWalk(const Node &n, const Node &pipeline, int what, const Node *q,
                  Type expected);

  R foldByWalk(const Node &n, const Node &pipeline, Type expected);

  Type entryType(const Node &pipeline);

  std::optional<R> genRangeConsumer(const Node &n, Type expected);

  R genBoxWalk(const Node &n, const Node &src, const BindingPtr &b);

  bool zipsIn(Type t);
  bool pipelineZips(const Node &v);

  R genZipWalk(const Node &n);

  R genWalk(const Node &n);

  R genFor(const Node &n);

  // --- spread (ADR 0060) --------------------------------------------------

  // The innermost `spread` being generated: its loop variable, and for each
  // buffer the body writes, the owner array that says which of its cells an
  // iteration owns (none: the identity, iteration i owns cell i).
  // The cells an iteration owns when they are not cell `i` or an owner
  // array's (#76): those from `base` on, in tiles of `size`, or the one that
  // gives `i` when `lead` is added. Which iteration owns a cell is a function
  // of the cell, so no two share one.
  struct SpreadTile {
    Value base, size, lead; // each null when it changes nothing
    std::string text;       // `c = i - lo`, for a goal's claim
    Value view;             // the buffer, when it is a record's field
  };

  struct SpreadScope {
    std::string var;
    Value iv;                          // the loop variable, at its range type
    std::set<const Binding *> outside; // the bindings in scope before it
    std::set<std::string> written;     // the buffers the body writes
    std::map<std::string, BindingPtr> owners;
    std::map<std::string, SpreadTile> tiles;
    std::vector<mlir::Operation *> tileReads; // the reads of fields for them
    bool footprint = false; // a function's @owns, not a spread
    // Collectives (ADR 0086): the range, the buffers a collective published,
    // readable everywhere until the next collective, and the if, for and
    // while statements that hold a collective, which are barriers.
    Value lo, hi;
    std::set<std::string> halo;
    std::set<const Node *> compounds;
    bool collectives = false;
    // The spread's range, and the invariants of the loops around the code
    // being generated that hold a collective, with their loop variables:
    // at each collective every iteration proves its own instance and
    // learns every other's (ADR 0089).
    const Node *range = nullptr;
    std::vector<const Node *> shared;
    std::set<std::string> loopVars;
    // The loads, stores, copies and calls of the body's code, each with
    // the buffers a collective had published there, and the accesses that
    // have their goal already (ownedHere): checkSpreadAccesses.
    std::vector<std::pair<mlir::Operation *, std::set<std::string>>> accesses;
    std::set<std::pair<void *, void *>> goals; // the buffer and the index
  };
  std::optional<SpreadScope> spread_;

  void noteSpreadAccess(mlir::Operation *op);

  // --- the cells lent to tasks (#76), in TaskCells.cpp ---------------------

  struct TaskCells;

  void noteTaskAccess(mlir::Operation *op);

  void whoHolds(mlir::Region &in, llvm::SetVector<Value> &held);

  static bool stillHeld(const llvm::SetVector<Value> &held, mlir::Operation *p);

  Value sayAgain(Value v, mlir::Operation *p,
                 llvm::ArrayRef<mlir::Operation *> varied,
                 mlir::IRMapping &map);

  std::optional<std::pair<Value, Value>>
  cellsAt(Location l, const TaskCells &c, mlir::Operation *p,
          llvm::ArrayRef<mlir::Operation *> varied, mlir::IRMapping &map);

  bool apartFromTask(const Node &n, const TaskCells &a, const TaskCells &loan,
                     llvm::ArrayRef<mlir::Operation *> varied,
                     mlir::Operation *earlier);

  bool checkTaskCells(const Node &n, mlir::Region &in);

  void collectWrittenBuffers(const Node &n, std::set<std::string> &out);

  const Node *strayUse(const Node &n, const Node *parent,
                       const std::set<std::string> &written);

  bool ownedHere(const Node &at, const BindingPtr &buf, Value idx, bool write);

  contract::AssertOp accessGoal(Location l, Value ok,
                                llvm::ArrayRef<Value> access,
                                const std::string &name, bool write);

  // --- every access of a spread's body (#1688) -----------------------------
  //
  // ownedHere makes the goals of accesses written `name.[e]`. A buffer can
  // be reached in other ways: a field of an element, a slice or a record's
  // buffer passed to a call, a view made before the spread or in its body,
  // a call of a generic function. So once the body is generated, each op in
  // it that reaches a buffer is looked at, whatever its source was: a
  // buffer that some iteration may write is accessed only at cells the
  // iteration owns.

  // One buffer an op of the body reaches.
  struct SpreadAccess {
    mlir::Operation *op;
    Value buffer; // as the op has it
    Value index;  // of a load or store; null for the whole buffer
    bool write;
    bool published;     // by a collective, so every iteration may read it
    std::string callee; // the function it is passed to
    // The buffer it is a view of that was there before the body, and the
    // slices taken of it since, innermost last. No view when it is reached
    // in a way that does not say which of its cells are meant, such as
    // through a call's result.
    Value view;
    llvm::SmallVector<SliceOp> slices;
    std::vector<StorageKey> storage;
  };

  static bool before(Value v, mlir::Region &in);

  void collectStorage(Value v, mlir::Region &in, std::vector<StorageKey> &out,
                      std::set<void *> &seen);

  bool holdsStorage(Type t, unsigned depth = 0);

  void storageLeaves(Location l, Value v, llvm::SmallVectorImpl<Value> &out,
                     llvm::SmallVectorImpl<mlir::Operation *> &reads,
                     unsigned depth = 0);

  void placeAccess(SpreadAccess &a, mlir::Region &in, OpBuilder &start,
                   llvm::SmallVectorImpl<mlir::Operation *> &reads);

  // Two buffer values that are one view: the same value, or the same field
  // of one record.
  static bool sameView(Value a, Value b) {
    return a && b && sameStorage(fieldSource(a), fieldSource(b));
  }

  static bool mayMeet(
      const SpreadAccess &a, const SpreadAccess &b,
      llvm::function_ref<bool(const StorageKey &, const StorageKey &)> lent);

  BindingPtr bindingOf(Value v);

  void lentFrom(Value v, mlir::Region &in, std::set<const Binding *> &out,
                std::set<void *> &seen);
  static void lentFrom(const BindingPtr &b, std::set<const Binding *> &out);

  std::string viewName(Value v);

  bool checkSpreadAccesses(
      const Node &n, mlir::Region &in, mlir::Operation *loop,
      std::vector<std::pair<Value, BindingPtr>> *found = nullptr);

  bool isSpecState(Value v);

  BindingPtr ownerOfView(Value view);

  const SpreadTile *tileOfView(Value view);
  const SpreadTile *tileOfView(const SpreadScope &sc, Value view);
  Value placeView(Location l, const Node &n, SpreadScope &sc);

  contract::HavocOthersOp forgetOthers(Location l, Value buffer, Value iv,
                                       const BindingPtr &owner,
                                       const SpreadTile *tile);

  std::string ownedBy(const BindingPtr &owner, const SpreadTile *tile);

  std::pair<Value, Value> tileEnds(Location l, const SpreadTile &tile);

  Value inTile(Location l, Value c, const SpreadTile *tile);

  // An index of a spread's body as `scale * var + rest`, read from its text.
  struct TileIndex {
    const Node *scale = nullptr; // null for 1, when `scaled`
    bool scaled = false;         // whether the loop variable is in it
    std::multiset<std::string> plus, minus; // names from before the spread
    uint64_t literal = 0;
  };

  BindingPtr tileName(const Node &n, const SpreadScope &sc);

  static std::optional<uint64_t> tileLiteral(const Node &n);

  static char indexOp(const Node &n, const Node *&a, const Node *&c);

  bool readIndex(const Node &n, bool add, const SpreadScope &sc,
                 const std::map<std::string, const Node *> &lets,
                 TileIndex &out, unsigned depth = 0);

  void findTiles(Location l, const Node &body, SpreadScope &sc);

  void ownedAccess(const SpreadAccess &a, const std::string &name,
                   const BindingPtr &owner);

  Value ownedCell(Location l, Value c, Value at, const BindingPtr &owner);

  void failAt(const Node &n, Location l, const std::string &message);

  bool holdsCode(Type t, unsigned depth = 0);

  void checkGenerators(const Node &program);

  void checkOneTask(const Node &program);
  void checkBlocking(const Node &program);
  void checkLocked(const Node &program);
  void checkAcquires(const Node &program);
  std::optional<std::optional<unsigned>> acquiredLevel(const Node &a);

  // The `@owns` attributes of the function being generated.
  std::vector<const Node *> owns_;

  bool footprintScope(const Node &item);

  // Where a callee's `@owns(buf, owner, b)` puts its buffer, owner and
  // owner value among its parameters.
  struct Footprint {
    size_t buf, owner, b;
  };
  std::vector<Footprint> footprintsOf(const sema::FuncSig &sig);

  static bool readOnlyParam(const sema::Param &p);

  bool checkFootprintCall(const Node &n, const sema::FuncSig &sig,
                          const std::vector<const Node *> &args);

  R genSpread(const Node &n);

  // --- collectives (ADR 0086) ---------------------------------------------

  // The if, for or while being generated as a barrier, so that the hook in
  // genExprOf lets it through the second time.
  const Node *inCompound_ = nullptr;

  // The call being generated as a collective's, so that genApply's hook
  // lets it through to overload resolution.
  const Node *inCollective_ = nullptr;

  static const Node *collectiveAttrOf(const Node *item);

  std::vector<size_t> gatheredOf(const sema::FuncSig &sig);

  std::vector<bool> rangeParamsOf(const sema::FuncSig &sig);

  std::vector<size_t> gatheredArgsOf(const sema::FuncSig &sig);

  const sema::FuncSig *collectiveSig(const std::string &name);

  bool isCollective(const Node &n);

  bool markCollective(const Node &attr, const sema::FuncSig &sig,
                      mlir::func::FuncOp fn, bool isExtern);

  bool spreadBarrier(Location l);

  bool sharedArgument(const Node &arg);

  bool shareGathered(Location l, const Node &arg, const std::string &tmp);

  bool shareInvariant(Location l, const Node &inv);

  const Node *ownValueIn(const Node &n, const std::set<std::string> &bound);

  R genCollectiveCompound(const Node &n, Type expected);

  R genCollectiveApply(const Node &n, const std::string &name, Type expected);

  // The protocol check (ADR 0086, section 2): every collective is reached
  // under uniform control flow, so every iteration issues the same
  // sequence, and no per-iteration value crosses a collective, so codegen
  // can run the code between collectives as separate parallel loops.
  struct Protocol {
    struct Local {
      bool uniform;
      int phase;
    };
    std::map<std::string, Local> locals;
    std::map<const Node *, bool> holds;
    std::set<std::string> assigned;
    int phase = 0;
  };

  bool holdsCollective(const Node &n, Protocol &p);

  bool uniformExpr(const Node &n, const SpreadScope &sc, const Protocol &p);

  bool checkProtocol(const Node &body, SpreadScope &sc);

  bool walkProtocol(const Node &n, SpreadScope &sc, Protocol &p,
                    const std::string &why);

  const Node *gpuFunction(const std::string &name);

  Value gpuStatus(const Node &n);

  R gpuItem(const Node &n, const std::string &name, bool isResult);

  R genWhile(const Node &n);

  // --- `?` and `handle` (ADR 0028) -----------------------------------

  // The scopes a `?` can leave (ADR 0028): the function body, and each
  // `handle` inside it. A deque, so a frame stays put while inner ones come
  // and go.
  struct Frame {
    const Node *handle = nullptr; // null for the function body
    Type result;                  // the function's result type, if written
    std::string function;
    // The nodes whose value is the scope's value: a `?` there can end the
    // scope, since nothing after it in the scope still needs a value.
    std::set<const Node *> tails;
    unsigned loops = 0; // loops open inside the scope
    unsigned sites = 0; // the `?`s that reach the handler
    std::set<const Node *> armsUsed;
    std::set<std::string> binds; // the names the handled scope binds
    // The `defer`s registered so far in the scope, outermost first: a `?`
    // that leaves the scope runs them, innermost first, before its error
    // reaches the handler or the caller.
    std::vector<const Node *> defers;
    // The most `defer?`s that one path through the scope registers: with
    // any, the scope's errors are a `cleanup_error`.
    unsigned fallible = 0;
    Type raised; // the last error type a `?` of the scope passed on
  };

  static bool isFallibleDefer(const Node &n) {
    return n.kind == NodeKind::Defer && n.flags == "?";
  }

  static unsigned fallibleDefers(const Node &root);

  static void desugarArenas(syntax::NodePtr &n);

  static bool madeBeforeCall(mlir::Operation *prev, mlir::Operation *call);

  static bool mentionsOutsideOld(const Node &root, llvm::StringRef name);

  static bool oldReadsNoBuffer(const Node &root);

  static bool mentions(const Node &root, llvm::StringRef name);

  static bool namesType(const Node &root, llvm::StringRef name);

  static std::set<size_t> tupleArities(const Node &program);

  static bool definesItem(const Node &program, llvm::StringRef name);

  static bool placesOnGpu(const Node &root);
  // The nodes of gpuPrelude_'s one function: its parameter's type, its
  // result's type and its body.
  static const Node *findKind(const Node &root, NodeKind kind) {
    return firstNode(root, [&](const Node &n) { return n.kind == kind; });
  }
  static bool definesResult(const Node &root);
  //
  // A `?` ends its scope early, so it must sit where the rest of the scope
  // is all that follows it: in a tail of the scope, unconditionally
  // evaluated. There it becomes an `if` on the result's tag: `Ok` goes on
  // with the rest of the scope, holding the payload where the `?` was, and
  // `Err` becomes the scope's value, either `Err e` returned to the caller
  // or the handler's arms for that error, generated at this `?`. So each
  // arm is checked and proved once per `?` that can reach it, knowing only
  // what holds there.

  // Counts the loops open in the innermost scope, whose bodies a `?` cannot
  // leave without a handler of their own.
  struct LoopScope {
    std::deque<Frame> &frames;
    explicit LoopScope(std::deque<Frame> &f) : frames(f) {
      if (!frames.empty())
        ++frames.back().loops;
    }
    ~LoopScope() {
      if (!frames.empty())
        --frames.back().loops;
    }
  };

  void addTails(const Node &root);

  static const Node *hoistable(const Node &root);

  static bool hasTry(const Node &root);

  static syntax::NodePtr cloneWith(const Node &n, const Node *target,
                                   syntax::NodePtr &replacement);

  static const Node &corePattern(const Node &p) {
    return p.kind == NodeKind::PAs ? *p.kids[0] : p;
  }

  bool isResultType(Type t) const;

  bool mustUse(const TV &v, const Node &at);

  std::string tryMisplaced() const;

  static std::string where(const Node &n) {
    return cat(n.loc.line, ":", n.loc.column);
  }

  void collectBinds(const Node &root, std::set<std::string> &out) const;

  const Node *unboundHere(const Node &root, const Frame &f,
                          const std::set<std::string> &own);

  std::optional<std::vector<const Node *>> armsFor(const Node &t, Type err,
                                                   Frame &f);

  R genTry(const Node &n, const Node &t, Type expected);

  R genDefer(const Node &n, Type expected);

  static const Node *firstTry(const Node &root);

  static syntax::NodePtr withCleanup(const Node &n, const Node &d);

  static syntax::NodePtr armsAssigned(const Frame &f);

  bool failableResult(const Node &at, const Frame &f, Type err);

  void errorKeptGoal(Location l, Value raised, Value now);

  syntax::NodePtr armsOfCleanup(const Node &at, Frame &f,
                                const std::string &kind,
                                const std::string &payload,
                                const std::string &whole);

  static syntax::NodePtr letOf(const std::string &name, const std::string &type,
                               syntax::NodePtr value, syntax::NodePtr body,
                               syntax::SourceLoc at);

  R genFallibleExit(const Node &n, Type expected);

  bool cleanupTypes(const Node &n, const Frame &f, Type wants,
                    const std::vector<Type> &ran,
                    const std::vector<Type> &errors, size_t missing);

  std::string notUnit(Type t);

  R genCleanup(const Node &n, Type expected);

  R genHandle(const Node &n, Type expected);

  R genReferenceLet(const Node &n, Type expected);

  mlir::FunctionType referenceType(const Arrow &arrow, const Node &at);

  std::optional<std::string> referenceProxy(const std::string &name,
                                            const Arrow &arrow,
                                            mlir::FunctionType ft,
                                            const Node &use);

  std::optional<std::string> liftedReference(const Node &fn, const Arrow &arrow,
                                             const std::string &what);

  R referenceValue(const Node &value, const Arrow &arrow, mlir::FunctionType ft,
                   const std::string &what);

  R genMutableReferenceLet(const Node &n, Type expected);

  R referenceFieldValue(RecordType rt, unsigned i, const Node &value);

  static RecordType fieldRecord(const TV &v);

  static bool hasContract(const Node &a);

  bool bareReference(const Node &at);

  bool holdsReference(Type t);

  std::optional<std::string> arrowField(Type t);

  R genFieldReferenceCall(const Node &n, Type expected = Type());

  static void arrowParams(const Arrow &arrow, Node &params, Node &call,
                          syntax::SourceLoc at);

  std::optional<std::string>
  arrowFunction(const std::string &symbol, const Arrow &arrow, NodePtr call,
                const std::string &first, Type firstType, bool env,
                syntax::SourceLoc at, bool proxy, Node *argsTo = nullptr);

  R genBorrowedCall(const Node &n, const BindingPtr &h);

  std::optional<std::string> borrowedAdapter(const std::string &target,
                                             Type closureType, bool writes,
                                             const Arrow &arrow, RecordType rt,
                                             syntax::SourceLoc at);

  R genStackOf(const Node &n);

  R genBorrowedArgument(const Node &a, const sema::FuncSig &sig, size_t i);

  R genStoredAsBorrowed(const Node &a, Value ref, const std::string &name,
                        const Node &arrowNode, RecordType rt,
                        const Arrow &arrow, const std::string &what);

  R genEnvReferenceCall(const Node &body, const sema::FuncSig &sig,
                        Block *entry);

  std::optional<std::string> closureUnpack(Type closureType,
                                           syntax::SourceLoc at);

  R genClosureUnpack(const Node &body, const sema::FuncSig &sig, Block *entry);

  std::optional<std::string> closureStore(Type closureType,
                                          syntax::SourceLoc at);

  R genClosureStore(const Node &body, Block *entry);

  R genReferenceCall(const Node &n, const BindingPtr &h, Type expected);

  static NodePtr withUnit(const Node &body, const std::string &name);

  R genLetIn(const Node &n, Type expected);

  R genQuantifier(const Node &n, size_t index);

  Options options_;
  mlir::MLIRContext &ctx_;
  OpBuilder b_;
  mlir::StringAttr file_;
  syntax::Diagnostics &diags_;
  sema::TypeResolver types_;
  mlir::ModuleOp module_;
  // With -g: each box over a concept, by its type's name, and what the
  // module packs in it: {descriptor, type} (`pia.debug_boxes`).
  std::map<std::string, llvm::SmallVector<mlir::Attribute>> debugBoxes_;
  std::map<std::string, sema::FuncSig> sigs_;
  std::map<std::string, Constant> consts_;
  // `let greeting = "Hello"`: the text of each constant `[u8]`, which is not
  // a `literal` when its type is written as `[u8]`.
  struct ConstantText {
    std::string text;
    bool plain;
  };
  std::map<std::string, ConstantText> texts_;
  std::map<std::string, EmbedEntry> embeds_;
  // Exported function symbols (ADR 0039), each with its module's path, or
  // empty for a plain C name.
  std::map<std::string, std::string> exports_;
  // The interface entry of each, by symbol.
  std::map<std::string, const Node *> entries_;
  // The functions that each function waits on, by symbol.
  std::map<std::string, std::set<std::string>> waitsOn_;
  // The module whose functions the code being generated may call by their
  // own names: the module of an imported generic function or concept.
  std::string adlModule_;
  // While a concept is checked, the modules of the records it is checked
  // at (unmet).
  std::vector<std::string> argModules_;
  // Each exported function's name for linking and its C entry point.
  std::map<std::string, std::string> linkNames_;
  // The exported functions whose C entry points keep their plain names.
  std::set<std::string> abiC_;
  // The program's top-level type items, by name.
  std::vector<std::pair<std::string, const Node *>> typeItems_;
  unsigned matchCounter_ = 0;
  std::vector<syntax::NodePtr> matchTrees_;
  std::deque<Frame> frames_;
  // The locals moved so far on the path being generated (`moved`), and the
  // loops open there.
  std::map<BindingPtr, Move> moved_;
  // A part of a local or parameter that a pattern moved out (ADR 0112,
  // section 2), by its lender and field path: it stands in `moved_` as a
  // binding of its own, so branches and loops merge its moves as theirs.
  std::map<std::pair<Binding *, std::string>, BindingPtr> parts_;
  std::set<BindingPtr> partOwners_; // the bindings `parts_` is keyed by
  // Generating the object of a field read, `p` in `p.0`, whose path the
  // read checks against moved parts; or the scrutinee of a `match`, whose
  // pattern does.
  bool inFieldChain_ = false;
  bool matchSource_ = false;
  // The `let`s a pattern's ref binders desugar to: what each refers to.
  struct RefLet {
    BindingPtr source;
    std::vector<std::string> path;
    std::string mode;            // "borrowed" or "inout"
    const Node *place = nullptr; // the source as written
    // A variant's payload, `Some (inout x)`: the constructor the write
    // back applies, `place <- Some x`, rather than a field of `place`.
    std::string ctor;
  };
  std::map<const Node *, RefLet> refLets_;
  // The assignments that write an `inout` binder back into its source.
  bool writingBack_ = false;
  // The box the last `take` or `consume` emptied, and its argument.
  std::pair<BindingPtr, const Node *> lastEmptied_;
  // The bodies of `Err` arms where that box is still full.
  std::map<const Node *, BindingPtr> unmoveAt_;
  // Elements of buffers that own their slices read as values: moved out
  // of a writable buffer, with the store that empties the one left behind,
  // or copied out of one that cannot be written (ADR 0048, section 6).
  std::map<const Node *, mlir::Operation *> movedOut_;
  // What is assumed of an element moved out of an `unsafe view`, by the store
  // that marks the move: a read that turns out to be a borrow assumes nothing.
  llvm::DenseMap<mlir::Operation *, mlir::Operation *> viewFacts_;
  // The buffer each element in `movedOut_` was read from, which it is lent
  // from if the read turns out to be a borrow.
  std::map<const Node *, BindingPtr> elementRoots_;
  std::map<const Node *, syntax::SourceLoc> copiedOut_;
  // Field reads through a loan a record field holds (ADR 0105): every read
  // that reaches a field marked `borrowed`, as `v.src` and `v.src.inner`.
  std::set<const Node *> lentReads_;
  // Those read as values of a type that owns something: each would move
  // the lender's value out, so each is an error unless the read turns out
  // to be a borrow (`unconsume`). With what the message names.
  std::map<const Node *, std::pair<syntax::SourceLoc, std::string>> lentMoves_;
  // Elements that are @linear or have a drop but hold no slices, read as
  // values: nothing can empty the slot left behind, so each is an error
  // unless the read turns out to be a borrow (#1210).
  std::map<const Node *, std::pair<syntax::SourceLoc, Type>> copiedOwner_;
  // Generating one of the launch's functions, a module's init or its drop
  // at exit, which moves each state out of its global (#1210).
  bool launchItem_ = false;
  // Generating an instance of a generic, whose type arguments are known.
  bool inInstance_ = false;
  // Those types.
  std::vector<Type> instanceTypes_;
  unsigned loopDepth_ = 0;
  // How many quantifiers enclose the expression being generated.
  unsigned quantifierDepth_ = 0;
  // Whether what a type says of its value counts the elements of its slices
  // (typeFacts), as the range of a quantifier does. In code each element was
  // checked when it was stored (keepsType).
  bool sliceFacts_ = false;
  // Whether it counts what a recursive value's payload says: of none, of those
  // that spec fields hold, or of all. Only code shows it of what it makes.
  enum class Recs { none, spec, all };
  Recs recs_ = Recs::spec;
  Recs recsIn(RecordType rec, unsigned i) const;
  // Whether it counts nothing else, and is within a recursive value.
  bool onlyRecs_ = false, inRec_ = false;
  // Whether the array being made is spec state (genLocalArray).
  bool specArray_ = false;
  // The recursive types that a quantifier or an axiom ranges over, and
  // those that they hold (quantifyRecursive).
  std::set<std::string> quantifiedRecs_;
  // What each expression generated so far is borrowed from (#70).
  std::map<const Node *, std::vector<BindingPtr>> lent_;
  // What a number is known to be the address of (genPointer, takeLent). What
  // an `assume` says of one in a branch or a loop's body holds only there, and
  // is in a block that may not be in its region yet: such code runs under a
  // copy (`Addresses here(addresses_, addresses_)`).
  using Addresses = llvm::SaveAndRestore<llvm::DenseMap<Value, Known>>;
  llvm::DenseMap<Value, Known> addresses_;
  // The arrays with no name that slices view (arrayLender).
  std::map<const Node *, BindingPtr> temporaries_;
  // The calls whose result may be a slice they were given, with no loan in
  // its type that says so (#1810).
  std::set<const Node *> passedOn_;
  unsigned operandCount_ = 0; // names Operands' hidden bindings
  // What a record literal holds without borrowing it (#677): heldBy.
  std::map<const Node *, std::vector<BindingPtr>> held_;
  std::map<std::string, BindingPtr> regionBindings_; // per function
  std::set<const void *> lentTypes_; // the types borrowed results borrow
  // The result types of calls that keep the loans of what is moved into them
  // (Binding::kept), and the records in them.
  std::set<const void *> keptTypes_;
  // The names of the record types that may hold a loan their fields do not
  // show (sema::typesThatHideLoans), whichever function is generated first.
  std::map<std::string, bool> hiding_;
  llvm::DenseSet<const Node *> operands_; // see markOperand
  std::set<const Node *> writable_; // borrowed buffers that may be written
  // The `let`s irgen makes, for a pattern's binders and the like, which
  // need no `mutable` to be written through (#1166).
  std::set<const Node *> madeLets_;
  // The binders a match makes for parts of a value this function only
  // borrows (#1241).
  std::set<const Node *> borrowedLets_;
  // `let r = m.[k]`'s value, which lends the ref itself (ADR 0103).
  const Node *refLet_ = nullptr;
  unsigned walkCount_ = 0;
  // The hidden local that walks a generator, and what a debugger calls it.
  std::map<std::string, std::string> debugWalks_;
  // The containers walks are going over, innermost last, each with the
  // name that starts its walk: a walk lends its container for the whole
  // loop, so nothing in the body may write it (ADR 0105, section 2).
  std::vector<std::pair<BindingPtr, const Node *>> walking_;
  // While entryType generates a walk only to learn its entries' type: the
  // entry's name, and the type it was bound at.
  std::string probe_;
  Type probed_;
  // The `?` each hidden `#tryN` result came from, for `let e = entry m k ?`.
  std::map<std::string, const Node *> tryNodes_;
  // The hidden name of a tuple that `let e, inserted = insert m k v ? in`
  // takes apart, and the map and key of its insert: `e`, its element 0,
  // is k's spot, which `e <- y` writes through (ADR 0112, section 8).
  std::map<std::string, std::pair<const Node *, const Node *>> tupleSpots_;
  // The key node of each `insert_by m w y ?` that made a spot, mapped to
  // the module prefix (with its dot) whose `read_by` and `put_at_by` read
  // and write through that spot.
  std::map<const Node *, std::string> spotsBy_;
  unsigned refCount_ = 0;              // the hidden refs `m.[k] <- v` binds
  std::vector<Value> threadedResults_; // the last call's threaded values
  // The callee's cost bound being generated at a call (boundAt). Only an
  // `old` in its own syntax reads the call's operands; a generic body it
  // makes the generator instantiate keeps its own `old`.
  const Node *calleeBound_ = nullptr;
  // The counter of the cost clause whose bound is being made, which
  // `cost of g x` names g's bound on (ADR 0128, rung A).
  std::string costCounter_;
  // The contracts of the function whose costs are counted, whose requires
  // and ensures may name a requirement's cost (contractNamesCost).
  const Node *costContracts_ = nullptr;
  // The counters each contract lambda's text was read under, and the
  // counter of each lifted contract lambda.
  std::map<std::string, std::set<std::string>> lambdaCounters_;
  std::map<std::string, std::string> lambdaCounter_;
  // The call `cost of` names, made as a call of the named cost in place of
  // one of the function, and whether it was.
  const Node *costOfTarget_ = nullptr;
  bool costOfMade_ = false;
  // The call whose callee's bound is being made, before which its `old`
  // parts are read.
  mlir::Operation *boundCall_ = nullptr;
  static bool within(const Node &root, const Node *n);
  const Node *itemNow_ = nullptr;        // the function being made
  std::set<const void *> linear_;        // the `@linear` types
  std::set<std::string> linearGenerics_; // generic types marked `@linear`
  // The same for `@concurrent`.
  std::set<const void *> concurrent_;
  std::set<const void *> migrates_; // types marked `@migrates`
  std::set<const void *> waits_;    // types marked `@waits` or `@migrates`
  std::set<std::string> concurrentGenerics_;
  std::map<std::string, Sealed> sealed_; // types marked `@sealed`, by name
  std::map<std::string, Side> sides_;    // types marked `@side`, by name
  // The record literal that makes each side for one holder, by the function
  // that it is in and the type.
  std::map<std::pair<std::string, std::string>, std::string> sideSites_;
  std::map<std::string, Secret> secret_; // types marked `@secret`, by name
  // Types that say whether they may cross to another task, by name (#75).
  std::map<std::string, Crossing> crossing_;
  std::set<std::string> readFields_; // "type.field", borrowed to be read
  Type dropping_;                  // the type a `drop` being generated takes
  const Node *unsafeAt_ = nullptr; // the call an `unsafe` marks
  unsigned tryCounter_ = 0;
  // The prelude's types (`result`, `arena`), when the program does not
  // define them.
  syntax::NodePtr prelude_;
  // ADR 0068, step 3: the program places a spread on the GPU, and the
  // function that turns the run's status into `result unit gpu_error`.
  bool usesGpu_ = false;
  syntax::NodePtr gpuPrelude_;
  syntax::NodePtr knownConcepts_;
  // The known concepts that a type's fields decide, `Sendable`.
  std::set<std::string> fieldConcepts_;
  // The generic functions an interface lists with a contract, checked
  // against their definitions once the generics are (#725).
  std::vector<std::tuple<const Node *, std::string, std::string>>
      genericInterfaceChecks_;
  // The names given in each state, before the call that shareStatics is at.
  std::map<std::string, Value> usedBefore_;
  // The generics, and higher-order functions' proofs (`f#proof`), that
  // this module's interfaces export: their proofs must hold here (#1338).
  std::set<std::string> exportedGenerics_;
  bool usesArenas_ = false; // the program has a `with_arena`
  std::vector<std::map<std::string, BindingPtr>> scopes_;
  bool contract_ = false;
  bool inOld_ = false; // in the argument of `old`
  OverflowMode overflow_ = OverflowMode::proof;
  // Inside a mode written on an expression, `@overflow(wrap) e`, which a
  // contract keeps (arithMode).
  bool modeStated_ = false;
  // @fp(reassoc, contract) on the function being generated (ADR 0012).
  mlir::arith::FastMathFlags fpFlags_ = mlir::arith::FastMathFlags::none;
  // The expression an `@wrap`-style mode was written on, and the mode: an
  // atomic add takes only a mode stated on itself (ADR 0052).
  const Node *statedNode_ = nullptr;
  const Node *orderedNode_ = nullptr; // the load `@ordered` was written on
  std::optional<OverflowMode> statedMode_;
  unsigned fuel_ = 0;   // @fuel(n) on the function being generated
  std::string claim_;   // @claim("...") on the lemma being generated
  bool opaque_ = false; // @opaque on it (ADR 0063)
  // @variadic(n) on the foreign declaration being generated (ADR 0051).
  std::optional<unsigned> variadic_;
  const Node *variadicNode_ = nullptr;
  // @stack(n) on the foreign declaration being generated (ADR 0119).
  const Node *stackNode_ = nullptr;
  // @frame(n) on the function being generated.
  const Node *frameNode_ = nullptr;
  int64_t stack_ = 0;
  const Node *lower_ = nullptr;      // the function's @lower (ADR 0065)
  const Node *collective_ = nullptr; // its @collective (ADR 0086)
  // `@deref` on the item being generated, or null.
  const Node *deref_ = nullptr;
  const Node *threadsafe_ = nullptr; // `@threadsafe` on it, or null
  const Node *anyOrder_ = nullptr;   // `@anyorder` on it, or null
  const Node *blocking_ = nullptr;   // `@blocking` on it, or null
  const Node *acquires_ = nullptr;   // `@acquires` on it, or null
  const Node *serial_ = nullptr;     // `@serial` on it, or null
  // `@length(n)` on a foreign declaration: the C function returns a
  // pointer to `n` elements, which the call turns into a slice.
  const Node *length_ = nullptr;
  std::string solver_; // @solver(...) on it (ADR 0036)
  bool ghost_ = false; // generating a spec function or a lemma
  bool freshOk_ = false; // at the value of a spec local, `fresh line`
  // While a spec write's place is generated, a spec field may be named
  // (ADR 0058); specFieldSeen_ says one was.
  bool specPlace_ = false;
  bool specFieldSeen_ = false;
  std::vector<const Node *> triggers_; // an axiom's @trigger attributes
  const Node *case_ = nullptr; // a generated test case's @case (ADR 0056)
  TheoryInfo theoryInfo_;      // models and their obligations (ADR 0036)
  // Trees the generator wrote, such as the literal of `[e for i < n]`,
  // which the ops it makes from them point into.
  std::vector<syntax::NodePtr> generated_;
  RegionInfo regionInfo_; // fields that borrow from a region (ADR 0042)
  std::map<std::string, std::shared_ptr<syntax::Node>> stateInvariants_;
  bool trusted_ = false;  // the file is marked @trusted (ADR 0023)
  std::deque<std::string> pendingInstances_; // generic instances to generate
  // Wrappers that function references call (ADR 0071): opaque to callers.
  std::set<std::string> references_;
  // The functions calls through mutable references go to (ADR 0071).
  std::set<std::string> proxies_;
  // Functions IRGen makes to check a function against a contract and call
  // it: the one call each makes is the caller's own event, not another.
  std::set<std::string> wrappers_;
  // The functions that a wrapper or a copy of a higher-order function calls
  // for its own, by the symbols they are given.
  std::map<std::string, std::vector<std::string>> givenFunctions_;
  // The functions whose body reads a closure at an address, for borrowed
  // references (ADR 0071, section 4).
  std::set<std::string> closureUnpacks_, closureStores_;
  // The adapters that call through a stored reference passed for a
  // borrowed one: the stored reference's proxy and function type.
  std::map<std::string, std::pair<std::string, mlir::FunctionType>>
      envReferences_;
  std::vector<BorrowedWrite> borrowedWrites_;
  // What each argument that names a place was read from (notePlaceRead).
  std::map<const Node *, Value> placeRead_;
  std::map<const void *, std::string> placeholders_; // by function type
  // The reference a call through it passes to its proxy (ADR 0071).
  std::set<const Node *> referenceSelf_;
  // Lemmas queued and functions matched to requirements, in order, so a
  // concept check can tell which are its own (certify).
  std::vector<std::string> queuedLog_, matchedLog_;
  // Lemma symbol -> the module whose proof it is (ADR 0039, step 6).
  std::map<std::string, std::string> certified_;
  // The functions the use check of a concept queued, by the concept and
  // its types, `Pia.Core.Order.Eq<u32>`.
  std::map<std::string, std::string> useChecks_;
  // Who requires a contract lemma's checks (`requirer_`, as "the interface
  // 'I'"), and the claim each lemma's assertions make (pia.assert_claim).
  std::string requirer_;
  std::map<std::string, std::string> assertClaims_;
  // Concepts by name, and whether each (concept, arguments) is met: the
  // reason when it is not (ADR 0034).
  std::map<std::string, const Node *> concepts_;
  // concepts_'s requirement names, worked out again when concepts_ grows
  // (requirementIndex): overloadSet asks for every name it is given, and
  // scanning every concept each time was a fifth of an importer's irgen
  // (#1803). Every requirement but an include, and for each function
  // requirement the modules of the concepts that require it, in
  // concepts_'s order.
  struct RequirementIndex {
    size_t built = 0;
    bool any = false;
    std::set<std::string> names;
    std::map<std::string, std::vector<std::string>> modules;
  };
  RequirementIndex requirementIndex_;
  const RequirementIndex &requirementIndex();
  std::map<std::string, std::optional<std::string>> met_;
  // What each generic promises of its type parameters, by its module and
  // constraints (promisesOf); the stand-in for each type parameter and the
  // promises of it; and the names those have taken (#1725).
  std::map<std::string, std::map<std::string, std::string>> promisesOf_;
  std::map<std::pair<std::string, std::string>, std::string> standInOf_;
  std::set<std::string> standInNames_;
  std::map<std::string, std::string> standInFor_; // `t` by `t'`
  // The result each `?` found, by its hidden name (genTry).
  std::map<std::string, Value> raised_;
  // Lemmas made for concepts' laws and requirement contracts.
  std::deque<syntax::NodePtr> synthesized_;
  // Each law lemma's goal, naming the law and the concept's arguments.
  std::map<std::string, std::string> lawClaims_;
  // Those of the function being generated.
  std::map<std::string, std::vector<std::string>> adapted_;
  std::map<std::string, std::string> adapterFor_;
  // While a generic's definition is checked: its type parameters' stand-in
  // types, the concepts its constraints promise, and their requirements.
  struct Archetype {
    std::string name;
    std::vector<const Node *> constraints;
    std::vector<const Node *> predicates; // the `where` that are not concepts
  };
  bool checking_ = false;
  // Generating the definition itself in that check, not a function it uses.
  bool defining_ = false;
  // Overloads with the same parameter types, most specific precondition
  // first, by each one's symbol; and the call being made open between them.
  std::map<std::string, std::vector<std::string>> preconditionOrder_;
  mlir::ArrayAttr openCandidates_;
  std::string openFor_;
  std::map<std::string, int> specificity_; // "a|b": moreSpecific(a, b)
  llvm::DenseMap<Type, Archetype> archetypes_;
  // Generics proved only at their instances (ADR 0043): where, which, why.
  struct NotParametric {
    std::string where, generic, why;
  };
  std::vector<NotParametric> notParametric_;
  // Imported generics whose definitions no instance has needed yet, by name
  // (Options::checkImportsOnUse).
  std::map<std::string, std::vector<std::string>> uncheckedImports_;
  std::set<std::string> promised_;
  // Each promised concept's name and arguments, for its laws (ADR 0043).
  std::map<std::string, std::pair<std::string, std::vector<Type>>>
      promisedArgs_;
  std::map<std::string, std::vector<sema::FuncSig *>> promisedFns_;
  std::deque<sema::FuncSig> promisedSigs_;
  // The promises of the generic being checked, put away while another's are
  // looked at, and put back.
  struct PromisesAside {
    Gen &gen;
    decltype(Gen::archetypes_) archetypes;
    decltype(Gen::promised_) promised;
    decltype(Gen::promisedArgs_) args;
    decltype(Gen::promisedSigs_) sigs;
    decltype(Gen::promisedFns_) fns;
    explicit PromisesAside(Gen &gen) : gen(gen) { swap(); }
    ~PromisesAside() { swap(); }
    void swap() {
      std::swap(archetypes, gen.archetypes_);
      std::swap(promised, gen.promised_);
      std::swap(args, gen.promisedArgs_);
      std::swap(sigs, gen.promisedSigs_);
      std::swap(fns, gen.promisedFns_);
    }
  };
  // Each written function name and the symbols it may call (ADR 0034).
  std::map<std::string, std::vector<std::string>> overloads_;
  // The concepts and arguments being decided (unmet), and whether a
  // generic's constraints are being checked for meeting a requirement.
  std::set<std::string> deciding_;
  bool meetingGeneric_ = false;
  // Higher-order functions by their written name (ADR 0044): called only
  // through their specialisations.
  std::map<std::string, std::vector<sema::FuncSig>> hofs_;
  // The `apply`s of lambdas with referenced captures (ADR 0044).
  std::set<std::string> effectful_;
  // The closure types of those lambdas.
  std::set<const void *> writingClosures_;
  // The names given to the copies of one lambda, by what tells them apart
  // (lambdaName).
  struct LambdaCopies {
    std::map<std::string, std::string> names;
    unsigned plain = 0, over = 0;
  };
  std::map<std::string, LambdaCopies> lambdaCopies_;
  // Higher-order functions proved once, by name, and the specialisations
  // each proof discharges (ADR 0044, step 6).
  std::map<std::string, std::string> hofProof_, provedBy_;
  std::map<const Node *, std::vector<std::pair<std::string, BindingPtr>>>
      closureRefs_;
  std::map<const Node *, std::shared_ptr<const Binding::Written>>
      closureWritten_;
  // The captures that a lambda only borrows though it writes another, so that
  // its closure is `inout`: by the closure's type, the fields it may not write.
  std::map<const void *, std::set<std::string>> readCaptures_;
  // Type-level metaprograms (ADR 0035): those that return a type, and
  // those that return a bool, by name; the interpreter that runs them; and
  // each type a metaprogram has seen, by its spelling.
  std::map<std::string, const Node *> typeFns_;
  std::map<std::string, const Node *> typePredicates_;
  // The values that stand for a generic's value parameters while
  // overloads are ranked, int{2^32..2^32} and up.
  llvm::DenseSet<Type> valueStandIns_;
  meta::Interpreter interp_;
  std::map<std::string, Type> typeValues_;
  // Stand-in types, which stand for every type: a generic's type
  // parameters while its definition is checked or it is ranked, and what
  // a type-level metaprogram makes of them.
  llvm::DenseSet<Type> standIns_;
  // Why a type-level metaprogram may not terminate, by name.
  std::map<std::string, std::string> notTotal_;
  std::set<std::string> reportedNotTotal_;
  // While a candidate's signature is substituted (ADR 0035), a type that
  // cannot be formed is recorded here as its reason, not reported.
  std::optional<std::string> *softFailure_ = nullptr;
  // Set when a type-level metaprogram is applied to a stand-in while a
  // definition is checked.
  bool opaqueStandIn_ = false;
  // Why a generic's body is known only at each instance, such as a
  // `size_of t` or a `cast` to `[t]`, found while checking it over stand-ins;
  // empty when it is parametric so far.
  std::string perInstance_;
  // Whether the generic being checked takes the unknown size of a stand-in
  // (standInSize).
  bool sized_ = false;
  // Whether the code being generated takes the size of a type that has none,
  // such as unit (genSizeOf).
  bool noBytes_ = false;
  // Module name from ModuleHeader (ADR 0088), for resolving canonical
  // generated theory names inside the defining module.
  std::string moduleName_;
  // Records concrete instantiations of generic types with `with` clauses
  // during `generateWithTypeTheories` discovery (ADR 0088, section 3).
  std::vector<TypeTheoryReq> *discoveredTypeTheories_ = nullptr;
};

} // namespace pia::irgen

#endif // PIA_IRGEN_GEN_H
