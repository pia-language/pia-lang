#include "irgen/IRGen.h"
#include "irgen/Boxes.h"
#include "irgen/Memory.h"
#include "irgen/Regions.h"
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
#include "mlir/IR/Verifier.h"
#include "sema/Sema.h"
#include "syntax/Init.h"
#include "syntax/Interfaces.h"
#include "syntax/Parser.h"
#include "transforms/ScalarizeRecords.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Config/llvm-config.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SaveAndRestore.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::irgen {

using mlir::Block;
using mlir::Location;
using mlir::OpBuilder;
using mlir::Type;
using mlir::Value;
using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

void loadDialects(mlir::MLIRContext &ctx) {
  ctx.loadDialect<PiaDialect, contract::ContractDialect, mlir::arith::ArithDialect,
                  mlir::func::FuncDialect, mlir::scf::SCFDialect>();
}

namespace {

constexpr unsigned kWidth = 128;

llvm::APInt widen(const llvm::APInt &v) { return v.sextOrTrunc(kWidth); }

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
  std::string name;
  Value value;
  Type type;
  bool isMutable = false;
  std::string modifiers;  // a parameter's modifiers, empty for locals
  bool isParam = false;
  // A match's binder of a part of a value this function only borrows: it
  // borrows that part too, so its scope's end does not drop it (#1241).
  bool borrowedPart = false;
  // A parameter's value on entry, which `old` reads: a mutable scalar or
  // record parameter is threaded as SSA values, so its current value is
  // the one after the body's assignments.
  Value entry;
  unsigned loopDepth = 0;  // the loops open where it was bound
  // The locals and parameters its value is borrowed from (#70): it holds
  // the result of a call whose result type is `borrowed(m) ...`, or a part
  // of one.
  std::vector<std::shared_ptr<Binding>> lenders;
  // The locals and parameters whose buffers its value holds as a copy,
  // such as `x` for `{ data = x }`: not a borrow, but not apart (#677).
  std::vector<std::shared_ptr<Binding>> holds;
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
};
using BindingPtr = std::shared_ptr<Binding>;

std::string plural(size_t n, const std::string &word) {
  return std::to_string(n) + " " + word + (n == 1 ? "" : "s");
}

bool isLiteral(const Node &n) {
  auto lit = [](const Node &k) {
    return k.kind == NodeKind::IntLit || k.kind == NodeKind::FloatLit;
  };
  return lit(n) || (n.kind == NodeKind::Neg && n.kids.size() == 1 &&
                    lit(*n.kids[0]));
}

// A literal with a decimal point or an exponent, such as `0.5` or `1.0e3`,
// as an exact rational in lowest terms: "n" or "n/d". Null if malformed.
std::optional<std::string> realLiteral(llvm::StringRef text, bool negate) {
  std::string digits;
  int exp10 = 0;
  size_t i = 0;
  bool point = false;
  for (; i < text.size(); ++i) {
    char c = text[i];
    if (syntax::isDigitSeparator(c))
      continue;
    if (c == '.') {
      if (point) return std::nullopt;
      point = true;
      continue;
    }
    if (c < '0' || c > '9') break;
    digits.push_back(c);
    if (point) --exp10;
  }
  if (i < text.size() && (text[i] == 'e' || text[i] == 'E')) {
    int e = 0;
    if (text.substr(i + 1).getAsInteger(10, e)) return std::nullopt;
    if (e > 4000 || e < -4000) return std::nullopt;
    exp10 += e;
  } else if (i != text.size()) {
    return std::nullopt;
  }
  if (digits.empty()) return std::nullopt;
  unsigned bits = 64 + static_cast<unsigned>(digits.size() * 4 +
                                             std::abs(exp10) * 4);
  llvm::APInt num(bits, digits, 10), den(bits, 1);
  llvm::APInt ten(bits, 10);
  for (; exp10 > 0; --exp10) num *= ten;
  for (; exp10 < 0; ++exp10) den *= ten;
  if (!num.isZero()) {
    llvm::APInt g = llvm::APIntOps::GreatestCommonDivisor(num, den);
    num = num.udiv(g);
    den = den.udiv(g);
  } else {
    den = llvm::APInt(bits, 1);
  }
  std::string out = (negate && !num.isZero() ? "-" : "") +
                    llvm::toString(num, 10, false);
  if (!den.isOne()) out += "/" + llvm::toString(den, 10, false);
  return out;
}

bool isComparison(const std::string &op) {
  return op == "=" || op == "<>" || op == "<" || op == "<=" || op == ">" ||
         op == ">=";
}

// The operator a core builtin stands for (src/syntax/Prelude.cpp), or null.
const char *builtinOperator(const std::string &name) {
  static const std::map<std::string, const char *> ops = {
      {"add", "+"},     {"sub", "-"},     {"add_sat", "+|"}, {"sub_sat", "-|"},
      {"mul", "*"},     {"div", "/"},     {"rem", "%"},      {"eq", "="},
      {"ne", "<>"},     {"lt", "<"},      {"gt", ">"},       {"le", "<="},
      {"ge", ">="},     {"and", "&&"},    {"or", "||"},      {"implies", "==>"},
      {"iff", "<==>"},  {"band", "&"},   {"bor", "|"},      {"bxor", "^"},
      {"shl", "<<"},    {"shr", ">>"},
  };
  auto it = ops.find(name);
  return it == ops.end() ? nullptr : it->second;
}

bool isLogic(const std::string &op) {
  return op == "&&" || op == "||" || op == "==>" || op == "<==>";
}

bool isArith(const std::string &op) {
  return op == "+" || op == "-" || op == "*" || op == "/" || op == "%" ||
         op == "mod" || op == "+|" || op == "-|" || op == "&" || op == "|" ||
         op == "^" || op == "<<" || op == ">>";
}

bool isShift(const std::string &op) { return op == "<<" || op == ">>"; }

// Every name assigned with `x <- ...` inside `n`.
void collectAssigned(const Node &root, std::set<std::string> &out) {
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

class Gen {
 public:
  Gen(mlir::MLIRContext &ctx, std::string_view filename,
      syntax::Diagnostics &diags, const Options &options)
      : options_(options),
        ctx_(ctx),
        b_(&ctx),
        file_(mlir::StringAttr::get(&ctx, filename)),
        diags_(diags),
        types_(ctx, diags),
        interp_([](const std::string &) { return true; }) {}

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
  // Whether the file is marked `@trusted` (ADR 0023): only then may it use
  // `assume`.
  void setTrusted(bool trusted) { trusted_ = trusted; }

  mlir::OwningOpRef<mlir::ModuleOp> run(const Node &program) {
    mlir::OwningOpRef<mlir::ModuleOp> module =
        mlir::ModuleOp::create(mlir::FileLineColLoc::get(file_, 1, 1));
    module_ = *module;
    for (const syntax::NodePtr &item : program.kids)
      if (item->kind == NodeKind::ModuleHeader) {
        moduleName_ = item->text;
        types_.setModuleName(moduleName_);
      }
    collectTypeFunctions(program);
    // `result t e` comes with the language (ADR 0028), unless the program
    // brings its own `result`, `Ok` or `Err`.
    // So does `arena`, the type of a `with_arena`'s region (#70), for a
    // program that makes one.
    usesArenas_ = mentions(program, "with_arena");
    std::string prelude;
    if (!definesResult(program))
      prelude += "let result = let (t : type) (e : type) => type | Ok of t | "
                 "Err of e\n";
    // Tuples (ADR 0112) are the generic records `__pia_tupleN`, made for
    // the arities the program writes.
    for (size_t arity : tupleArities(program)) {
      prelude += "let __pia_tuple" + std::to_string(arity) + " = let";
      for (size_t i = 0; i < arity; ++i)
        prelude += " (t" + std::to_string(i) + " : type)";
      prelude += " => type {";
      for (size_t i = 0; i < arity; ++i)
        prelude +=
            (i ? "; _" : " _") + std::to_string(i) + " : t" + std::to_string(i);
      prelude += " }\n";
    }
    if (usesArenas_ && !definesItem(program, "arena"))
      prelude += "let arena = type { mem : [u8]; used : usize }\n";
    // A spread placed on the GPU (ADR 0068, step 3) evaluates to
    // `result unit gpu_error`, the error set placement adds.
    usesGpu_ = placesOnGpu(program);
    // So does a program that only names the type, as an importer of a
    // module that places a spread does through that module's interface.
    if ((usesGpu_ || namesType(program, "gpu_error")) &&
        !definesItem(program, "gpu_error"))
      prelude += "let gpu_error = type | Gpu_unavailable | Gpu_out_of_memory "
                 "| Gpu_fault | Gpu_timeout\n";
    if (!prelude.empty()) {
      syntax::Diagnostics ignored;
      prelude_ = syntax::parseProgram(prelude, ignored);
      if (prelude_) sema::defineTypeItems(*prelude_, types_, diags_);
    }
    if (usesGpu_) {
      // The run's status, 0 or a Gpu.error in its order, as the result.
      syntax::Diagnostics ignored;
      gpuPrelude_ = syntax::parseProgram(
          "let __pia_gpu_result (__pia_gpu_s : i32) : result unit gpu_error "
          "= if __pia_gpu_s = 0 then Ok () "
          "else if __pia_gpu_s = 1 then Err Gpu_unavailable "
          "else if __pia_gpu_s = 2 then Err Gpu_out_of_memory "
          "else if __pia_gpu_s = 4 then Err Gpu_timeout "
          "else Err Gpu_fault\n"
          "let __pia_gpu_ok (__pia_gpu_s : i32) : bool = __pia_gpu_s = 0\n",
          ignored);
    }
    sigs_ = sema::collectSignatures(program, types_, diags_);
    if (diags_.hasErrors()) return nullptr;
    collectLinear(program);
    collectSealed(program);
    collectConstants();
    collectEmbeds(program);
    if (diags_.hasErrors()) return nullptr;
    // Higher-order functions are called only through specialisations.
    for (auto it = sigs_.begin(); it != sigs_.end();) {
      if (!it->second.isHigherOrder()) {
        ++it;
        continue;
      }
      if (!it->second.adapter.empty())
        diags_.error(it->second.item->loc,
                     "'" + it->second.source() + "' takes a function, and "
                     "an adapter's function cannot yet (ADR 0044)");
      // C keeps the function it is given, so a foreign function takes a
      // reference, whose arrow is a distinct type (ADR 0071, step 3).
      std::string symbol;
      if (it->second.item && it->second.item->kids.size() > 3 &&
          externSymbol(*it->second.item->kids[3], symbol))
        diags_.error(it->second.item->loc,
                     "the foreign function '" + it->second.source() +
                         "' takes a function, which C holds as a function "
                         "pointer: name its arrow as a type, as in 'let step "
                         "= type (x : i32) -> i32', and take a 'step' "
                         "(ADR 0071)");
      hofs_[it->second.source()].push_back(std::move(it->second));
      it = sigs_.erase(it);
    }
    if (diags_.hasErrors()) return nullptr;
    std::map<const Node *, std::string> symbolOf;
    for (auto &[symbol, sig] : sigs_) {
      symbolOf[sig.item] = symbol;
      if (sig.adapter.empty()) overloads_[sig.source()].push_back(symbol);
    }
    // `Function`, the concept of function values (ADR 0044, section 4),
    // comes with the language, unless the program brings its own.
    if (mentions(program, "Function") && !definesItem(program, "Function")) {
      syntax::Diagnostics ignored;
      functionConcept_ = syntax::parseProgram(
          "let meta Function (f : type) (a : type) (r : type) : concept = sig\n"
          "  let apply : (g : f) -> (x : a) -> r\n"
          "end\n",
          ignored);
    }
    collectConcepts(program);
    if (diags_.hasErrors()) return nullptr;
    for (const syntax::NodePtr &item : program.kids)
      if ((item->kind == NodeKind::LetItem && item->kids.size() > 3 &&
           item->kids[3]->kind == NodeKind::TypeValue) ||
          sema::isGenericTypeItem(*item))
        typeItems_.emplace_back(item->text, item.get());
    checkModule(program);
    if (diags_.hasErrors()) return nullptr;
    checkGenericOverloads();
    checkPreconditionOverloads();
    if (diags_.hasErrors()) return nullptr;
    // Each generic body is checked once, at its definition, against what
    // its constraints promise (ADR 0034, "Definition check").
    for (const syntax::NodePtr &item : program.kids)
      if (auto it = symbolOf.find(item.get()); it != symbolOf.end())
        if (sigs_.at(it->second).isGeneric()) checkDefinition(it->second);
    for (auto &[req, key, symbol] : genericInterfaceChecks_)
      checkGenericInterface(*req, key, sigs_.at(symbol));
    if (diags_.hasErrors()) return nullptr;
    // Each higher-order function is proved once too, with its function
    // parameters abstract (ADR 0044, step 6). Callees first, so that the
    // specialisation of one another calls, made at the caller's stand-in,
    // is discharged by the callee's proof rather than proved again. Not by
    // position: the functions of an imported module all sit at its import.
    for (sema::FuncSig *h : hofsCalleesFirst()) proveOnce(*h);
    for (const syntax::NodePtr &item : program.kids) {
      if (auto it = symbolOf.find(item.get()); it != symbolOf.end())
        genFunction(it->second);
      if (item->kind == NodeKind::Adapter)
        for (size_t i = 1; i < item->kids.size(); ++i)
          if (auto it = symbolOf.find(item->kids[i].get());
              it != symbolOf.end())
            genFunction(it->second);
    }
    // Each instance of a generic function is generated once, after the
    // function that first used it; an instance may use further instances.
    while (!diags_.hasErrors() && !pendingInstances_.empty()) {
      std::string key = pendingInstances_.front();
      pendingInstances_.pop_front();
      if (llvm::StringRef(key).starts_with(kDefinition))
        checkDefinition(key.substr(std::strlen(kDefinition)));
      else
        genFunction(key);
    }
    if (diags_.hasErrors()) return nullptr;
    resolveCosts();
    if (diags_.hasErrors())
      return nullptr;
    checkGhosts();
    checkAxioms();
    checkModels();
    if (diags_.hasErrors()) return nullptr;
    // The generics proved only at their instances, for the report.
    if (!notParametric_.empty()) {
      llvm::SmallVector<mlir::Attribute> notes;
      for (const NotParametric &n : notParametric_)
        notes.push_back(b_.getStringAttr(n.where + "\t" + n.generic + "\t" + n.why));
      (*module)->setAttr("pia.not_parametric", b_.getArrayAttr(notes));
    }
    // With -g, each box over a concept and the types the module packs in
    // it, by descriptor, so the debugger is shown what a box holds
    // (src/codegen/DebugInfo.cpp).
    if (!debugBoxes_.empty()) {
      llvm::SmallVector<mlir::NamedAttribute> boxes;
      for (auto &[box, held] : debugBoxes_)
        boxes.push_back(b_.getNamedAttr(box, b_.getArrayAttr(held)));
      (*module)->setAttr("pia.debug_boxes", b_.getDictionaryAttr(boxes));
    }
    declareDatatypes();
    if (mlir::failed(mlir::verify(*module))) return nullptr;
    return module;
  }

 private:
  // A pia.datatype for each recursive variant made (ADR 0047), first in
  // the module: its constructors in tag order and their payload types.
  void declareDatatypes() {
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToStart(module_.getBody());
    for (Type t : types_.datatypes()) {
      auto rec = mlir::cast<RecType>(t);
      llvm::SmallVector<mlir::Attribute> names, payloads;
      for (const sema::Ctor *c : types_.ctorsOf(rec)) {
        names.push_back(b_.getStringAttr(c->name));
        payloads.push_back(
            mlir::TypeAttr::get(c->payload ? c->payload : b_.getNoneType()));
      }
      create<DatatypeOp>(module_.getLoc(), b_.getStringAttr(rec.getName()),
                         b_.getArrayAttr(names), b_.getArrayAttr(payloads));
    }
  }

  // --- helpers --------------------------------------------------------

  // `OpTy::create(builder, ...)` replaced `builder.create<OpTy>(...)` in
  // LLVM 21; the second still works but is deprecated.
  template <typename OpTy, typename... Args>
  OpTy create(Location l, Args &&...args) {
#if LLVM_VERSION_MAJOR >= 21
    return OpTy::create(b_, l, std::forward<Args>(args)...);
#else
    return b_.create<OpTy>(l, std::forward<Args>(args)...);
#endif
  }

  Location loc(const Node &n) { return loc(n.loc); }

  // A definition an import brought in with its body is at the import, but
  // its code is where it was written, in its own file, so a debugger steps
  // through it there (#928).
  Location loc(const syntax::SourceLoc &l) {
    if (const syntax::SourceOrigin *o = syntax::sourceOrigin(l.origin))
      return mlir::FileLineColLoc::get(b_.getStringAttr(o->file), o->line,
                                       o->column);
    return mlir::FileLineColLoc::get(file_, l.line, l.column);
  }

  R fail(const Node &n, std::string message) {
    diags_.error(n.loc, std::move(message));
    return std::nullopt;
  }

  Type boolType() { return types_.boolType(); }
  Type unitType() { return types_.unitType(); }
  bool isUnit(Type t) { return types_.isUnit(t); }
  bool isBool(Type t) { return t && t.isInteger(1); }
  TV unit() { return {Value(), unitType()}; }

  std::string typeName(Type t) { return sema::typeName(t); }
  // The functions whose instance buffers are added (ensureStaticParams).
  std::set<std::string> staticParamsAdded_;

  // Spec-only state in code (ADR 0041): a value whose type is spec-only
  // (`int`, `real` or a theory's sort), or a record holding one. The
  // verifier sees it and codegen erases it. A buffer of records is one
  // buffer per field, so a spec-only field of its elements is a buffer
  // codegen erases, as `box`'s state is in a `vec (box t)`. A buffer whose
  // elements are wholly spec-only cannot be, since its length is in code,
  // and neither can a buffer nested in an element.
  static bool isSpecScalar(Type t) {
    return mlir::isa_and_nonnull<UnboundedIntType, RealType, SortType>(t);
  }
  static bool hasCodeLeaf(Type t) {
    if (isSpecScalar(t)) return false;
    if (auto r = mlir::dyn_cast<RecordType>(t))
      return llvm::any_of(r.getFieldTypes(), hasCodeLeaf);
    return true;
  }
  static Type specInElement(Type e) {
    if (!hasCodeLeaf(e)) return sema::specOnlyPart(e);
    if (auto r = mlir::dyn_cast<RecordType>(e))
      for (Type f : r.getFieldTypes()) {
        if (mlir::isa<ArrayType, SliceType>(f))
          if (Type x = sema::specOnlyPart(f)) return x;
        if (mlir::isa<RecordType>(f))
          if (Type x = specInElement(f)) return x;
      }
    return {};
  }
  static Type specInBuffer(Type t) {
    if (!t) return {};
    if (auto a = mlir::dyn_cast<ArrayType>(t))
      return specInElement(a.getElementType());
    if (auto sl = mlir::dyn_cast<SliceType>(t))
      return specInElement(sl.getElementType());
    // A spec field is spec state of its own (ADR 0058).
    if (auto r = mlir::dyn_cast<RecordType>(t))
      for (auto [i, f] : llvm::enumerate(r.getFieldTypes()))
        if (!r.isSpecField(i))
          if (Type x = specInBuffer(f))
            return x;
    return {};
  }
  std::string specInBufferMessage(Type t) {
    return "type " + typeName(t) + ", whose buffer elements hold the "
           "spec-only type " + typeName(specInBuffer(t)) + "; spec-only state "
           "can be a parameter, a local, a record field or a field of a "
           "buffer's records, but not a whole element of a buffer or part "
           "of a buffer inside one (ADR 0041)";
  }

  // The spec-only `int` and `real` (ADR 0036).
  static bool isExact(Type t) {
    return mlir::isa_and_nonnull<UnboundedIntType, RealType>(t);
  }
  TV exactConst(Location l, Type t, const std::string &value) {
    return TV{create<ExactConstantOp>(l, t, b_.getStringAttr(value)), t};
  }

  // Why `t`, which is or holds the spec-only `part`, cannot be in code:
  // "the spec-only type real; ..." or "type summary, which holds ...".
  std::string specOnlyMessage(Type t) {
    Type part = sema::specOnlyPart(t);
    std::string what =
        t == part ? "the spec-only type " + typeName(part)
                  : "type " + typeName(t) + ", which holds the spec-only "
                    "type " + typeName(part);
    std::string who = mlir::isa<SortType>(part)
                          ? "a theory's sorts"
                          : "int and real";
    return what + "; " + who + " can be used only in spec functions, "
           "lemmas, contracts and quantifiers, not in code (ADR 0036)";
  }

  // Why code cannot read the spec binding `b` (ADR 0058).
  static std::string specReadMessage(const Binding &b) {
    return "'" + b.name +
           "' is spec state, which code may write but not "
           "read: only contracts, loop invariants, asserts, lemma calls and "
           "spec parameters may read it, so that codegen can erase it "
           "(ADR 0058)";
  }

  // The smallest range type holding both.
  IntType join(IntType a, IntType b) {
    llvm::APInt alo = widen(a.getLo()), blo = widen(b.getLo());
    llvm::APInt ahi = widen(a.getHi()), bhi = widen(b.getHi());
    return IntType::get(&ctx_, alo.slt(blo) ? alo : blo,
                        ahi.sgt(bhi) ? ahi : bhi);
  }

  // Converts `v` to `target`: integers convert between range types
  // (narrowing becomes a proof obligation); other types must match.
  R coerce(const TV &v, Type target, const Node &at) {
    // A bare arrow's place, such as `option (u8 -> u8)`'s payload, has the
    // machine type of every arrow of its shape, contracted or not, so it
    // takes only a reference known to have no contract (ADR 0071).
    if (mlir::isa<mlir::FunctionType>(target) && !referenceSelf_.count(&at) &&
        !bareReference(at))
      return fail(at, "this place holds a function reference of no "
                      "contract, so it takes a function's name or another "
                      "such reference; a reference with a contract goes in "
                      "a distinct arrow type (ADR 0071)");
    if (v.type == target) return v;
    // A ref reads through where its value is wanted (ADR 0103).
    if (isRefType(v.type) && target &&
        elementType(mlir::cast<RecordType>(v.type).getFieldTypes()[0]) ==
            target)
      return readRef(at, v);
    // So does a spot from `entry m k ?`, where its found value is wanted.
    if (target && !isSpotType(target) && boundSpot(at, v.type))
      return readRef(at, v);
    // An array passes as a slice of all of it.
    if (auto a = mlir::dyn_cast<ArrayType>(v.type))
      if (auto sl = mlir::dyn_cast<SliceType>(target))
        if (a.getElementType() == sl.getElementType()) {
          Location l = loc(at);
          Value lo = create<mlir::arith::ConstantIndexOp>(l, 0);
          Value hi = create<mlir::arith::ConstantIndexOp>(
              l, static_cast<int64_t>(a.getLength()));
          // A slice of a local array's own storage points into this
          // frame, so it is lent from the array (#960).
          if (BindingPtr b = frameArray(at)) {
            addLenders(lent_[&at], {b});
            lentTypes_.insert(target.getAsOpaquePointer());
          }
          return TV{create<SliceOp>(l, sl, v.value, lo, hi), target};
        }
    // Every integer is an `int` (ADR 0036): the conversion is exact.
    if (mlir::isa<IntType>(v.type) && mlir::isa<UnboundedIntType>(target))
      return TV{create<ExactConvertOp>(loc(at), target, v.value), target};
    if (mlir::isa<IntType>(v.type) && mlir::isa<IntType>(target)) {
      Value c = create<ConvertOp>(
          loc(at), target, v.value,
          OverflowModeAttr::get(&ctx_, OverflowMode::proof));
      return TV{c, target};
    }
    if (inErrorSet(v.type, target)) return widenError(v, target, at);
    return fail(at, "expected " + typeName(target) + ", found " +
                        typeName(v.type));
  }

  // Whether `member` is one of the variants of the error set `set`, or a
  // smaller error set all of whose variants are.
  bool inErrorSet(Type member, Type set) const {
    if (member == set)
      return false;
    const std::vector<Type> *ms = types_.unionMembers(set);
    if (!ms)
      return false;
    auto in = [&](Type m) {
      return std::find(ms->begin(), ms->end(), m) != ms->end();
    };
    if (const std::vector<Type> *mine = types_.unionMembers(member))
      return std::all_of(mine->begin(), mine->end(), in);
    return in(member);
  }

  // A value of a member variant as a value of the error set: its
  // constructors are a block of the set's, so its tag moves up by where the
  // block starts, and its payload fields carry over. A smaller error set
  // is several such blocks, each moving up by its own amount, so its tag
  // is chosen by which block it falls in.
  R widenError(const TV &v, Type set, const Node &at) {
    Location l = loc(at);
    auto from = mlir::cast<RecordType>(v.type);
    auto to = mlir::cast<RecordType>(set);
    // Runs of the source's constructors that move up by the same amount:
    // (first source tag, amount).
    std::vector<std::pair<uint64_t, uint64_t>> blocks;
    for (const sema::Ctor *c : types_.ctorsOf(v.type)) {
      const sema::Ctor *there = types_.ctorIn(c->name, set);
      if (!there || there->tag < c->tag)
        return fail(at, "internal error in an error set");
      uint64_t by = there->tag - c->tag;
      if (blocks.empty() || blocks.back().second != by)
        blocks.emplace_back(c->tag, by);
    }
    if (blocks.empty())
      return fail(at, "internal error in an error set");
    Type ft = from.getFieldTypes()[*from.fieldIndex("tag")];
    Type tt = to.getFieldTypes()[*to.fieldIndex("tag")];
    Value tag = create<FieldOp>(l, ft, v.value, b_.getStringAttr("tag"));
    auto mode = OverflowModeAttr::get(&ctx_, OverflowMode::proof);
    tag = create<ConvertOp>(l, tt, tag, mode);
    auto constant = [&](uint64_t k) -> Value {
      return create<ConstantOp>(
          l, tt,
          b_.getIntegerAttr(b_.getIntegerType(kWidth), llvm::APInt(kWidth, k)));
    };
    auto moved = [&](uint64_t by) -> Value {
      return by ? create<AddOp>(l, tt, tag, constant(by), mode) : tag;
    };
    // From the last block back: below the next block's start, this
    // block's amount; otherwise whatever the later blocks choose.
    Value widened = moved(blocks.back().second);
    for (size_t i = blocks.size() - 1; i-- > 0;) {
      Value below =
          cmp(l, CmpPredicate::lt, tag, constant(blocks[i + 1].first));
      auto thenBlock = std::make_unique<Block>();
      auto elseBlock = std::make_unique<Block>();
      {
        OpBuilder::InsertionGuard guard(b_);
        b_.setInsertionPointToEnd(thenBlock.get());
        create<mlir::scf::YieldOp>(l,
                                   mlir::ValueRange{moved(blocks[i].second)});
        b_.setInsertionPointToEnd(elseBlock.get());
        create<mlir::scf::YieldOp>(l, mlir::ValueRange{widened});
      }
      widened = makeIf(l, mlir::TypeRange{tt}, below, std::move(thenBlock),
                       std::move(elseBlock))
                    .getResult(0);
    }
    tag = widened;
    llvm::SmallVector<Value> fields;
    for (auto [name, t] : llvm::zip(to.getFieldNames(), to.getFieldTypes())) {
      if (name.getValue() == "tag") {
        fields.push_back(tag);
      } else if (from.fieldIndex(name.getValue())) {
        fields.push_back(create<FieldOp>(l, t, v.value, name));
      } else {
        Value d = defaultValue(l, t);
        if (!d)
          return fail(at, "cannot build a value of " + typeName(t) +
                              " for an unused payload");
        fields.push_back(d);
      }
    }
    return TV{create<RecordOp>(l, to, fields).getResult(), set};
  }

  Value boolConst(Location l, bool v) {
    return create<mlir::arith::ConstantOp>(l, b_.getBoolAttr(v));
  }

  Value implies(Location l, Value a, Value c) {
    Value notA = create<mlir::arith::XOrIOp>(l, a, boolConst(l, true));
    return create<mlir::arith::OrIOp>(l, notA, c);
  }

  Value cmp(Location l, CmpPredicate p, Value a, Value c) {
    return create<CmpOp>(l, b_.getI1Type(),
                            CmpPredicateAttr::get(&ctx_, p), a, c);
  }

  Value toIndex(Location l, Value v) {
    return create<ToIndexOp>(l, b_.getIndexType(), v);
  }

  // A `for` loop's bound as an index, which may be negative when its type
  // is signed.
  Value loopBound(Location l, Value v) {
    auto op = create<ToIndexOp>(l, b_.getIndexType(), v);
    if (mlir::cast<IntType>(v.getType()).isSigned())
      op.setLoopBound(true);
    return op;
  }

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
  };
  std::vector<Counter> costs_;
  std::string costSymbol_; // the function they belong to
  bool spentOk_ = false;   // in a loop invariant, an assert or a lemma call
  // The call each inferred bound's constant stands for, for its error.
  std::map<mlir::Operation *, syntax::SourceLoc> costSites_;

  // --- scopes ---------------------------------------------------------

  void pushScope() { scopes_.emplace_back(); }
  void popScope() { scopes_.pop_back(); }

  BindingPtr bind(const std::string &name, Value v, Type t, bool isMutable) {
    auto b = std::make_shared<Binding>();
    b->name = name;
    b->value = v;
    b->type = t;
    b->isMutable = isMutable;
    b->loopDepth = loopDepth_;
    scopes_.back()[name] = b;
    return b;
  }

  // Whether `name` is a function a binding may not reuse: in code from
  // another module, one of that module's (#870), since the importer's own
  // names are not in scope where the code was written.
  bool ownFunction(const std::string &name) {
    if (adlModule_.empty() || name.find('.') != std::string::npos)
      return overloads_.count(name);
    return overloads_.count(adlModule_ + "." + name);
  }

  // Whether some concept requires a function named `name`.
  bool isRequirementName(const std::string &name) {
    for (const auto &[cname, c] : concepts_)
      if (c && c->kids.size() > 3)
        for (const syntax::NodePtr &r : c->kids[3]->kids)
          if (r->kind != NodeKind::SigInclude && r->text == name)
            return true;
    return false;
  }

  // Pia has no shadowing (ADR 0022): a binding written in the source may not
  // reuse the name of a local in scope, a function, a type or a core
  // builtin. Names a quote binds carry a `#` and are always fresh.
  bool checkFresh(const std::string &name, syntax::SourceLoc at) {
    if (name.find('#') != std::string::npos) return true;
    std::string what;
    if (lookup(name)) what = "a local of the same name";
    else if (ownFunction(name))
      what = "the function '" + name + "'";
    else if (consts_.count(name)) what = "the constant '" + name + "'";
    else if (embeds_.count(name))
      what = "the embedded blob '" + name + "'";
    else if (types_.isCtorName(name)) what = "the constructor '" + name + "'";
    else if (types_.named(name) || types_.builtin(name))
      what = "the type '" + name + "'";
    else if (sema::isCoreBuiltin(name)) what = "a core builtin";
    else return true;
    diags_.error(at, "'" + name + "' shadows " + what +
                         "; Pia does not allow shadowing (ADR 0022), so "
                         "rename it to " + primed(name));
    return false;
  }

  // The first of `x'`, `x''`, ... that nothing in scope uses.
  std::string primed(const std::string &name) {
    std::string p = name + "'";
    while (lookup(p) || overloads_.count(p) || consts_.count(p) ||
           embeds_.count(p) || types_.named(p))
      p += "'";
    return p;
  }

  BindingPtr lookup(const std::string &name) {
    for (auto it = scopes_.rbegin(); it != scopes_.rend(); ++it) {
      auto found = it->find(name);
      if (found != it->end()) return found->second;
    }
    return nullptr;
  }

  // The mutable locals that the given subtrees assign, in name order. These
  // become `scf.if` results and loop-carried values.
  std::vector<BindingPtr> carried(std::initializer_list<const Node *> nodes) {
    std::set<std::string> names;
    Pending pending;
    for (const Node *n : nodes)
      if (n)
        collectWrites(*n, names, pending);
    resolve(pending, names);
    std::vector<BindingPtr> out;
    for (const std::string &name : names) {
      BindingPtr b = lookup(name);
      if (b && b->isMutable && !mlir::isa<ArrayType, SliceType>(b->type))
        out.push_back(b);
    }
    // What a function with a cost clause has spent changes in any loop and
    // at any call (ADR 0062).
    for (const Counter &k : costs_)
      out.push_back(k.spent);
    return out;
  }

  // The names whose bindings `collectWrites` reads.
  // `carried` runs at every `if` and loop, so it walks nested code once per
  // level, and a lookup searches every scope out to the function's: each
  // name is looked up once per walk, not once per use (#851).
  struct Pending {
    // Assigned locals not bound in the walk: a ref or spot's container.
    std::set<std::string> refMaps;
    // Arguments that may be closures: what a closure writes.
    std::set<std::string> closures;
  };

  void resolve(const Pending &pending, std::set<std::string> &out) {
    for (const std::string &name : pending.refMaps)
      if (BindingPtr b = lookup(name); b && b->refMap)
        out.insert(b->refMap->text);
    for (const std::string &name : pending.closures)
      if (BindingPtr b = lookup(name); b && !b->refs.empty()) {
        out.insert(name);
        for (auto &[field, target] : b->refs)
          out.insert(target->name);
      }
  }

  // The locals that `root` assigns (`collectAssigned`); the containers
  // that `m.[k] <- y`, and `r <- y` through a ref or spot bound from one,
  // write in `root`: each is a call that rebinds the container (ADR 0103);
  // and the variables passed to a threaded parameter of a call, which the
  // call rebinds (`threaded`). One walk for all three, since `carried` runs
  // at every `if` and loop and so walks nested code once per level.
  void collectWrites(const Node &root, std::set<std::string> &out,
                     Pending &pending) {
    // Refs and spots bound inside `root`, not bound yet, by their
    // containers: names are never shadowed, so one map serves. A node is
    // seen before its kids, so a binding before the writes in its body.
    std::map<std::string, std::string> inner;
    // Each callee's threaded positions, found once per walk.
    std::map<std::string, std::vector<size_t>> byCallee;
    // Its own stack: an operand can be a chain of thousands of operators.
    std::vector<const Node *> todo{&root};
    while (!todo.empty()) {
      const Node &n = *todo.back();
      todo.pop_back();
      for (const syntax::NodePtr &k : n.kids)
        todo.push_back(k.get());
      if (n.kind == NodeKind::Apply && !n.kids.empty()) {
        collectCall(n, byCallee, out, pending);
        continue;
      }
      if (n.kind == NodeKind::LetIn && n.kids.size() > 3) {
        const Node &v = *n.kids[3];
        if (v.kind == NodeKind::Index && !v.kids.empty() &&
            v.kids[0]->kind == NodeKind::Name)
          inner[n.text] = v.kids[0]->text;
        else if (auto mk = entryCall(v);
                 mk && mk->first->kind == NodeKind::Name)
          inner[n.text] = mk->first->text;
        continue;
      }
      // `let e, inserted = insert m k v ? in`: e is element 0's binder.
      if (n.kind == NodeKind::Match && n.flags == "let" && n.kids.size() > 1 &&
          !n.kids[1]->kids.empty())
        if (auto mk = entryCall(*n.kids[0]);
            mk && mk->first->kind == NodeKind::Name) {
          const Node &pat = *n.kids[1]->kids[0];
          if (pat.kind == NodeKind::PRecord && pat.flags == "tuple" &&
              !pat.kids.empty() && !pat.kids[0]->kids.empty()) {
            const Node &e = *pat.kids[0]->kids[0];
            const Node &core =
                e.kind == NodeKind::PTyped && !e.kids.empty() ? *e.kids[0] : e;
            if (core.kind == NodeKind::PVar)
              inner[core.text] = mk->first->text;
          }
        }
      if (n.kind != NodeKind::Assign || n.kids.empty())
        continue;
      const Node &place = *n.kids[0];
      // `p.r <- v` rebinds the record `p`, and `m.[k] <- v` the container.
      if ((place.kind == NodeKind::Field || place.kind == NodeKind::Index) &&
          !place.kids.empty() && place.kids[0]->kind == NodeKind::Name)
        out.insert(place.kids[0]->text);
      if (place.kind != NodeKind::Name)
        continue;
      out.insert(place.text);
      if (auto it = inner.find(place.text); it != inner.end())
        out.insert(it->second);
      else
        pending.refMaps.insert(place.text);
    }
  }

  // The variables that call `n` rebinds: those passed to a threaded
  // parameter, and a closure that writes a capture with what it writes.
  void collectCall(const Node &n,
                   std::map<std::string, std::vector<size_t>> &byCallee,
                   std::set<std::string> &out, Pending &pending) {
    // `f<u8> x` threads the same arguments as `f x` (#922).
    const Node *fn = n.kids[0].get();
    if (fn->kind == NodeKind::Instantiate && !fn->kids.empty())
      fn = fn->kids[0].get();
    // `move m.[lo .. hi] d` and `splice m.[lo .. hi] d`, as `~>` writes
    // them, rebind both maps; genApply resolves the callee only once it
    // has taken the range apart, so the call's arguments say it here.
    if (fn->kind == NodeKind::Name && isRangeMove(fn->text) &&
        n.kids.size() == 3 && n.kids[1]->kind == NodeKind::Index &&
        n.kids[1]->kids.size() == 2 &&
        n.kids[1]->kids[1]->kind == NodeKind::Range) {
      if (n.kids[1]->kids[0]->kind == NodeKind::Name)
        out.insert(n.kids[1]->kids[0]->text);
      if (n.kids[2]->kind == NodeKind::Name)
        out.insert(n.kids[2]->text);
    }
    if (fn->kind == NodeKind::Name) {
      const std::string &callee = fn->text;
      auto it = byCallee.find(callee);
      if (it == byCallee.end())
        it = byCallee.emplace(callee, threadedArgs(callee)).first;
      for (size_t i : it->second) {
        if (i + 1 >= n.kids.size())
          continue;
        // `f g.small` rebinds `g`.
        const Node *a = n.kids[i + 1].get();
        while (a->kind == NodeKind::Field && !a->kids.empty())
          a = a->kids[0].get();
        if (a->kind == NodeKind::Name)
          out.insert(a->text);
      }
    }
    // A closure that writes a capture is threaded through each use, and so
    // is what it writes (ADR 0044, section 6).
    for (const syntax::NodePtr &k : n.kids) {
      if (k->kind == NodeKind::Name && k->flags.empty())
        pending.closures.insert(k->text);
      if (k->kind == NodeKind::Lambda)
        for (const syntax::NodePtr &c : k->kids)
          if (c->kind == NodeKind::Captures)
            for (const syntax::NodePtr &cap : c->kids)
              if (cap->flags == "inout")
                out.insert(cap->text);
    }
  }

  // The positions of the arguments that a call of `name` threads: its
  // `inout` and `out` parameters, over every overload.
  std::vector<size_t> threadedArgs(const std::string &name) {
    // A function that takes a function is kept apart from the overloads,
    // and instantiated for each function passed, but threads its `inout`
    // arguments all the same.
    std::vector<sema::FuncSig *> callees = overloadSet(name);
    if (auto h = findHof(name); h != hofs_.end())
      for (sema::FuncSig &sig : h->second)
        callees.push_back(&sig);
    std::vector<size_t> through;
    for (sema::FuncSig *sig : callees) {
      if ((sig->isGeneric() || !sig->fnParams.empty()) && sig->item) {
        // A generic's parameters are resolved per instance, so read the
        // modifiers from its syntax. Type parameters are deduced, so a
        // call passes no argument for them; `carried` drops buffers by
        // the caller's types.
        size_t arg = 0;
        for (const syntax::NodePtr &p : sig->item->kids[0]->kids) {
          if (p->kind != NodeKind::Param)
            continue;
          if (llvm::is_contained(sig->typeParams, p->text))
            continue;
          const Node *annot = p->kids.empty() ? nullptr : p->kids[0].get();
          const Node *mods =
              annot && !annot->kids.empty() ? annot->kids[0].get() : nullptr;
          if (mods && (sema::hasModifier(mods->text, "inout") ||
                       sema::hasModifier(mods->text, "out")))
            through.push_back(arg);
          ++arg;
        }
      } else {
        std::vector<size_t> t = threaded(*sig);
        through.insert(through.end(), t.begin(), t.end());
      }
    }
    return through;
  }

  static llvm::SmallVector<Value> values(const std::vector<BindingPtr> &bs) {
    llvm::SmallVector<Value> out;
    for (const BindingPtr &b : bs) out.push_back(b->value);
    return out;
  }

  void setValues(const std::vector<BindingPtr> &bs, mlir::ValueRange vs) {
    for (size_t i = 0; i < bs.size(); ++i) {
      bs[i]->value = vs[i];
      debugName(vs[i], bs[i]->name, bs[i]->type);
    }
  }

  // `piac -g` (#658): marks the value of local `name` for the debugger.
  // The location of the op that computes it, or of the block argument that
  // carries it into a loop, becomes `NameLoc(name, FusedLoc<{type, name}>
  // ([where]))`: the local's name, then its Pia type and the type's text as
  // the fused location's metadata, and for a type holding variants, each
  // variant's constructors in tag order as `cases`. Lowering keeps
  // locations, so codegen finds the name and the type on the LLVM op that
  // computes the value (src/codegen/DebugInfo.cpp). Contracts and spec
  // values are erased.
  //
  // A record built here names each field's value as `q.x`, with the whole
  // record's type, since ScalarizeRecords keeps the fields and drops the
  // record; it names a record parameter's arguments the same way. An op
  // may hold several locals, and gets each name; a block argument keeps its
  // first, which the verifier and ScalarizeRecords read.
  void debugName(Value v, llvm::StringRef name, Type t) {
    if (!options_.debugNames || contract_ || ghost_ || !v || !t ||
        name.empty() || name.starts_with("__") ||
        name.find_first_of("#$ ") != llvm::StringRef::npos)
      return;
    llvm::SmallVector<mlir::NamedAttribute> meta{
        b_.getNamedAttr("type", mlir::TypeAttr::get(t)),
        b_.getNamedAttr("name", b_.getStringAttr(sema::typeName(t)))};
    llvm::SmallVector<mlir::NamedAttribute> cases;
    debugCases(t, cases);
    if (!cases.empty())
      meta.push_back(b_.getNamedAttr("cases", b_.getDictionaryAttr(cases)));
    // A record whose `@lower` is a `vector<...>`, such as `simd f32 4`, is
    // one vector value once lowered, not its fields (ADR 0087).
    if (const sema::TypeResolver::TypeLowering *tl = typeLowering(t);
        tl && tl->vector)
      meta.push_back(b_.getNamedAttr("vector", b_.getStringAttr(tl->field)));
    debugPiece(v, name.str(), b_.getDictionaryAttr(meta), t);
  }

  // A loop index used only to index buffers is the induction variable
  // itself once `from_index` folds away, which drops the name debugName
  // put on it; the induction variable carries the name too. Codegen
  // describes it only where its type is the index's lowered width.
  void debugIndex(mlir::BlockArgument iv, Value named) {
    if (options_.debugNames && named.getDefiningOp())
      iv.setLoc(named.getDefiningOp()->getLoc());
  }

  // Each variant `t` holds, by name, with its constructors in tag order.
  void debugCases(Type t, llvm::SmallVectorImpl<mlir::NamedAttribute> &out) {
    if (auto a = mlir::dyn_cast<ArrayType>(t))
      return debugCases(a.getElementType(), out);
    if (auto s = mlir::dyn_cast<SliceType>(t))
      return debugCases(s.getElementType(), out);
    auto rt = mlir::dyn_cast<RecordType>(t);
    if (!rt)
      return;
    std::string name = sema::typeName(rt);
    if (types_.isVariant(rt) &&
        llvm::none_of(out, [&](auto &n) { return n.getName() == name; })) {
      std::vector<const sema::Ctor *> ctors = types_.ctorsOf(rt);
      llvm::SmallVector<mlir::Attribute> names(ctors.size(),
                                               b_.getStringAttr(""));
      for (const sema::Ctor *c : ctors)
        if (c->tag < names.size())
          names[c->tag] = b_.getStringAttr(c->name);
      out.push_back(b_.getNamedAttr(name, b_.getArrayAttr(names)));
    }
    for (Type f : rt.getFieldTypes())
      debugCases(f, out);
  }

  void debugPiece(Value v, const std::string &name, mlir::DictionaryAttr meta,
                  Type t) {
    auto named = [&](Location at) {
      return mlir::NameLoc::get(b_.getStringAttr(name),
                                mlir::FusedLoc::get(&ctx_, {at}, meta));
    };
    auto rt = mlir::dyn_cast<RecordType>(t);
    if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
      if (!arg.getLoc()->findInstanceOf<mlir::NameLoc>())
        arg.setLoc(named(arg.getLoc()));
      return;
    }
    mlir::Operation *op = v.getDefiningOp();
    if (!op)
      return;
    if (auto record = mlir::dyn_cast<RecordOp>(op); record && rt) {
      for (auto [i, field] : llvm::enumerate(record.getFields()))
        if (!rt.isSpecField(i))
          debugPiece(field, name + "." + rt.getFieldNames()[i].str(), meta,
                     rt.getFieldTypes()[i]);
      return;
    }
    // A loop's or a branch's result has no one op that computes it once
    // lowered, so it stays unnamed.
    if (op->getNumResults() != 1 || op->getNumRegions() != 0)
      return;
    Location at = op->getLoc();
    bool named_ = false, has = false;
    at->walk([&](mlir::Location l) {
      if (auto n = mlir::dyn_cast<mlir::NameLoc>(l)) {
        named_ = true;
        has |= n.getName().getValue() == name;
      }
      return mlir::WalkResult::advance();
    });
    if (has)
      return;
    if (!named_) {
      op->setLoc(named(at));
      return;
    }
    // Translation merges a fused location's parts into one line, so the
    // next name wraps the op's own line, which it already has.
    Location line = at;
    if (auto f = at->findInstanceOf<mlir::FileLineColLoc>())
      line = f;
    op->setLoc(mlir::FusedLoc::get(&ctx_, {at, named(line)}));
  }

  // --- functions ------------------------------------------------------

  // `let crc_table : [u32; 256] = [...]`: a top-level array of literals is
  // constant data, not a function. Each use reads it from read-only data.
  void collectConstants() {
    for (auto it = sigs_.begin(); it != sigs_.end();) {
      const sema::FuncSig &sig = it->second;
      auto arr = mlir::dyn_cast_or_null<ArrayType>(sig.result);
      const Node &body = *sig.item->kids[3];
      // One with contracts stays a function, so they are proved.
      if (!sig.params.empty() || !arr || body.kind != NodeKind::ListLit ||
          !sig.item->kids[2]->kids.empty()) {
        ++it;
        continue;
      }
      if (auto values = constValues(body, arr))
        consts_[sig.name] = {arr, *values};
      it = sigs_.erase(it);
    }
  }

  // `let blob : [u8] @embed(file = "...")` (ADR 0070): resolved hermetically
  // from --embed / --embed-path and lowered to `pia.embed` + direct LLVM
  // ConstantDataArray emission.
  void collectEmbeds(const Node &program) {
    const Node *header = nullptr;
    for (const syntax::NodePtr &item : program.kids)
      if (item->kind == NodeKind::ModuleHeader)
        header = item.get();
    std::string modulePrefix;
    std::set<std::string> exportedEmbeds;
    if (header) {
      modulePrefix = header->text;
      std::replace(modulePrefix.begin(), modulePrefix.end(), '.', '$');
      modulePrefix += "$";
      std::set<std::string> claimed;
      for (const syntax::NodePtr &path : header->kids[1]->kids)
        claimed.insert(path->text);
      for (const syntax::NodePtr &item : program.kids)
        if (item->kind == NodeKind::Interface && claimed.count(item->text))
          for (const syntax::NodePtr &k : item->kids)
            if (k->kind == NodeKind::SigVal && syntax::findSigEmbedAttr(*k))
              exportedEmbeds.insert(k->text);
    }
    std::map<std::string, std::string> usedSymbols;
    for (auto it = sigs_.begin(); it != sigs_.end();) {
      const sema::FuncSig &sig = it->second;
      const Node *attr = syntax::findEmbedAttr(*sig.item);
      if (!attr) {
        ++it;
        continue;
      }
      auto slice = mlir::dyn_cast_or_null<SliceType>(sig.result);
      if (!slice) {
        it = sigs_.erase(it);
        continue;
      }
      // An imported `@embed` from another module's `.piai` (ADR 0070 step 3):
      // its bytes live in the exporting module's object file, so we only record
      // its exact length and link symbol here.
      if (sig.item->flags.rfind("import", 0) == 0) {
        auto meta = syntax::parseInterfaceEmbedAttr(*attr, diags_);
        if (meta) {
          std::string sym = meta->symbol;
          if (sym.empty()) {
            std::string mangled = sig.name;
            std::replace(mangled.begin(), mangled.end(), '.', '$');
            sym = "pia$" + mangled;
          }
          embeds_[sig.name] = {slice, std::move(sym),
                               static_cast<int64_t>(meta->length)};
        }
        it = sigs_.erase(it);
        continue;
      }
      auto spec = syntax::parseEmbedAttr(*attr, diags_);
      if (!spec) {
        it = sigs_.erase(it);
        continue;
      }
      auto bytes = syntax::resolveEmbedFile(spec->file, options_.embeds,
                                            attr->loc, diags_);
      if (!bytes) {
        it = sigs_.erase(it);
        continue;
      }
      bool isExported = exportedEmbeds.count(sig.name) != 0;
      std::string sym = spec->hasExplicitSymbol ? spec->symbol
                        : isExported
                            ? ("pia$" + modulePrefix + sig.name)
                            : ("__pia_embed_" + modulePrefix + sig.name);
      auto [seenIt, fresh] = usedSymbols.emplace(sym, sig.name);
      if (!fresh) {
        diags_.error(attr->loc, "duplicate embedded symbol '" + sym +
                                    "' (already used by '" + seenIt->second +
                                    "')");
        it = sigs_.erase(it);
        continue;
      }
      int64_t len = static_cast<int64_t>(bytes->size());
      embeds_[sig.name] = {slice, sym, len};
      if (options_.resolvedEmbeds) {
        syntax::EmbeddedBlob blob;
        blob.name = sig.name;
        blob.file = std::move(spec->file);
        blob.symbol = std::move(sym);
        blob.section = std::move(spec->section);
        blob.align = spec->align;
        blob.isExternal = spec->hasExplicitSymbol || isExported;
        blob.emitLenSymbol = spec->hasExplicitSymbol;
        blob.bytes = std::move(*bytes);
        options_.resolvedEmbeds->push_back(std::move(blob));
      }
      it = sigs_.erase(it);
    }
  }

  // `v` with every array it holds, in fields of records at any depth,
  // copied into storage of its own.
  Value ownArrays(Location l, Value v) {
    if (auto at = mlir::dyn_cast<ArrayType>(v.getType())) {
      Value storage = create<RegionOp>(l, at);
      create<CopyOp>(l, v, storage);
      return storage;
    }
    auto rt = mlir::dyn_cast<RecordType>(v.getType());
    if (!rt || types_.isVariant(rt) || !holdsArray(rt)) return v;
    llvm::SmallVector<Value> fields;
    for (auto [name, ft] : llvm::zip(rt.getFieldNames(), rt.getFieldTypes()))
      fields.push_back(ownArrays(l, create<FieldOp>(l, ft, v, name)));
    return create<RecordOp>(l, rt, fields);
  }

  // Whether a record holds an array, in a field at any depth.
  bool holdsArray(Type t) {
    if (mlir::isa<ArrayType>(t)) return true;
    auto rt = mlir::dyn_cast<RecordType>(t);
    if (!rt || types_.isVariant(rt)) return false;
    for (Type ft : rt.getFieldTypes())
      if (holdsArray(ft)) return true;
    return false;
  }

  // Whether every element of an array literal is an integer literal, so
  // it can be constant data.
  static bool constantElements(const Node &lit) {
    for (const syntax::NodePtr &k : lit.kids) {
      const Node *e = k.get();
      if (e->kind == NodeKind::Neg && e->kids.size() == 1) e = e->kids[0].get();
      if (e->kind != NodeKind::IntLit) return false;
    }
    return true;
  }

  // Fresh storage for a local array (`pia.region`), with the literal's
  // elements stored into it one by one, or another array copied in.
  R genLocalArray(const Node &value, ArrayType arr) {
    Location l = loc(value);
    Value storage = create<RegionOp>(l, arr);
    // A region's elements start as zero.
    if (isZeros(value))
      return TV{storage, arr};
    Type elem = arr.getElementType();
    if (value.kind == NodeKind::ListLit) {
      if (value.kids.size() != arr.getLength())
        return fail(value, "an array literal for " + typeName(arr) +
                               " needs " + plural(arr.getLength(), "element") +
                               ", found " + std::to_string(value.kids.size()));
      for (size_t i = 0; i < value.kids.size(); ++i) {
        const Node &k = *value.kids[i];
        R e = genExpr(k, elem);
        if (!e) return e;
        R c = coerce(*e, elem, k);
        if (!c) return c;
        Value at = create<mlir::arith::ConstantIndexOp>(loc(k),
                                                        static_cast<int64_t>(i));
        create<StoreOp>(loc(k), c->value, storage, at);
      }
      return TV{storage, arr};
    }
    R src = genExpr(value, arr);
    if (!src) return src;
    R c = coerce(*src, arr, value);
    if (!c) return c;
    create<CopyOp>(l, c->value, storage);
    return TV{storage, arr};
  }

  // `zeros`, an array of zero elements of the type it is bound at, unless
  // the program defines the name itself (ADR 0058).
  bool isZeros(const Node &n) {
    return n.kind == NodeKind::Name && n.flags.empty() && n.text == "zeros" &&
           !lookup("zeros") && overloadSet("zeros").empty();
  }

  // The values of an array literal of integer literals, checked against
  // the array type.
  std::optional<mlir::ArrayAttr> constValues(const Node &lit, ArrayType arr) {
    auto elem = mlir::dyn_cast<IntType>(arr.getElementType());
    if (!elem) {
      fail(lit, "constant arrays of " + typeName(arr.getElementType()) +
                    " are not supported yet");
      return std::nullopt;
    }
    if (lit.kids.size() != arr.getLength()) {
      fail(lit, "an array literal for " + typeName(arr) + " needs " +
                    plural(arr.getLength(), "element") + ", found " +
                    std::to_string(lit.kids.size()));
      return std::nullopt;
    }
    llvm::SmallVector<mlir::Attribute> values;
    for (const syntax::NodePtr &k : lit.kids) {
      const Node *n = k.get();
      bool negative = false;
      if (n->kind == NodeKind::Neg && n->kids.size() == 1) {
        negative = true;
        n = n->kids[0].get();
      }
      if (n->kind != NodeKind::IntLit) {
        fail(*k, "an array literal with computed elements needs storage of "
                 "its own: bind it to a local first, as in "
                 "'let a : [u8; 2] = [x; y] in ...'");
        return std::nullopt;
      }
      auto v = sema::parseIntLiteral(n->text);
      if (!v) {
        fail(*k, "invalid integer literal");
        return std::nullopt;
      }
      llvm::APInt x = negative ? -v->value : v->value;
      if (!elem.contains(x)) {
        fail(*k, llvm::toString(x, 10, true) + " does not fit in " +
                     typeName(elem));
        return std::nullopt;
      }
      values.push_back(b_.getIntegerAttr(b_.getIntegerType(kWidth), x));
    }
    return b_.getArrayAttr(values);
  }

  struct Constant {
    ArrayType type;
    mlir::ArrayAttr values;
  };

  struct EmbedEntry {
    SliceType type;
    std::string symbol;
    int64_t length = 0;
  };

  // Whether `sig` is the equality @derive(eq) wrote for a record of
  // integers and bools: its contract is then exactly that every field is
  // equal, which is the solver's equality of the record, so an instance of
  // a generic that compares values of a type parameter calls it where the
  // generic proof has `=` (ADR 0043; Pia.Exec's monoids, ADR 0106).
  // Floats are left out, since IEEE `=` is not identity.
  bool isStructuralEq(const sema::FuncSig &sig) const {
    if (sig.params.size() != 2 || sig.params[0].type != sig.params[1].type ||
        !sig.item)
      return false;
    auto r = mlir::dyn_cast<RecordType>(sig.params[0].type);
    if (!r || sig.source() != "eq_" + r.getName().str())
      return false;
    std::string doc = "Field-by-field equality for " + r.getName().str() +
                      ", made by @derive(eq).";
    bool derived = llvm::any_of(sig.item->comments, [&](const NodePtr &c) {
      return c->text.find(doc) != std::string::npos;
    });
    return derived && llvm::all_of(r.getFieldTypes(), [](Type f) {
             return mlir::isa<IntType>(f) || f.isInteger(1);
           });
  }

  // An entry wrapper of module state (ADR 0120): each state it names is
  // its global, bound under the state's name as the one-element buffer the
  // function it calls takes. Between calls into the module every state
  // meets its invariant, since its initial value was proved to and every
  // function of the module keeps it, and only they write it, so the
  // wrapper assumes it.
  bool bindStates(const Node &item) {
    llvm::StringRef flags(item.flags);
    size_t at = flags.find("state_entry:");
    if (at == llvm::StringRef::npos)
      return true;
    const sema::ModuleState *ms = options_.moduleState;
    if (!ms) {
      fail(item, "module state needs piac's state pass");
      return false;
    }
    llvm::StringRef list = flags.substr(at + 12).split(' ').first;
    llvm::SmallVector<llvm::StringRef> names;
    list.split(names, ',', -1, false);
    // `main`'s wrapper stores the states whose values are computed at run
    // time before it reads them (ADR 0033): they meet their invariants by
    // proof, so it assumes nothing of them.
    llvm::SmallVector<llvm::StringRef> fresh;
    size_t fat = flags.find("state_fresh:");
    if (fat != llvm::StringRef::npos)
      flags.substr(fat + 12).split(' ').first.split(fresh, ',', -1, false);
    std::string prefix = moduleName_;
    std::replace(prefix.begin(), prefix.end(), '.', '$');
    for (llvm::StringRef n : names) {
      auto d = ms->states.find(n.str());
      if (d == ms->states.end()) {
        fail(item, "unknown state '" + n.str() + "'");
        return false;
      }
      const sema::StateDecl &decl = *d->second;
      syntax::NodePtr annot = syntax::makeNode(NodeKind::Annot, decl.loc);
      annot->add(syntax::makeNode(NodeKind::Modifiers, decl.loc,
                                  "borrowed inout mutable"));
      syntax::NodePtr arr = syntax::makeNode(NodeKind::ArrayType, decl.loc);
      arr->add(syntax::clone(*decl.type));
      arr->add(syntax::makeNode(NodeKind::IntLit, decl.loc, "1"));
      annot->add(std::move(arr));
      annot->add(syntax::makeNode(NodeKind::None, decl.loc));
      Type t = types_.resolveAnnot(*keep(std::move(annot)));
      if (!t)
        return false;
      llvm::SmallVector<mlir::Attribute> init;
      for (int64_t v : decl.init)
        init.push_back(b_.getI64IntegerAttr(v));
      std::string symbol =
          "__pia_state_" + (prefix.empty() ? "" : prefix + "$") + n.str();
      auto op = create<StateOp>(loc(item), t, b_.getStringAttr(symbol),
                                b_.getArrayAttr(init));
      BindingPtr b = bind(n.str(), op.getResult(), t, true);
      b->modifiers = "borrowed inout mutable";
      b->writable = true;
      b->entry = op.getResult();
      bool isFresh = llvm::is_contained(fresh, n);
      if (!assumeStateHeld(item, op.getResult(), t, !isFresh))
        return false;
      if (decl.entryInvariant && !isFresh) {
        R p = genPredicate(*keep(syntax::clone(*decl.entryInvariant)));
        if (!p)
          return false;
        derivedAssume(loc(item), p->value);
      }
    }
    return true;
  }

  // Whether an element of type `elem` has a slot state, `moved s.[i]`
  // (#1227): it is linear or has a drop, and owns no slices.
  bool hasSlotState(Type elem) {
    return elem && (isLinear(elem) || hasDrop(elem)) && !ownsSlices(elem);
  }

  // The parameters of `sig` that are states, of the module's own or of a
  // static's instance, whose element has a slot state: a function takes
  // each with its value in its slot and gives it back so (#1254).
  std::vector<size_t> heldStates(const sema::FuncSig &sig) {
    std::vector<size_t> out;
    const sema::ModuleState *ms = options_.moduleState;
    if (!ms)
      return out;
    for (size_t i = 0; i < sig.params.size(); ++i) {
      const sema::Param &p = sig.params[i];
      if (!p.isStatic && !ms->states.count(p.name))
        continue;
      auto arr = mlir::dyn_cast_or_null<ArrayType>(p.type);
      if (arr && hasSlotState(arr.getElementType()))
        out.push_back(i);
    }
    return out;
  }

  // `moved s.[0] = false`: the state's value is in its slot.
  Value stateHeld(const Node &at, Value buf) {
    std::optional<Value> zero =
        genIndexValue(*keep(syntax::makeNode(NodeKind::IntLit, at.loc, "0")));
    Value moved = create<MovedOp>(loc(at), b_.getI1Type(), buf, *zero);
    return create<mlir::arith::XOrIOp>(loc(at), moved,
                                       boolConst(loc(at), true));
  }

  // A state of a linear type, or one with a drop, holds its value between
  // calls into the module: each function that takes it gives it back
  // before it returns (sema::rewriteState says so in its contract). So an
  // entry wrapper assumes its slot is full, or, for a state its launch
  // stores at run time, empty until the store (#1254).
  bool assumeStateHeld(const Node &at, Value buf, Type bufType, bool held) {
    auto arr = mlir::dyn_cast<ArrayType>(bufType);
    if (!arr || !hasSlotState(arr.getElementType()))
      return true;
    Value h = stateHeld(at, buf);
    if (!held)
      h = create<mlir::arith::XOrIOp>(loc(at), h, boolConst(loc(at), true));
    derivedAssume(loc(at), h);
    return true;
  }

  // --- Statics of generic types (ADR 0120, section 2) -------------------
  // One state per instance, `box.cache u8` apart from `box.cache node`.
  // A use is a Name flagged `static_ref` (sema::moduleState); a function's
  // copy names each instance's buffer by its key, `box.cache<u8>`.
  using StaticInstance = Options::StaticFootprints::Instance;

  std::string staticKey(const StaticInstance &i) {
    std::string k = i.family + "<";
    for (size_t j = 0; j < i.args.size(); ++j)
      k += (j ? ", " : "") + typeName(i.args[j]);
    return k + ">";
  }

  const sema::StaticFamily *staticFamily(const std::string &n) const {
    const sema::ModuleState *ms = options_.moduleState;
    if (!ms)
      return nullptr;
    auto f = ms->families.find(n);
    return f == ms->families.end() ? nullptr : &f->second;
  }

  static bool hasStaticRef(const Node &n) {
    if (n.kind == NodeKind::Name && n.flags == sema::kStaticRefFlag)
      return true;
    for (const syntax::NodePtr &k : n.kids)
      if (hasStaticRef(*k))
        return true;
    return false;
  }

  static bool isStateEntry(const Node &item) {
    return item.flags.find("state_entry:") != std::string::npos;
  }

  // Each static ref in `n` becomes the name of its instance's buffer, its
  // type arguments resolved in the current type scopes.
  bool nameInstances(syntax::NodePtr &n,
                     std::map<std::string, StaticInstance> &found) {
    if (n->kind == NodeKind::Quote)
      return true;
    if (n->kind == NodeKind::Name && n->flags == sema::kStaticRefFlag) {
      StaticInstance inst{n->text, {}};
      for (const syntax::NodePtr &a : n->kids) {
        syntax::NodePtr tn = typeNodeOf(*a);
        Type t = tn ? types_.resolve(*keep(std::move(tn))) : Type();
        if (!t) {
          fail(*a, "the static '" + n->text +
                       "' takes types, and this is "
                       "not one");
          return false;
        }
        inst.args.push_back(t);
      }
      std::string key = staticKey(inst);
      found.emplace(key, inst);
      n = syntax::makeNode(NodeKind::Name, n->loc, key);
      return true;
    }
    for (syntax::NodePtr &k : n->kids)
      if (!nameInstances(k, found))
        return false;
    return true;
  }

  // The instances `n` assigns, `key <- e` or a write to part of one.
  static void assignedInstances(const Node &n,
                                const std::map<std::string, StaticInstance> &in,
                                std::set<std::string> &out) {
    if (n.kind == NodeKind::Quote)
      return;
    if (n.kind == NodeKind::Assign && !n.kids.empty()) {
      const Node *target = n.kids[0].get();
      while ((target->kind == NodeKind::Field ||
              target->kind == NodeKind::Index) &&
             !target->kids.empty())
        target = target->kids[0].get();
      if (target->kind == NodeKind::Name && in.count(target->text))
        out.insert(target->text);
    }
    for (const syntax::NodePtr &k : n.kids)
      assignedInstances(*k, in, out);
  }

  // The family's invariant at one instance: its uses, at the family's own
  // parameters, name that instance's buffer.
  syntax::NodePtr instanceInvariant(const sema::StaticFamily &f,
                                    const std::string &key) {
    syntax::NodePtr p = syntax::clone(*f.invariant);
    std::function<void(syntax::NodePtr &)> go = [&](syntax::NodePtr &n) {
      if (n->kind == NodeKind::Name && n->flags == sema::kStaticRefFlag &&
          n->text == f.name) {
        n = syntax::makeNode(NodeKind::Name, n->loc, key);
        return;
      }
      for (syntax::NodePtr &k : n->kids)
        go(k);
    };
    go(p);
    return p;
  }

  // The scalars of the constant `e` at type `t`, in the order
  // ScalarizeRecords gives its leaves, which a static's global starts with
  // (#1254): an integer or bool literal, a record literal of constants, a
  // constructor of a constant or of none (its tag, its payload's leaves,
  // and zero for every other payload's), and `[]` for a slice, which
  // starts empty.
  bool constantLeaves(const Node &e, Type t,
                      llvm::SmallVectorImpl<int64_t> &out) {
    auto zeros = [&](Type u) {
      llvm::SmallVector<Type> leaves;
      transforms::recordLeaves(u, leaves);
      out.append(leaves.size(), 0);
    };
    auto notConstant = [&]() {
      fail(e,
           "a static's initial value is a constant of its type " + typeName(t) +
               ": an integer or bool literal, a record of constants, a "
               "constructor of a constant or of none, or '[]' for a slice; a "
               "value computed at run time goes in the module's @init");
      return false;
    };
    if (auto rt = mlir::dyn_cast<RecordType>(t); rt && types_.isVariant(t)) {
      // `C`, or `C v` with v a constant of C's payload.
      bool applied = e.kind == NodeKind::Apply && e.kids.size() == 2 &&
                     e.kids[0]->kind == NodeKind::Name;
      if (e.kind != NodeKind::Name && !applied)
        return notConstant();
      std::string name = applied ? e.kids[0]->text : e.text;
      name = name.substr(
          name.rfind('.') == std::string::npos ? 0 : name.rfind('.') + 1);
      const sema::Ctor *ctor = nullptr;
      for (const sema::Ctor *c : types_.ctorsOf(t))
        if (c->name == name)
          ctor = c;
      if (!ctor || bool(ctor->payload) != applied)
        return notConstant();
      for (auto [fname, ft] :
           llvm::zip(rt.getFieldNames(), rt.getFieldTypes())) {
        llvm::StringRef field = mlir::cast<mlir::StringAttr>(fname).getValue();
        if (field == "tag")
          out.push_back(ctor->tag);
        else if (applied && field == ctor->name) {
          if (!constantLeaves(*e.kids[1], ft, out))
            return false;
        } else
          zeros(ft);
      }
      return true;
    }
    if (auto rt = mlir::dyn_cast<RecordType>(t)) {
      if (e.kind != NodeKind::RecordLit)
        return notConstant();
      for (auto [i, fname, ft] :
           llvm::enumerate(rt.getFieldNames(), rt.getFieldTypes())) {
        // A spec field's leaves are erased by codegen; the proof of the
        // initial value (sema::moduleState) is what reads its value.
        if (rt.isSpecField(i)) {
          zeros(ft);
          continue;
        }
        const Node *v = nullptr;
        for (const syntax::NodePtr &k : e.kids)
          if (k->kind == NodeKind::FieldInit &&
              k->text == mlir::cast<mlir::StringAttr>(fname).getValue() &&
              !k->kids.empty())
            v = k->kids[0].get();
        if (!v)
          return notConstant();
        if (!constantLeaves(*v, ft, out))
          return false;
      }
      return true;
    }
    if (mlir::isa<SliceType>(t)) {
      if (e.kind != NodeKind::ListLit || !e.kids.empty())
        return notConstant();
      zeros(t);
      return true;
    }
    if (e.kind == NodeKind::BoolLit) {
      out.push_back(e.text == "true" ? 1 : 0);
      return true;
    }
    bool negative = e.kind == NodeKind::Neg && e.kids.size() == 1;
    const Node &lit = negative ? *e.kids[0] : e;
    if (lit.kind != NodeKind::IntLit)
      return notConstant();
    auto v = sema::parseIntLiteral(lit.text);
    if (!v)
      return notConstant();
    llvm::APInt x = negative ? -v->value : v->value;
    out.push_back(x.getSExtValue());
    return true;
  }

  // The family's type as IRGen sees it: the result type of the function
  // that proves its initial value, which is in the program and so has
  // had its region arguments erased (`hold program` is `hold`).
  const Node &familyType(const sema::StaticFamily &f) {
    auto it = sigs_.find(std::string(sema::kInitPrefix) + f.name);
    if (it != sigs_.end() && it->second.item) {
      const Node &ret = *it->second.item->kids[1];
      if (ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
          ret.kids[0]->kind == NodeKind::Annot)
        return *ret.kids[0]->kids[1];
    }
    return *f.type;
  }

  // `borrowed inout mutable [T; 1]`, T the family's type at the instance.
  Type instanceType(const sema::StaticFamily &f, const StaticInstance &inst) {
    std::map<std::string, Type> scope;
    for (size_t i = 0; i < f.params.size() && i < inst.args.size(); ++i)
      scope[f.params[i]] = inst.args[i];
    auto saved = types_.replaceTypeScopes({});
    types_.pushTypeScope(scope);
    syntax::NodePtr annot = syntax::makeNode(NodeKind::Annot, f.loc);
    annot->add(
        syntax::makeNode(NodeKind::Modifiers, f.loc, "borrowed inout mutable"));
    syntax::NodePtr arr = syntax::makeNode(NodeKind::ArrayType, f.loc);
    arr->add(syntax::clone(familyType(f)));
    arr->add(syntax::makeNode(NodeKind::IntLit, f.loc, "1"));
    annot->add(std::move(arr));
    annot->add(syntax::makeNode(NodeKind::None, f.loc));
    Type t = types_.resolveAnnot(*keep(std::move(annot)));
    types_.replaceTypeScopes(std::move(saved));
    return t;
  }

  // In the second run, a function that reaches instances takes their
  // buffers after its written parameters; an entry wrapper binds their
  // globals instead.
  void ensureStaticParams(const sema::FuncSig &csig) {
    const Options::StaticFootprints *fp = options_.footprints;
    if (!fp || csig.isGeneric() || !csig.item ||
        !staticParamsAdded_.insert(csig.name).second ||
        isStateEntry(*csig.item))
      return;
    auto it = fp->footprint.find(csig.name);
    if (it == fp->footprint.end())
      return;
    auto &sig = const_cast<sema::FuncSig &>(csig);
    for (auto &[key, inst] : it->second) {
      const sema::StaticFamily *f = staticFamily(inst.family);
      Type t = f ? instanceType(*f, inst) : Type();
      if (!t)
        continue;
      sema::Param p;
      p.name = key;
      p.type = t;
      p.modifiers = "borrowed inout mutable";
      p.loc = csig.item->loc;
      p.isStatic = true;
      sig.params.push_back(std::move(p));
    }
  }

  // The copy of `sig`'s item that IRGen generates when the module has
  // statics of generic types: each use names its instance's buffer, and a
  // function that takes buffers requires and ensures each instance's
  // invariant and keeps it at every loop. `entry` gets the instances whose
  // globals to bind: in the first run, those the function names; in the
  // second, an entry wrapper's footprint.
  bool prepareStatics(sema::FuncSig &sig,
                      std::map<std::string, StaticInstance> &entry) {
    const Node &orig = *sig.item;
    const std::map<std::string, StaticInstance> *fp = nullptr;
    if (options_.footprints)
      if (auto f = options_.footprints->footprint.find(sig.name);
          f != options_.footprints->footprint.end())
        fp = &f->second;
    if (!fp && !hasStaticRef(orig))
      return true;
    auto saved = types_.replaceTypeScopes({});
    if (!sig.typeArgs.empty())
      types_.pushTypeScope(sig.typeArgs);
    syntax::NodePtr copy = syntax::clone(orig);
    std::map<std::string, StaticInstance> direct;
    bool ok = nameInstances(copy, direct);
    types_.replaceTypeScopes(std::move(saved));
    if (!ok)
      return false;
    if (options_.collect) {
      for (auto &[k, i] : direct)
        options_.collect->direct[sig.name].emplace(k, i);
      assignedInstances(*copy, direct,
                        options_.collect->directWrites[sig.name]);
      entry = direct;
    } else if (fp && isStateEntry(orig)) {
      entry = *fp;
    } else if (fp) {
      Node &contracts = *copy->kids[2];
      // An instance the function never assigns, itself or through a call,
      // keeps its value, as a module state it only reads does (#1254).
      const std::set<std::string> *wrote = nullptr;
      if (auto w = options_.footprints->writes.find(sig.name);
          w != options_.footprints->writes.end())
        wrote = &w->second;
      for (auto &[key, inst] : *fp) {
        if (wrote && wrote->count(key))
          continue;
        syntax::NodePtr same =
            syntax::makeNode(NodeKind::Binary, orig.loc, "=");
        same->flags = "state_frame";
        const std::string &name = key;
        auto value = [&] {
          syntax::NodePtr i = syntax::makeNode(NodeKind::Index, orig.loc);
          i->add(syntax::makeNode(NodeKind::Name, orig.loc, name));
          i->add(syntax::makeNode(NodeKind::IntLit, orig.loc, "0"));
          return i;
        };
        same->add(value());
        syntax::NodePtr old = syntax::makeNode(NodeKind::Apply, orig.loc);
        old->add(syntax::makeNode(NodeKind::Name, orig.loc, "old"));
        old->add(value());
        same->add(std::move(old));
        syntax::NodePtr e = syntax::makeNode(NodeKind::Ensures, orig.loc);
        e->add(std::move(same));
        contracts.add(std::move(e));
      }
      for (auto &[key, inst] : *fp) {
        const sema::StaticFamily *f = staticFamily(inst.family);
        if (!f || !f->invariant)
          continue;
        syntax::NodePtr p = instanceInvariant(*f, key);
        syntax::NodePtr r = syntax::makeNode(NodeKind::Requires, p->loc);
        r->add(syntax::clone(*p));
        contracts.kids.insert(contracts.kids.begin(), std::move(r));
        syntax::NodePtr e = syntax::makeNode(NodeKind::Ensures, p->loc);
        e->add(syntax::clone(*p));
        contracts.add(std::move(e));
        if (copy->kids.size() > 3)
          sema::addLoopInvariant(*copy->kids[3], *p);
      }
    }
    sig.item = keep(std::move(copy));
    return true;
  }

  // Binds each instance to its global, whose value between calls into the
  // module meets the family's invariant (the initial value was proved to,
  // and every function that takes the buffer keeps it).
  bool bindInstances(const Node &item,
                     const std::map<std::string, StaticInstance> &insts) {
    for (auto &[key, inst] : insts) {
      if (lookup(key))
        continue;
      const sema::StaticFamily *f = staticFamily(inst.family);
      // Named by the module that owns the static, so every object that
      // uses an instance names one global (ADR 0120, section 2).
      std::string prefix = f && !f->module.empty() ? f->module : moduleName_;
      std::replace(prefix.begin(), prefix.end(), '.', '$');
      Type t = f ? instanceType(*f, inst) : Type();
      if (!t)
        return false;
      llvm::SmallVector<int64_t> scalars(f->init.begin(), f->init.end());
      if (f->initExpr &&
          !constantLeaves(*f->initExpr,
                          mlir::cast<ArrayType>(t).getElementType(), scalars))
        return false;
      llvm::SmallVector<mlir::Attribute> init;
      for (int64_t v : scalars)
        init.push_back(b_.getI64IntegerAttr(v));
      // An imported family's key carries its module's name already.
      std::string own = key;
      if (f && !f->module.empty() &&
          llvm::StringRef(own).starts_with(f->module + "."))
        own = own.substr(f->module.size() + 1);
      std::string symbol =
          "__pia_static_" + (prefix.empty() ? "" : prefix + "$");
      for (char c : own)
        symbol += std::isalnum(static_cast<unsigned char>(c)) || c == '.' ||
                          c == '_' || c == '$'
                      ? c
                      : '_';
      auto op = create<StateOp>(loc(item), t, b_.getStringAttr(symbol),
                                b_.getArrayAttr(init));
      BindingPtr b = bind(key, op.getResult(), t, true);
      b->modifiers = "borrowed inout mutable";
      b->writable = true;
      b->entry = op.getResult();
      if (!assumeStateHeld(item, op.getResult(), t, true))
        return false;
      if (f->invariant) {
        R p = genPredicate(*keep(instanceInvariant(*f, key)));
        if (!p)
          return false;
        derivedAssume(loc(item), p->value);
      }
    }
    return true;
  }

  void genFunction(const std::string &name) {
    auto it = sigs_.find(name);
    if (it == sigs_.end() || it->second.isGeneric()) return;
    sema::FuncSig &sig = it->second;
    ensureStaticParams(sig);
    struct ItemScope {
      sema::FuncSig &sig;
      const Node *saved;
      ~ItemScope() { sig.item = saved; }
    } itemScope{sig, sig.item};
    std::map<std::string, StaticInstance> entryInstances;
    if (options_.moduleState && !options_.moduleState->families.empty() &&
        !prepareStatics(sig, entryInstances))
      return;
    const Node &item = *sig.item;
    // A generic function from another module's interface sees that
    // module's functions, as its own body did there (ADR 0039).
    AdlScope adl(adlModule_, fromModule(item));
    // An instance at records of other modules sees their functions too,
    // which meet the requirements its constraints promise (overloadSet).
    std::vector<Type> typeArgs;
    for (const auto &[n, t] : sig.typeArgs)
      typeArgs.push_back(t);
    struct ArgModules {
      std::vector<std::string> &slot, saved;
      ~ArgModules() { slot = std::move(saved); }
    } argModules{argModules_,
                 std::exchange(argModules_, recordModules(typeArgs))};
    // A box's call through its union (ADR 0046) assumes that the object's
    // requirement is the erased one: the use check at widen proved it meets
    // the contract, which is all a caller is told.
    struct TrustScope {
      bool &t;
      bool saved;
      ~TrustScope() { t = saved; }
    } trustScope{trusted_, trusted_};
    if (hasFlag(item, "box_trusted")) trusted_ = true;
    Location l = loc(item);
    // An instance's body sees its type parameters as their arguments.
    struct TypeScope {
      sema::TypeResolver &types;
      std::vector<std::map<std::string, Type>> saved;
      ~TypeScope() { types.replaceTypeScopes(std::move(saved)); }
    } typeScope{types_, types_.replaceTypeScopes({})};
    if (!sig.typeArgs.empty()) types_.pushTypeScope(sig.typeArgs);
    adapted_ = sig.adapted;
    adapterFor_ = sig.adapterFor;

    llvm::SmallVector<Type> argTypes;
    for (const sema::Param &p : sig.params) argTypes.push_back(p.type);
    // The result, then the final value of each threaded parameter.
    auto resultTypes = [&](Type t) {
      llvm::SmallVector<Type> out;
      if (t && !isUnit(t)) out.push_back(t);
      for (size_t i : threaded(sig)) out.push_back(sig.params[i].type);
      return out;
    };

    b_.setInsertionPointToEnd(module_.getBody());
    auto fn = create<mlir::func::FuncOp>(
        l, sig.name, b_.getFunctionType(argTypes, resultTypes(sig.result)));
    // An instance is internal: C calls the generic's instances only through
    // Pia functions, which name concrete types.
    if (!sig.typeArgs.empty()) fn.setPrivate();
    // An instance at concrete types, which the verifier counts against its
    // generic's proof (ADR 0043). A lemma's instance is one too, so that a
    // generic function that calls a generic lemma is still an instance of
    // its own proof at each instance.
    if (!sig.typeArgs.empty() && !checking_) {
      bool concrete = true;
      for (auto &[n, t] : sig.typeArgs) concrete &= !standIns_.contains(t);
      if (concrete) {
        fn->setAttr("pia.instance_of",
                    b_.getStringAttr(llvm::StringRef(sig.name).split('<').first));
        // Its types, by which the verifier finds the use checks it rests
        // on (trustItems).
        llvm::SmallVector<mlir::Attribute> args;
        for (auto &[n, t] : sig.typeArgs)
          if (t)
            args.push_back(b_.getStringAttr(sema::typeName(t)));
        fn->setAttr("pia.type_args", b_.getArrayAttr(args));
      }
    }
    // A specialisation of a higher-order function proved once is an
    // instance of that proof (ADR 0044, step 6).
    if (auto p = provedBy_.find(llvm::StringRef(sig.name).split('<').first.str());
        p != provedBy_.end()) {
      bool concrete = true;
      for (auto &[n, t] : sig.typeArgs) concrete &= !standIns_.contains(t);
      if (concrete && !checking_)
        fn->setAttr("pia.instance_of", b_.getStringAttr(p->second));
      // At another proof's stand-ins, it is part of that proof, which then
      // holds only if this one's does (the verifier checks both).
      else if (!concrete)
        fn->setAttr("pia.proved_by", b_.getStringAttr(p->second));
    }
    // A spec function copied from another module's interface is proved by
    // that module; here it is only unfolded (ADR 0039).
    if (sig.typeArgs.empty() && hasFlag(item, "spec"))
      if (std::string from = fromModule(item); !from.empty())
        fn->setAttr("pia.spec_from", b_.getStringAttr(from));
    // A law or requirement contract that the concept's module proved.
    if (auto a = assertClaims_.find(sig.name); a != assertClaims_.end())
      fn->setAttr("pia.assert_claim", b_.getStringAttr(a->second));
    if (auto c = certified_.find(sig.name); c != certified_.end())
      fn->setAttr("pia.certified", b_.getStringAttr(c->second));
    if (auto u = useChecks_.find(sig.name); u != useChecks_.end())
      fn->setAttr("pia.use_check", b_.getStringAttr(u->second));
    // A function reference's wrapper: callers see only the arrow's
    // contract, not the body (ADR 0071, section 3).
    if (proxies_.count(sig.name))
      fn->setAttr("pia.proxy", b_.getUnitAttr());
    if (isStructuralEq(sig))
      fn->setAttr("pia.structural_eq", b_.getUnitAttr());
    // A box's pack and calls (ADR 0046, the cache-line amendment): their
    // bodies are the box's own ops, and callers see only their contracts,
    // which the use check at widen justifies.
    if (boxOp(item).kind != BoxOp::None)
      fn->setAttr("pia.proxy", b_.getUnitAttr());
    if (references_.count(sig.name))
      fn->setAttr("pia.reference", b_.getUnitAttr());
    if (auto e = exports_.find(sig.name); e != exports_.end()) {
      fn->setAttr(PiaDialect::getExportAttrName(),
                  b_.getStringAttr(e->second));
      if (abiC_.count(sig.name))
        fn->setAttr(PiaDialect::getAbiCAttrName(), b_.getUnitAttr());
      if (auto n = linkNames_.find(sig.name); n != linkNames_.end())
        fn->setAttr("pia.link_name", b_.getStringAttr(n->second));
    }
    // The parameters the function hands back after its result, which
    // codegen may pass by reference instead (codegen/ByReference.h).
    for (size_t i : threaded(sig))
      fn.setArgAttr(i, "pia.threaded", b_.getUnitAttr());
    for (size_t i = 0; i < sig.params.size(); ++i) {
      if (!sig.params[i].modifiers.empty())
        fn.setArgAttr(i, PiaDialect::getModifiersAttrName(),
                      b_.getStringAttr(sig.params[i].modifiers));
      // Codegen erases a spec parameter, and the arguments calls pass for
      // it (ADR 0058).
      if (sig.params[i].spec)
        fn.setArgAttr(i, PiaDialect::getSpecStateAttrName(), b_.getUnitAttr());
      if (auto marks = oneAddresses(sig.params[i].type))
        fn.setArgAttr(i, PiaDialect::getOneAddressAttrName(), marks);
    }
    markApart(fn, sig);
    if (sig.result && !isUnit(sig.result))
      if (auto marks = oneAddresses(sig.result))
        fn.setResultAttr(0, PiaDialect::getOneAddressAttrName(), marks);
    Block *entry = fn.addEntryBlock();
    b_.setInsertionPointToStart(entry);

    scopes_.clear();
    regionBindings_.clear();
    // Each function has its own counters (ADR 0062); an instance made while
    // another function is generated leaves that one's alone.
    struct CostScope {
      std::vector<Counter> &costs;
      std::string &symbol;
      bool &ok;
      std::vector<Counter> saved;
      std::string savedSymbol;
      bool savedOk;
      ~CostScope() {
        costs = std::move(saved);
        symbol = std::move(savedSymbol);
        ok = savedOk;
      }
    } costScope{costs_,
                costSymbol_,
                spentOk_,
                std::move(costs_),
                std::move(costSymbol_),
                spentOk_};
    costs_.clear();
    costSymbol_ = sig.name;
    spentOk_ = false;
    pushScope();
    for (size_t i = 0; i < sig.params.size(); ++i) {
      const sema::Param &p = sig.params[i];
      // The verifier names counterexample values after the parameters, and
      // with `piac -g` the debugger shows them (`debugName`).
      entry->getArgument(i).setLoc(loc(p.loc));
      debugName(entry->getArgument(i), p.name, p.type);
      if (!mlir::isa<mlir::NameLoc>(entry->getArgument(i).getLoc()))
        entry->getArgument(i).setLoc(
            mlir::NameLoc::get(b_.getStringAttr(p.name), loc(p.loc)));
      checkFresh(p.name, p.loc);
      BindingPtr b = bind(p.name, entry->getArgument(i), p.type,
                          sema::hasModifier(p.modifiers, "mutable"));
      b->modifiers = p.modifiers;
      b->isParam = true;
      b->spec = p.spec;
      b->keeps = p.keeps;
      b->entry = entry->getArgument(i);
      for (const std::string &r : p.regions) b->lenders.push_back(regionBinding(r));
      // A parameter of a type with regions, which names none, has one of
      // its own.
      if (p.regions.empty() && holdsRegionField(p.type))
        b->lenders.push_back(regionBinding("'" + p.name + "'", p.name));
    }
    // Index types (ADR 0086): a range's bounds are in order, and an array
    // over a range has as many elements as it has positions. A range comes
    // only from a spread, at a collective's call, which is where these
    // hold.
    bool hasRange = false;
    for (const syntax::NodePtr &pn : item.kids[0]->kids) {
      BindingPtr b = pn->kind == NodeKind::Param ? lookup(pn->text) : nullptr;
      if (!b || !b->isParam)
        continue;
      if (b->type == types_.rangeType()) {
        hasRange = true;
        Value lo = create<FieldOp>(l, types_.usize(), b->value, "lo");
        Value hi = create<FieldOp>(l, types_.usize(), b->value, "hi");
        derivedAssume(l, cmp(l, CmpPredicate::le, lo, hi));
        continue;
      }
      const Node *annot = pn->kids.empty() ? nullptr : pn->kids[0].get();
      if (!annot || annot->kind != NodeKind::Annot ||
          annot->kids[1]->kind != NodeKind::ArrayType)
        continue;
      const Node &len = *annot->kids[1]->kids[1];
      BindingPtr r =
          len.kind == NodeKind::Name || len.kind == NodeKind::TypeName
              ? lookup(len.text)
              : nullptr;
      if (!r || !r->isParam || r->type != types_.rangeType())
        continue;
      b->over = r;
      Value lo = create<FieldOp>(l, types_.usize(), r->value, "lo");
      Value hi = create<FieldOp>(l, types_.usize(), r->value, "hi");
      Value n = create<FromIndexOp>(
          l, types_.usize(), create<LenOp>(l, b_.getIndexType(), b->value));
      // In usize, not as exact integers: the bounds goals compare
      // bit-vectors, and a fact that converts them to integers is one Z3
      // gives up on. `lo <= hi` makes the wrapping subtraction exact.
      Value count = exactWrap(
          create<SubOp>(l, types_.usize(), hi, lo,
                        OverflowModeAttr::get(&ctx_, OverflowMode::wrap)));
      derivedAssume(l, cmp(l, CmpPredicate::eq, n, count));
    }
    // An instance's value parameters are constants: `n` is 8 in the
    // instance of `last` for a `row 8 r` (ADR 0074).
    for (const std::string &name : sig.valueParams) {
      auto a = sig.typeArgs.find(name);
      if (a == sig.typeArgs.end())
        continue;
      // A whole shape, `s` in `(a : matrix s r)`.
      if (auto tuple = mlir::dyn_cast<mlir::TupleType>(a->second)) {
        llvm::SmallVector<llvm::APInt> extents;
        for (Type e : tuple.getTypes())
          extents.push_back(mlir::cast<IntType>(e).getLo());
        auto [value, type] = shapeConstant(l, extents);
        bind(name, value, type, false);
        continue;
      }
      auto single = mlir::dyn_cast<IntType>(a->second);
      if (!single || single.getLo() != single.getHi())
        continue;
      llvm::APInt v = single.getLo().sextOrTrunc(kWidth);
      Type t = v.isNegative() ? types_.builtin("i64") : types_.usize();
      bind(name,
           create<ConstantOp>(l, t,
                              b_.getIntegerAttr(b_.getIntegerType(kWidth), v)),
           t, false);
    }

    overflow_ = OverflowMode::proof;
    fpFlags_ = mlir::arith::FastMathFlags::none;
    fuel_ = 0;
    claim_.clear();
    opaque_ = false;
    owns_.clear();
    variadic_.reset();
    lower_ = nullptr;
    collective_ = nullptr;
    case_ = nullptr;
    deref_ = nullptr;
    length_ = nullptr;
    solver_.clear();
    ghost_ = false;
    triggers_.clear();
    const Node &ret = *item.kids[1];
    if (ret.kind == NodeKind::RetAnnot && ret.kids.size() > 1 &&
        !genAttributes(*ret.kids[1]))
      return;
    // `@solver(...)`: how Z3 solves this function's goals (ADR 0036).
    if (!solver_.empty()) fn->setAttr("pia.solver", b_.getStringAttr(solver_));
    bool isSpec = hasFlag(item, "spec"), isLemma = hasFlag(item, "lemma");
    bool isAxiom = hasFlag(item, "axiom");
    ghost_ = isSpec || isLemma || isAxiom;
    // A theory's members are named `T.x` (ADR 0036).
    if (hasFlag(item, "theory")) {
      // An imported theory's are `M.T.x` (ADR 0088), so the theory is
      // everything before the member's name.
      std::string theory = llvm::StringRef(sig.name).rsplit('.').first.str();
      fn->setAttr("pia.theory", b_.getStringAttr(theory));
      if (auto m = theoryInfo_.modelled.find(theory);
          m != theoryInfo_.modelled.end())
        fn->setAttr("pia.modelled", b_.getStringAttr(m->second));
      else if (auto l = theoryInfo_.leanModelled.find(theory);
               l != theoryInfo_.leanModelled.end())
        fn->setAttr("pia.modelled", b_.getStringAttr(l->second));
      else if (theoryInfo_.boxModelled.count(theory))
        fn->setAttr("pia.modelled", b_.getStringAttr("widen"));
      else if (theoryInfo_.importModelled.count(theory))
        fn->setAttr("pia.modelled", b_.getStringAttr("imported"));
      else if (auto f = theoryInfo_.foreignModelled.find(theory);
               f != theoryInfo_.foreignModelled.end())
        fn->setAttr("pia.foreign_model", b_.getStringAttr(f->second));
    }
    // A model's items, and the lemmas that check it, see its definitions;
    // nothing else does (sealing).
    if (auto m = theoryInfo_.modelOf.find(sig.name);
        m != theoryInfo_.modelOf.end())
      fn->setAttr("pia.model", b_.getStringAttr(m->second));
    // An `@target(m)` function's proofs see m's values (ADR 0049).
    if (auto t = theoryInfo_.targetOf.find(sig.name);
        t != theoryInfo_.targetOf.end())
      fn->setAttr("pia.target", b_.getStringAttr(t->second));
    if (auto w = theoryInfo_.witnesses.find(sig.name);
        w != theoryInfo_.witnesses.end())
      fn->setAttr("pia.witness_of", b_.getStringAttr(w->second));
    if (auto o = theoryInfo_.obligations.find(sig.name);
        o != theoryInfo_.obligations.end())
      fn->setAttr("pia.obligation",
                  b_.getStringAttr("the model '" + o->second.first +
                                   "' meets the axiom '" + o->second.second +
                                   "'"));
    // The model check's proof that a sort's type has a value (ADR 0102,
    // section 1): a witness's postcondition, or, with no witness, a lemma
    // whose hypotheses the verifier shows satisfiable (`pia.carrier`).
    if (auto c = theoryInfo_.carriers.find(sig.name);
        c != theoryInfo_.carriers.end()) {
      fn->setAttr("pia.obligation",
                  b_.getStringAttr("the model '" + c->second.first +
                                   "' gives the sort '" + c->second.second +
                                   "' a type with a value"));
      if (!theoryInfo_.named.count(sig.name))
        fn->setAttr("pia.carrier", b_.getUnitAttr());
      else
        fn->setAttr("pia.case_failure",
                    b_.getStringAttr("the value '@witness' names is not one "
                                     "of the sort's type: it breaks the "
                                     "type's refinements or invariant"));
    }
    // A concept's law at a type says which law it is (requirementsUnmet).
    if (auto l = lawClaims_.find(sig.name); l != lawClaims_.end()) {
      fn->setAttr("pia.obligation", b_.getStringAttr(l->second));
      fn->setAttr(
          "pia.case_failure",
          b_.getStringAttr("the functions that meet the concept break this law "
                           "at these values, so the types do not meet it: fix "
                           "them, or call a function that does not ask for the "
                           "concept, such as a sequential loop"));
    }
    // A frame lemma that piac wrote for a `reads` clause (ADR 0060,
    // section 3) says what it checks.
    if (llvm::StringRef(sig.name).ends_with("'frame") &&
        hasFlag(item, "lemma")) {
      std::string f = llvm::StringRef(sig.name).drop_back(6).str();
      fn->setAttr("pia.obligation",
                  b_.getStringAttr("'" + f +
                                   "' gives the same result for "
                                   "buffers that agree on what it reads"));
      fn->setAttr("pia.assert_claim",
                  b_.getStringAttr("'" + f +
                                   "' reads only the cells its "
                                   "'reads' clause names"));
    }
    if (!triggers_.empty() && !isAxiom) {
      fail(*triggers_.front(), "@trigger applies only to an axiom");
      return;
    }
    if (case_ && !genCase(*case_, isLemma, fn))
      return;
    // A theory's abstract spec function has no body: to the verifier it is
    // an uninterpreted function (ADR 0036).
    if (hasFlag(item, "abstract")) {
      fn.getBody().getBlocks().clear();
      fn.setPrivate();
      fn->setAttr(PiaDialect::getSpecAttrName(), b_.getUnitAttr());
      fn->setAttr(PiaDialect::getAbstractAttrName(), b_.getUnitAttr());
      // A constant of `Target` is a value in code too: codegen puts in the
      // value of the model compiled for (ADR 0049).
      if (isTargetValue(sig))
        fn->setAttr("pia.target_value",
                    b_.getStringAttr(theoryInfo_.modelled.at("Target") +
                                     sig.name.substr(6)));
      return;
    }
    // An imported function's body is in another module (ADR 0039).
    if (hasFlag(item, "import")) {
      // An imported spec function or lemma has no code in its module, so
      // codegen erases calls to it too. The verifier sees an import.
      if (isSpec || isLemma || isAxiom)
        fn->setAttr("pia.import_ghost", b_.getStringAttr(isSpec    ? "spec"
                                                         : isLemma ? "lemma"
                                                                   : "axiom"));
      // An imported collective is split into phases at like a local one:
      // codegen calls it once for the whole spread (ADR 0086). Its module
      // checked its `@collective`.
      if (collectiveAttrOf(&item))
        fn->setAttr("pia.collective", b_.getUnitAttr());
      genImport(item, sig, fn);
      return;
    }
    // Code may take and return spec-only state, which codegen erases, but
    // not in a buffer (ADR 0041).
    if (!ghost_) {
      for (const sema::Param &p : sig.params)
        if (!p.spec && specInBuffer(p.type)) {
          diags_.error(p.loc, "the parameter '" + p.name + "' has " +
                                  specInBufferMessage(p.type));
          return;
        }
      if (specInBuffer(sig.result)) {
        fail(ret, "'" + name + "' returns a value of " +
                      specInBufferMessage(sig.result));
        return;
      }
    }
    if (fuel_ && !isSpec && !isLemma) {
      fail(item, "@fuel applies only to a spec function or a lemma");
      return;
    }
    if (opaque_ && !isSpec) {
      fail(item, "@opaque applies only to a spec function (ADR 0063)");
      return;
    }
    if (opaque_)
      fn->setAttr("pia.opaque", b_.getUnitAttr());
    if (isSpec || isLemma) {
      // Specification code only says what other code means: it cannot
      // write through its parameters (docs/verification.md).
      for (const sema::Param &p : sig.params)
        if (sema::hasModifier(p.modifiers, "out") ||
            sema::hasModifier(p.modifiers, "inout") ||
            sema::hasModifier(p.modifiers, "mutable")) {
          diags_.error(p.loc, std::string("a parameter of a ") +
                                  (isSpec ? "spec function" : "lemma") +
                                  " cannot be out, inout or mutable");
          return;
        }
      fn->setAttr(isSpec ? PiaDialect::getSpecAttrName()
                         : PiaDialect::getLemmaAttrName(),
                  b_.getUnitAttr());
      if (fuel_)
        fn->setAttr(PiaDialect::getFuelAttrName(),
                    b_.getI64IntegerAttr(fuel_));
      // `@claim("...")` names what a lemma's postcondition says, for the
      // report, as a litmus test's lemmas do (ADR 0052).
      if (!claim_.empty())
        fn->setAttr("pia.obligation", b_.getStringAttr(claim_));
    }
    if (!claim_.empty() && !isLemma) {
      fail(item, "@claim applies only to a lemma");
      return;
    }

    // A parameter whose record type refines its fields holds them: the
    // caller proves them, and the body assumes them (ADR 0036).
    for (size_t i = 0; i < sig.params.size(); ++i)
      if (!refine(entry->getArgument(i), sig.params[i].type, false)) return;

    if (isAxiom) {
      fn->setAttr(PiaDialect::getAxiomAttrName(), b_.getUnitAttr());
      genAxiom(item, sig);
      return;
    }

    // `= by lean T`: a lemma proved in Lean (ADR 0061). Here it is only its
    // contracts, which callers assume; the verifier checks its receipt
    // where it would prove a body.
    if (isLemma && item.kids[3]->kind == NodeKind::ByLean) {
      fn->setAttr("pia.lean", b_.getStringAttr(item.kids[3]->text));
      fn->setAttr("pia.lean_lemma", b_.getStringAttr(item.text));
      genLeanLemma(item, sig);
      return;
    }

    const Node &contracts = *item.kids[2];
    // A state's slot is full when the function is called (#1254).
    for (size_t i : heldStates(sig))
      create<contract::RequiresOp>(loc(item),
                                   stateHeld(item, entry->getArgument(i)));
    for (const syntax::NodePtr &c : contracts.kids) {
      if (c->kind == NodeKind::Requires) {
        R p = genPredicate(*c->kids[0]);
        if (!p) return;
        create<contract::RequiresOp>(loc(*c), p->value);
      } else if (c->kind == NodeKind::Decreases) {
        R m = genContractExpr(*c->kids[0], Type());
        if (!m) return;
        create<contract::DecreasesOp>(loc(*c), m->value);
      } else if (c->kind == NodeKind::Reveal) {
        // `with f, g` after the contracts: revealed in the whole body.
        auto fs = revealed(*c);
        if (!fs)
          return;
        for (const std::string &f : *fs)
          create<contract::RevealOp>(loc(*c), f);
      } else if (c->kind == NodeKind::Invariant) {
        fail(*c, "'invariant' belongs to a state, which only the REPL "
                 "supports yet (ADR 0031)");
        return;
      } else if (c->kind == NodeKind::Reads) {
        // `reads xs.[lo .. hi]`: the spec function's footprint (ADR 0060,
        // section 3).
        const Node &e = *c->kids[0];
        if (!hasFlag(item, "spec")) {
          fail(*c, "only a spec function says what it reads");
          return;
        }
        bool byOwner = c->kids.size() == 2;
        // `reads xs.[c] where owner.[c] = v`: the cells an owner array
        // gives to v.
        const Node *ownerAt = nullptr, *value = nullptr;
        if (byOwner) {
          // `owner.[c] = v`, as written or as the operator expands it,
          // `eq (owner.[c]) v`.
          const Node &w = *c->kids[1];
          const Node *lhs = nullptr, *rhs = nullptr;
          if (w.kind == NodeKind::Binary && w.text == "=")
            lhs = w.kids[0].get(), rhs = w.kids[1].get();
          else if (w.kind == NodeKind::Apply && w.kids.size() == 3 &&
                   w.kids[0]->kind == NodeKind::Name && w.kids[0]->text == "eq")
            lhs = w.kids[1].get(), rhs = w.kids[2].get();
          if (lhs && e.kind == NodeKind::Index &&
              e.kids[1]->kind == NodeKind::Name &&
              lhs->kind == NodeKind::Index &&
              lhs->kids[0]->kind == NodeKind::Name &&
              lhs->kids[1]->kind == NodeKind::Name &&
              lhs->kids[1]->text == e.kids[1]->text) {
            ownerAt = lhs->kids[0].get();
            value = rhs;
          }
        }
        if (e.kind != NodeKind::Index || e.kids[0]->kind != NodeKind::Name ||
            (!byOwner && e.kids[1]->kind != NodeKind::Range) ||
            (byOwner && !ownerAt)) {
          fail(e, "a footprint is a range of a buffer parameter, as in "
                  "'reads xs.[lo .. hi]', or the cells an owner array gives "
                  "to a value, as in 'reads xs.[c] where owner.[c] = v'");
          return;
        }
        BindingPtr buf = lookup(e.kids[0]->text);
        if (!buf || !buf->isParam || !elementType(buf->type)) {
          fail(*e.kids[0], "a footprint names a buffer parameter");
          return;
        }
        if (byOwner) {
          BindingPtr owner = lookup(ownerAt->text);
          if (!owner || !owner->isParam || !elementType(owner->type) ||
              !mlir::isa<IntType>(elementType(owner->type))) {
            fail(*ownerAt,
                 "a footprint's owner is an array parameter of integers");
            return;
          }
          R v = genContractExpr(*value, Type());
          if (!v)
            return;
          create<contract::ReadsOp>(loc(*c), buf->value, v->value, v->value,
                                    owner->value);
        } else {
          R lo = genContractExpr(*e.kids[1]->kids[0], types_.usize());
          R hi = lo ? genContractExpr(*e.kids[1]->kids[1], types_.usize())
                    : std::nullopt;
          if (!lo || !hi)
            return;
          create<contract::ReadsOp>(loc(*c), buf->value, lo->value, hi->value,
                                    Value());
        }
      }
    }

    if (!genCostClauses(contracts, ghost_))
      return;

    // A spec function's body is specification, like a contract: it may
    // use quantifiers, and it is never compiled.
    const Node &bodyNode = *item.kids[3];
    // The body is the first scope a `?` can leave (ADR 0028).
    struct FrameScope {
      std::deque<Frame> &frames;
      std::deque<Frame> saved;
      ~FrameScope() { frames = std::move(saved); }
    } frameScope{frames_, std::move(frames_)};
    struct MovedScope {
      std::map<BindingPtr, Move> &moved;
      std::map<BindingPtr, Move> saved;
      unsigned &depth, savedDepth;
      ~MovedScope() {
        moved = std::move(saved);
        depth = savedDepth;
      }
    } movedScope{moved_, std::move(moved_), loopDepth_, loopDepth_};
    moved_.clear();
    // Moves out of buffer elements are this function's own.
    struct ElementScope {
      std::map<const Node *, mlir::Operation *> &moved;
      std::map<const Node *, syntax::SourceLoc> &copied;
      std::map<const Node *, BindingPtr> &roots;
      std::map<const Node *, std::pair<syntax::SourceLoc, Type>> &owners;
      std::map<const Node *, mlir::Operation *> savedMoved;
      std::map<const Node *, syntax::SourceLoc> savedCopied;
      std::map<const Node *, BindingPtr> savedRoots;
      std::map<const Node *, std::pair<syntax::SourceLoc, Type>> savedOwners;
      ~ElementScope() {
        moved = std::move(savedMoved);
        copied = std::move(savedCopied);
        roots = std::move(savedRoots);
        owners = std::move(savedOwners);
      }
    } elementScope{movedOut_,
                   copiedOut_,
                   elementRoots_,
                   copiedOwner_,
                   std::move(movedOut_),
                   std::move(copiedOut_),
                   std::move(elementRoots_),
                   std::move(copiedOwner_)};
    movedOut_.clear();
    copiedOut_.clear();
    elementRoots_.clear();
    copiedOwner_.clear();
    loopDepth_ = 0;
    frames_.clear();
    frames_.emplace_back();
    frames_.back().result = sig.result;
    frames_.back().function = sig.source();
    // `drop` itself takes its argument apart rather than dropping it.
    struct DropScope {
      Type &t;
      Type saved;
      ~DropScope() { t = saved; }
    } dropScope{dropping_, dropping_};
    // An instance of a generic drop, `drop<u16>`, is a drop too, and so is
    // one from another module, `Pia.Mem.Box.drop<u16>`.
    llvm::StringRef itemName = sig.item ? llvm::StringRef(sig.item->text) : "";
    bool isDrop = itemName == "drop" || itemName.ends_with(".drop");
    dropping_ = isDrop && sig.params.size() == 1 ? sig.params[0].type : Type();
    // `= extern "symbol"`: a C function (#55).
    std::string foreign;
    bool isExtern = externSymbol(bodyNode, foreign);
    // It keeps the visibility of any function: a module's foreign rows,
    // such as Pia.Sys.Posix's, are called through its interface, so
    // importers must link to them (ADR 0057).
    if (isExtern) {
      fn->setAttr("pia.extern", b_.getStringAttr(foreign));
    }
    // A function reference C gives Pia is trusted to meet its arrow, and
    // one Pia gives C is trusted to be called only as its arrow requires
    // (ADR 0071, step 3); the trust report lists each.
    {
      bool fromC = abiC_.count(sig.name) && exports_.count(sig.name);
      llvm::SmallVector<mlir::Attribute> trusted;
      auto say = [&](const std::string &what) {
        trusted.push_back(b_.getStringAttr(what));
      };
      for (const sema::Param &p : sig.params) {
        if (!holdsReference(p.type))
          continue;
        if (isExtern)
          say("that C calls the function reference passed as '" + p.name +
              "' to '" + sig.name + "' only as " + typeName(p.type) +
              " requires");
        else if (fromC)
          say("that the function reference C passes as '" + p.name + "' to '" +
              sig.name + "' meets " + typeName(p.type));
      }
      if (isExtern && sig.result && holdsReference(sig.result))
        say("that the function reference '" + sig.name + "' returns meets " +
            typeName(sig.result));
      if (!trusted.empty())
        fn->setAttr("pia.trusted_references", b_.getArrayAttr(trusted));
    }
    // The buffer it lends is `out`, unwritten: a caller finds every
    // element of it empty (ADR 0048, section 6).
    if (sema::hasModifier(sig.lentModifiers, "out"))
      fn->setAttr("pia.out_result", b_.getUnitAttr());
    // A box's call by name, which the verifier picks where it proves the
    // box's type, and the box_dispatch lint names where it cannot.
    if (sig.item && hasFlag(*sig.item, "box_direct"))
      fn->setAttr("pia.box_direct", b_.getUnitAttr());
    // The lints its return type's `@allow` turns off, for the lints that
    // run after IRGen (box_dispatch).
    if (sig.item && sig.item->kids.size() > 1 &&
        sig.item->kids[1]->kind == NodeKind::RetAnnot &&
        sig.item->kids[1]->kids.size() > 1) {
      llvm::SmallVector<mlir::Attribute> allowed;
      for (const syntax::NodePtr &a : sig.item->kids[1]->kids[1]->kids)
        if (a->text == "allow")
          for (const syntax::NodePtr &k : a->kids)
            allowed.push_back(b_.getStringAttr(k->text));
      if (!allowed.empty())
        fn->setAttr("pia.allow", b_.getArrayAttr(allowed));
    }
    // A `moved` parameter with a `drop` is dropped at the end of the body
    // unless it is consumed first.
    const Node *bodyPtr = &bodyNode;
    // `with_arena n (let (a) => body)` is a `let` of a fresh arena (#70).
    if (usesArenas_ && !isSpec && !ghost_ && !isExtern &&
        mentions(bodyNode, "with_arena") && overloadSet("with_arena").empty()) {
      syntax::NodePtr copy = syntax::clone(bodyNode);
      desugarArenas(copy);
      bodyPtr = keep(std::move(copy));
    }
    if (!isSpec && !ghost_ && !isExtern)
      for (const sema::Param &p : sig.params)
        if (sema::hasModifier(p.modifiers, "moved"))
          if (BindingPtr b = lookup(p.name); b && needsDrop(b)) {
            const Node &d = dropNode(b, p.loc);
            bodyPtr = keep(withCleanup(*bodyPtr, d));
            frames_.back().defers.push_back(&d);
          }
    if (!isSpec) addTails(*bodyPtr);
    if (variadic_ && !isExtern) {
      fail(*variadicNode_, "@variadic is only for a foreign declaration, "
                           "'= extern \"symbol\"'");
      return;
    }
    if (lower_ && !markLowering(*lower_, sig, fn, isExtern))
      return;
    if (collective_ && !markCollective(*collective_, sig, fn, isExtern))
      return;
    // A spec function or lemma may take one too: it only describes, so a
    // collective's contract can say what it computes over its gathered
    // array, such as a sum's exact total (ADR 0086, amended).
    if (hasRange && !collective_ && !isSpec && !isLemma) {
      fail(item, "a range parameter is for a collective, which gets the "
                 "range of the spread that calls it, or for a spec function "
                 "or lemma that describes one (ADR 0086)");
      return;
    }
    if (deref_ && !isExtern) {
      fail(*deref_, "@deref is only for a foreign declaration, "
                    "'= extern \"symbol\"'");
      return;
    }
    if (length_ && !isExtern) {
      fail(*length_, "@length is only for a foreign declaration, "
                     "'= extern \"symbol\"'");
      return;
    }
    // A function with `@owns(buf, owner, b)` checks every access to `buf`
    // as a spread iteration `b` would (ADR 0060).
    if (!owns_.empty() && !footprintScope(item))
      return;
    if (!bindStates(item) || !bindInstances(item, entryInstances))
      return;
    // The launch's own functions move each state with a drop out of its
    // global once, at exit, as `drop s.[0]` (ADR 0033).
    llvm::SaveAndRestore<bool> launch(
        launchItem_, llvm::StringRef(item.flags).starts_with("module_init"));
    BoxOp box = boxOp(item);
    R body = closureUnpacks_.count(sig.name)
                 ? genClosureUnpack(bodyNode, sig, entry)
             : closureStores_.count(sig.name) ? genClosureStore(bodyNode, entry)
             : envReferences_.count(sig.name)
                 ? genEnvReferenceCall(bodyNode, sig, entry)
             : box.kind != BoxOp::None ? genBoxOp(bodyNode, box, sig, entry)
             : isExtern ? genForeign(bodyNode, foreign, sig, entry)
             : isSpec   ? genContractExpr(bodyNode, sig.result, true)
                        : genExpr(*bodyPtr, sig.result);
    spread_.reset();
    if (!body) return;
    if (!isSpec && !ghost_) {
      // A slice of a local array's storage stored in what the caller
      // passed would point into this frame once it returns (#960).
      for (const sema::Param &p : sig.params) {
        if (!sema::hasModifier(p.modifiers, "inout") &&
            !sema::hasModifier(p.modifiers, "out"))
          continue;
        BindingPtr b = lookup(p.name);
        if (!b)
          continue;
        bool state = p.isStatic || (options_.moduleState &&
                                    options_.moduleState->states.count(p.name));
        for (const BindingPtr &l : b->lenders) {
          if (!l->frame || l == b)
            continue;
          if (state) {
            std::string m = "'" + name;
            m.append("' stores in the state '")
                .append(b->name)
                .append("' a value borrowed from '")
                .append(l->name)
                .append("', which ends with '")
                .append(name)
                .append("'; a state holds only loans from 'program', which "
                        "outlives every call (ADR 0120)");
            fail(bodyNode, m);
            return;
          }
          fail(bodyNode, "'" + name + "' stores in '" + b->name +
                             "' a value borrowed from '" + l->name +
                             "', which ends with '" + name + "'; '" + b->name +
                             (p.regions.empty()
                                  ? "' outlives it"
                                  : "' may hold only loans from its region '" +
                                        p.regions[0] + "'"));
          return;
        }
      }
      for (size_t i : threaded(sig)) {
        BindingPtr b = lookup(sig.params[i].name);
        if (!b)
          continue;
        for (const BindingPtr &l : b->lenders) {
          // A field written back into its own record, such as an
          // allocator's heap after an inout call on `m.bytes`, is lent
          // from that record, which it cannot outlive.
          if (l == b)
            continue;
          if (l->region && !l->regionOf.empty() &&
              l->regionOf != sig.params[i].name) {
            fail(bodyNode, "'" + name + "' stores in '" + b->name +
                               "' a value borrowed from what '" + l->regionOf +
                               "' borrows from; give both "
                               "one region, as in '(r : region)', with " +
                               "the region in both their types");
            return;
          }
          if (l->region && l->regionOf.empty() &&
              !llvm::is_contained(sig.params[i].regions, l->name)) {
            fail(bodyNode, "'" + name + "' stores in '" + b->name +
                               "' a value borrowed from the region '" +
                               l->name +
                               "', which its type does not "
                               "mention");
            return;
          }
          if (!l->region && sig.params[i].lender.empty() &&
              !sig.params[i].regions.empty()) {
            fail(bodyNode, "'" + name + "' stores in '" + b->name +
                               "' a value borrowed from '" + l->name +
                               "', which ends with '" + name + "'; '" +
                               b->name +
                               "' may hold only loans from its "
                               "region '" +
                               sig.params[i].regions[0] + "'");
            return;
          }
          if (!l->region && l->name != sig.params[i].lender) {
            fail(bodyNode, "'" + name + "' stores a value borrowed from '" +
                               l->name + "' in '" + b->name +
                               "'; say so "
                               "in its parameter, as in '(" +
                               b->name + " : borrowed(" + l->name + ")" +
                               withoutBorrowed(sig.params[i].modifiers) + " " +
                               typeName(b->type) + ")'");
            return;
          }
        }
      }
      for (const BindingPtr &l : lendersOf(*bodyPtr)) {
        if (l->region && !l->regionOf.empty()) {
          fail(bodyNode, "'" + name + "' returns a value borrowed from what '" +
                             l->regionOf + "' borrows from; give '" +
                             l->regionOf + "' a region, as in '(r : region)' "
                             "and a type that mentions it, and say so in the "
                             "result type, as in ': borrowed(r) " +
                             typeName(body->type) + "'");
          return;
        }
        // `: borrowed(m) [v]` of a view into `m`'s buffers from the region
        // `r`: the loan is narrowed to `m`, which lives within `r`, so a
        // call that may move `m`'s buffers ends it.
        if (l->region && l->regionOf.empty() && !sig.resultLender.empty() &&
            llvm::any_of(sig.params, [&](const sema::Param &p) {
              return p.name == sig.resultLender &&
                     llvm::is_contained(p.regions, l->name);
            }))
          continue;
        if (l->region && !llvm::is_contained(sig.resultRegions, l->name)) {
          fail(bodyNode, "'" + name + "' returns a value borrowed from the "
                             "region '" + l->name + "'; say so in its result "
                             "type, as in ': borrowed(" + l->name + ") " +
                             typeName(body->type) + "'");
          return;
        }
        if (!l->region && l->name != sig.resultLender) {
          fail(bodyNode, "'" + name + "' returns a value borrowed from '" +
                             l->name + "'; say so in its result type, as in "
                             "': borrowed(" + l->name + ") " +
                             typeName(body->type) + "'");
          return;
        }
      }
    }
    if (!isSpec && !ghost_) {
      bool owned = true;
      for (const sema::Param &p : sig.params) {
        BindingPtr b = lookup(p.name);
        if (!b) continue;
        if (sema::hasModifier(p.modifiers, "moved")) {
          owned &= consumed(b, p.loc);
        } else if (auto m = moved_.find(b); m != moved_.end()) {
          diags_.error(m->second.at,
                       "'" + p.name + "' is borrowed by this function, so it "
                       "cannot be consumed here; take it as 'moved'");
          owned = false;
        } else if (!sema::hasModifier(p.modifiers, "inout"))
          for (auto it = parts_.lower_bound({b.get(), ""});
               it != parts_.end() && it->first.first == b.get(); ++it)
            if (auto m = moved_.find(it->second); m != moved_.end()) {
              // The caller still owns the field, so a move out of it
              // would leave it in both (#1225).
              diags_.error(m->second.at,
                           "'" + it->second->name + "' is " + m->second.what +
                               ", but '" + p.name +
                               "' is borrowed by this function, which "
                               "leaves the field in both; borrow '" +
                               it->second->name + "', or take '" + p.name +
                               "' as 'moved'");
              owned = false;
              break;
            }
        if (sema::hasModifier(p.modifiers, "inout"))
          for (auto it = parts_.lower_bound({b.get(), ""});
               it != parts_.end() && it->first.first == b.get(); ++it)
            if (auto m = moved_.find(it->second); m != moved_.end()) {
              diags_.error(m->second.at,
                           "'" + it->second->name + "' is taken out of '" +
                               p.name + "', which is 'inout', so '" + p.name +
                               "' must be assigned whole before every exit");
              owned = false;
              break;
            }
      }
      // An owning element read as a value out of a buffer this function
      // cannot write would leave the box in both places.
      for (const auto &[node, at] : copiedOut_) {
        diags_.error(at, "this moves an element that owns its slices out "
                         "of a buffer that cannot be written, which would "
                         "leave it in both; borrow it, as in a field read, "
                         "or take the buffer as 'inout'");
        owned = false;
      }
      // A @linear element, or one with a drop, read as a value out of a
      // buffer this function cannot write would stay in its slot as well:
      // two reads, two consumers (#1210).
      for (const auto &[node, what] : copiedOwner_) {
        diags_.error(what.first,
                     "this moves an element of the type " +
                         typeName(what.second) +
                         ", which is @linear or has a 'drop', out of a "
                         "buffer that cannot be written, which would leave "
                         "it in both; borrow it, as in a field read or a "
                         "'borrowed' argument, or take the buffer as "
                         "'inout'");
        owned = false;
      }
      if (!owned) return;
    }
    Type result = sig.result;
    if (!result) {
      result = body->type;
      sig.result = result;
      fn.setType(b_.getFunctionType(argTypes, resultTypes(result)));
    }
    if (isSpec && isUnit(result)) {
      fail(item, "a spec function must return a value");
      return;
    }
    if (isLemma && !isUnit(result)) {
      fail(item, "a lemma returns unit: what it proves goes in 'ensures'");
      return;
    }
    llvm::SmallVector<Value> rets;
    if (!isUnit(result)) {
      if (isUnit(body->type)) {
        fail(bodyNode, "'" + name + "' returns " + typeName(result) +
                           ", but its body has type unit");
        return;
      }
      R v = coerce(*body, result, bodyNode);
      if (!v) return;
      rets.push_back(v->value);
    } else if (!isUnit(body->type)) {
      fail(bodyNode, "'" + name + "' returns unit, but its body has type " +
                         typeName(body->type));
      return;
    }

    bool hasResult = !rets.empty();
    // A threaded parameter's final value goes back to the caller.
    for (size_t i : threaded(sig))
      rets.push_back(lookup(sig.params[i].name)->value);
    pushScope();
    if (hasResult) bind("result", rets[0], result, false);
    // So does a result: the function proves its fields' refinements.
    if (hasResult && !refine(rets[0], result, true)) return;
    // And so does each out or inout parameter it hands back, or a body
    // could break a record's invariant through one (ADR 0074, step 1).
    {
      size_t k = hasResult ? 1 : 0;
      for (size_t i : threaded(sig))
        if (!refine(rets[k++], sig.params[i].type, true))
          return;
    }
    // And full again when it returns.
    for (size_t i : heldStates(sig))
      create<contract::EnsuresOp>(
          loc(item), stateHeld(item, fn.getBody().front().getArgument(i)));
    for (const syntax::NodePtr &c : contracts.kids) {
      if (c->kind != NodeKind::Ensures) continue;
      R p = genPredicate(*c->kids[0]);
      if (!p) return;
      create<contract::EnsuresOp>(loc(*c), p->value);
    }
    // A bound with `old` is read here, where the parameters hold their
    // final values, as an ensures is.
    for (Counter &k : costs_)
      if (k.atExit) {
        R e = genBound(*k.clause->kids[0]);
        if (!e)
          return;
        k.bound = e->value;
      }
    popScope();
    for (const Counter &k : costs_)
      genCostGoal(k);
    create<mlir::func::ReturnOp>(l, rets);
  }

  // --- cost bounds (ADR 0062) -------------------------------------------

  // What `spent c` counts in: a usize, not an `int`. Z3 relates an `int`
  // to a loop's machine integers through bv2int, which times out even on
  // `spent = int i` (docs/verifier.md, "Cost bounds").
  Type counterType() { return types_.usize(); }

  Value counterConst(Location l, uint64_t v) {
    return create<ConstantOp>(
        l, counterType(),
        b_.getIntegerAttr(b_.getIntegerType(kWidth), llvm::APInt(kWidth, v)));
  }

  // An op IRGen makes in `wrap` mode, so that it raises no goal, where
  // other facts or goals keep it from wrapping, such as `hi - lo` under
  // `lo <= hi`. The verifier reads it exactly, which those facts make the
  // same value and which is cheaper than reducing it (#1235).
  Value exactWrap(mlir::Operation *op) {
    op->setAttr("pia.exact", b_.getUnitAttr());
    return op->getResult(0);
  }

  // `spent + k`, saturating at 2^64 - 1, which no run reaches: a bound
  // below that is exact, and the add raises no goal.
  Value addCost(Location l, Value spent, Value k) {
    return create<AddOp>(l, counterType(), spent, k,
                         OverflowModeAttr::get(&ctx_, OverflowMode::saturate));
  }

  static const Node *costClause(const sema::FuncSig &sig,
                                llvm::StringRef counter) {
    const Node *item = sig.item;
    if (!item || item->kids.size() < 3 ||
        item->kids[2]->kind != NodeKind::Contracts)
      return nullptr;
    for (const syntax::NodePtr &c : item->kids[2]->kids)
      if (c->kind == NodeKind::Costs && c->text == counter)
        return c.get();
    return nullptr;
  }

  static bool hasMeasure(const sema::FuncSig &sig) {
    const Node *item = sig.item;
    if (!item || item->kids.size() < 3)
      return false;
    for (const syntax::NodePtr &c : item->kids[2]->kids)
      if (c->kind == NodeKind::Decreases)
        return true;
    return false;
  }

  // A cost bound: a machine integer, converted to the counter's type, or
  // an `int`. Its arithmetic happens at its own types, as in any contract,
  // so `n * m` on u16 values keeps the encoding at 68 bits.
  R genBound(const Node &e) {
    R v = genContractExpr(e, isLiteral(e) ? counterType() : Type());
    if (!v)
      return v;
    if (mlir::isa<UnboundedIntType>(v->type))
      return v;
    if (!mlir::isa<IntType>(v->type))
      return fail(e, "a cost bound is an integer, found " + typeName(v->type));
    return coerce(*v, counterType(), e);
  }

  // `costs c <= e`: a counter, its bound at entry and `spent c`, 0 here.
  bool genCostClauses(const Node &contracts, bool ghost) {
    for (const syntax::NodePtr &c : contracts.kids) {
      if (c->kind != NodeKind::Costs)
        continue;
      if (ghost) {
        fail(*c, "a spec function or a lemma never runs, so it has no "
                 "cost; a cost clause belongs on code");
        return false;
      }
      if (!isCounter(c->text)) {
        fail(*c, "'" + c->text +
                     "' is not a counter: a cost clause counts "
                     "'iterations', 'calls', or the calls of a function of "
                     "this module, a function parameter or a concept's "
                     "requirement (ADR 0062)");
        return false;
      }
      for (const Counter &k : costs_)
        if (k.name == c->text) {
          fail(*c, "a second cost clause on " + c->text +
                       "; a function has one bound per counter");
          return false;
        }
      // Without `old`, the bound is read at entry, so a body that writes
      // a parameter cannot move it. With `old`, it is read at the return.
      bool atExit = mentions(*c->kids[0], "old");
      if (atExit && !oldReadsNoBuffer(*c->kids[0])) {
        fail(*c->kids[0], "a cost bound reads 'old' of a buffer's element; "
                          "a caller adds the bound after the call, when the "
                          "buffer holds its new elements, so bound by "
                          "lengths and fields instead");
        return false;
      }
      Value bound;
      if (!atExit) {
        R e = genBound(*c->kids[0]);
        if (!e)
          return false;
        bound = e->value;
      }
      Location l = loc(*c);
      auto spent = std::make_shared<Binding>();
      spent->name = "spent " + c->text;
      spent->value = counterConst(l, 0);
      spent->type = counterType();
      spent->isMutable = true;
      costs_.push_back(
          {c->text, c.get(), bound, spent, isParamCounter(c->text), atExit});
      b_.getBlock()->getParentOp()->setAttr("pia.costs", b_.getUnitAttr());
    }
    return true;
  }

  static bool isEventCounter(llvm::StringRef counter) {
    return counter == "iterations" || counter == "calls";
  }

  bool isCounter(const std::string &name) {
    return isEventCounter(name) || isCountedFunction(name) ||
           isParamCounter(name);
  }

  // Whether `name` is a function of this module that code calls, or a
  // requirement of a concept the function being made constrains its types
  // by, whose calls a cost clause can count (ADR 0062, section 2). In an
  // instance, the requirement is the function `name` calls resolve to,
  // which may be another module's, as Pia.Core.Order's `less` at i32.
  bool isCountedFunction(const std::string &name) {
    auto code = [&](const Node *item) {
      return item && !hasFlag(*item, "spec") && !hasFlag(*item, "lemma");
    };
    for (const auto &[symbol, sig] : sigs_)
      if (sig.item && sig.item->text == name && code(sig.item))
        return true;
    for (const sema::FuncSig &r : promisedSigs_)
      if (r.item && r.item->text == name && code(r.item))
        return true;
    auto made = sigs_.find(costSymbol_);
    if (made == sigs_.end() || made->second.typeArgs.empty())
      return false;
    for (const sema::FuncSig *f : overloadSet(name))
      if (code(f->item))
        return true;
    return false;
  }

  // Whether `name` is a parameter of the function being made that is a
  // function and stays a value in its body: a function object, applied
  // through its `apply`, or the stand-in `p#type` of a higher-order
  // function's proof (ADR 0062, section 2). A parameter given a lambda or a
  // named function is renamed to it, and counts as that function.
  bool isParamCounter(const std::string &name) {
    BindingPtr b = lookup(name);
    if (!b || !b->isParam)
      return false;
    auto it = sigs_.find(costSymbol_);
    if (it == sigs_.end() || !it->second.item)
      return false;
    for (const NodePtr &q : it->second.item->kids[0]->kids) {
      if (q->kind != NodeKind::Param || q->text != name)
        continue;
      if (sema::isFunctionParam(*q))
        return true;
      const Node *annot = q->kids.empty() ? nullptr : q->kids[0].get();
      if (annot && annot->kind == NodeKind::Annot && annot->kids.size() > 1 &&
          annot->kids[1]->kind == NodeKind::TypeName &&
          (llvm::StringRef(annot->kids[1]->text).ends_with("#type") ||
           llvm::is_contained(it->second.typeParams, annot->kids[1]->text)))
        return true;
    }
    for (const sema::FuncSig *s : overloadSet("apply"))
      if (!s->params.empty() && s->params[0].type == b->type)
        return true;
    return false;
  }

  // Whether a call applies a function value: `apply`, the wrapper with an
  // arrow's contract, or a closure's `apply`.
  static bool isApplication(const sema::FuncSig &sig) {
    llvm::StringRef n(sig.name);
    return (sig.item && sig.item->text == "apply") || n.starts_with("apply@") ||
           n.starts_with("apply[");
  }

  // Whether `v` may hold the parameter `p`: `p` itself, or a value made
  // from it, such as a closure that captured it. A value carried around a
  // loop may hold it when it could, by its type.
  static bool mayHold(Value v, Value p, unsigned depth = 0) {
    if (v == p)
      return true;
    if (depth > 16)
      return true;
    if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
      if (arg.getOwner()->isEntryBlock() &&
          mlir::isa<mlir::func::FuncOp>(arg.getOwner()->getParentOp()))
        return false;
      return v.getType() == p.getType() || mlir::isa<RecordType>(v.getType());
    }
    mlir::Operation *op = v.getDefiningOp();
    if (!op)
      return false;
    if (op->getNumRegions() > 0)
      return v.getType() == p.getType() || mlir::isa<RecordType>(v.getType());
    for (Value o : op->getOperands())
      if (mayHold(o, p, depth + 1))
        return true;
    return false;
  }

  // Whether a call of `sig` is itself an event on `counter`: every call of
  // code is one on `calls`, and a call of `f` one on `f`.
  static bool isEvent(const sema::FuncSig &sig, const std::string &counter) {
    if (counter == "calls")
      return true;
    return !isEventCounter(counter) && sig.item && sig.item->text == counter;
  }

  // Whether running `r` may call the function `counter`: a call of it, a
  // call of a function that may, or a call through a reference, which may
  // be to anything. A callee that cannot spends nothing on it, loops and
  // recursion included.
  bool mayReach(mlir::Region &r, const std::string &counter,
                std::set<std::string> &seen) {
    bool found = false;
    r.walk([&](mlir::Operation *op) {
      if (found)
        return mlir::WalkResult::interrupt();
      if (mlir::isa<mlir::func::CallIndirectOp>(op)) {
        found = true;
        return mlir::WalkResult::interrupt();
      }
      auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
      if (!call || call->hasAttr("pia.in_contract"))
        return mlir::WalkResult::advance();
      std::string g = call.getCallee().str();
      if (g == counter || sourceName(g) == counter ||
          mayReach(g, counter, seen)) {
        found = true;
        return mlir::WalkResult::interrupt();
      }
      return mlir::WalkResult::advance();
    });
    return found;
  }

  bool mayReach(const std::string &symbol, const std::string &counter,
                std::set<std::string> &seen) {
    if (!seen.insert(symbol).second)
      return false;
    auto f = module_.lookupSymbol<mlir::func::FuncOp>(symbol);
    // A function of another module or of C cannot call one of this
    // module's by name; one it was given is a reference, called here.
    if (!f || f.isExternal() || f->hasAttr("pia.extern") ||
        f->hasAttr(PiaDialect::getImportAttrName()))
      return false;
    return mayReach(f.getBody(), counter, seen);
  }

  // At the return: what the body spent is within the bound, a contract
  // goal at the clause.
  void genCostGoal(const Counter &k) {
    Location l = loc(*k.clause);
    Value goal;
    if (mlir::isa<UnboundedIntType>(k.bound.getType())) {
      Value spent =
          create<ExactConvertOp>(l, k.bound.getType(), k.spent->value);
      goal = create<ExactCmpOp>(l, b_.getI1Type(),
                                CmpPredicateAttr::get(&ctx_, CmpPredicate::le),
                                spent, k.bound);
    } else {
      goal = cmp(l, CmpPredicate::le, k.spent->value, k.bound);
    }
    auto o = create<contract::ObligationOp>(
        l, contract::ObligationKind::ensures, goal);
    o->setAttr("pia.claim", b_.getStringAttr("the cost on " + k.name +
                                             " is within its bound"));
  }

  // Each iteration of a loop counts one on `iterations`.
  void countIteration(Location l) {
    for (Counter &k : costs_)
      if (k.name == "iterations")
        k.spent->value = addCost(l, k.spent->value, counterConst(l, 1));
  }

  // A call of code counts one on `calls`, and adds the callee's own bound
  // on each counter, at the call's arguments. A callee without a clause
  // gets its bound inferred once every function is made (resolveCosts).
  bool countCall(const Node &n, const sema::FuncSig &sig,
                 llvm::ArrayRef<Value> operands, mlir::Operation *call) {
    if (sig.item && (hasFlag(*sig.item, "spec") || hasFlag(*sig.item, "lemma")))
      return true;
    Location l = loc(n);
    for (Counter &k : costs_) {
      Value part;
      if (k.param) {
        // An application of the parameter is one event. A call it is
        // passed to applies it at most as often as the callee calls
        // `apply` at all, which a higher-order callee's clause on its own
        // parameter bounds once it is given an object.
        BindingPtr b = lookup(k.name);
        if (!b)
          continue;
        if (isApplication(sig) && !operands.empty() &&
            operands[0] == b->value) {
          k.spent->value = addCost(l, k.spent->value, counterConst(l, 1));
          continue;
        }
        if (llvm::none_of(operands,
                          [&](Value o) { return mayHold(o, b->value); }))
          continue;
        const Node *clause = costClause(sig, "apply");
        if (!clause) {
          std::string callee =
              llvm::StringRef(sig.source()).split('[').first.str();
          fail(n, "'" + k.name + "' is passed to '" + callee +
                      "', which may call it, so '" + callee +
                      "' needs a bound on the calls of its function "
                      "parameter, as in 'costs p <= ...' (ADR 0062)");
          return false;
        }
        std::optional<Value> v = boundAt(n, *clause, sig, operands, call);
        if (!v)
          return false;
        k.spent->value = addCost(l, k.spent->value, *v);
        continue;
      }
      if (const Node *clause = costClause(sig, k.name)) {
        // A recursive call is bounded by the function's own clause, which
        // holds by induction on its measure (ADR 0062, section 4).
        if (sig.name == costSymbol_ && !hasMeasure(sig)) {
          fail(n, "'" + sig.source() +
                      "' calls itself and has a cost "
                      "clause, so it needs a 'decreases' measure (ADR 0062)");
          return false;
        }
        std::optional<Value> v = boundAt(n, *clause, sig, operands, call);
        if (!v)
          return false;
        part = *v;
      } else {
        // Known only once every function is made: a constant that
        // resolveCosts fills in.
        part = counterConst(l, 0);
        mlir::Operation *c = part.getDefiningOp();
        c->setAttr("pia.cost_of", b_.getStringAttr(sig.name));
        c->setAttr("pia.cost_counter", b_.getStringAttr(k.name));
        c->setAttr("pia.cost_caller", b_.getStringAttr(costSymbol_));
        costSites_[c] = n.loc;
      }
      // The proof that a function honours a requirement's bound calls it
      // once, and that call is the requirement's, not an event of its own.
      if (isEvent(sig, k.name) &&
          !llvm::StringRef(costSymbol_).ends_with(".contract"))
        part = addCost(l, part, counterConst(l, 1));
      k.spent->value = addCost(l, k.spent->value, part);
    }
    return true;
  }

  std::string sourceName(const std::string &symbol) {
    auto it = sigs_.find(symbol);
    return it != sigs_.end() && it->second.item ? it->second.source() : symbol;
  }

  // The callee's bound, with its parameters bound to the call's arguments.
  // A bound with `old` reads an inout or out parameter's new value, which
  // the call hands back, and `old` its argument (ADR 0062, step 4).
  // The callee proved its bound over the state it was called in, and a
  // buffer it writes in place holds its new elements after the call, so
  // the bound is read before the call (#1236), unless it names a threaded
  // parameter's final value, which only the call gives. Then it is read
  // after, and each `old` in it before.
  std::optional<Value> boundAt(const Node &n, const Node &clause,
                               const sema::FuncSig &sig,
                               llvm::ArrayRef<Value> operands,
                               mlir::Operation *call) {
    std::vector<size_t> through = threaded(sig);
    bool atExit = llvm::any_of(through, [&](size_t i) {
      return mentionsOutsideOld(*clause.kids[0], sig.params[i].name);
    });
    mlir::OpBuilder::InsertionGuard atCall(b_);
    if (!atExit)
      b_.setInsertionPoint(call);
    mlir::Operation *savedCall =
        std::exchange(boundCall_, atExit ? call : nullptr);
    std::vector<Value> after = threadedResults_;
    auto savedScopes = std::move(scopes_);
    scopes_.clear();
    pushScope();
    for (size_t i = 0; i < sig.params.size() && i < operands.size(); ++i) {
      BindingPtr b =
          bind(sig.params[i].name, operands[i], sig.params[i].type, false);
      if (!atExit)
        continue;
      auto k = llvm::find(through, i);
      if (k == through.end() || size_t(k - through.begin()) >= after.size())
        continue;
      b->isParam = true;
      b->entry = operands[i];
      b->value = after[k - through.begin()];
    }
    std::vector<std::map<std::string, Type>> savedTypes =
        types_.replaceTypeScopes({});
    if (!sig.typeArgs.empty())
      types_.pushTypeScope(sig.typeArgs);
    // The bound names what the callee's module sees, as its body does
    // (genFunction): its own functions, and at an instance, the functions
    // of the records' modules that meet its requirements, such as a
    // concept's `closing` met by Pia.Mem.Heap.closing in an importer that
    // names it only qualified.
    AdlScope adl(adlModule_, sig.item ? fromModule(*sig.item) : "");
    std::vector<Type> typeArgs;
    typeArgs.reserve(sig.typeArgs.size());
    for (const auto &[name, t] : sig.typeArgs)
      typeArgs.push_back(t);
    std::vector<std::string> outerModules =
        std::exchange(argModules_, recordModules(typeArgs));
    const Node *savedCallee = calleeBound_;
    calleeBound_ = clause.kids[0].get();
    R v = genBound(*clause.kids[0]);
    calleeBound_ = savedCallee;
    boundCall_ = savedCall;
    argModules_ = std::move(outerModules);
    types_.replaceTypeScopes(std::move(savedTypes));
    scopes_ = std::move(savedScopes);
    if (!v)
      return std::nullopt;
    if (mlir::isa<UnboundedIntType>(v->type)) {
      fail(n, "the bound of '" + sig.source() + "' on " + clause.text +
                  " is an int, which a caller cannot add up yet; write it "
                  "with machine integers");
      return std::nullopt;
    }
    markCostBound(v->value);
    return v->value;
  }

  // Marks every call the callee's bound is read through: it reads the
  // callee's contract, not the caller's body, so a generic proof and its
  // instance may read it through different calls, such as the abstract
  // requirement's `weight` and a concrete `same` with a constant bound,
  // which the concept's use check already proved within it (#1246).
  static void markCostBound(Value v) {
    llvm::SmallVector<mlir::Operation *> work;
    llvm::SmallPtrSet<mlir::Operation *, 16> seen;
    if (mlir::Operation *d = v.getDefiningOp())
      work.push_back(d);
    while (!work.empty()) {
      mlir::Operation *op = work.pop_back_val();
      if (!seen.insert(op).second)
        continue;
      // The call's arguments are the caller's own values, made by its body.
      if (!op->hasAttr("pia.in_contract") && mlir::isa<mlir::func::CallOp>(op))
        continue;
      if (mlir::isa<mlir::func::CallOp>(op))
        op->setAttr("pia.cost_bound", mlir::UnitAttr::get(op->getContext()));
      for (Value o : op->getOperands())
        if (mlir::Operation *d = o.getDefiningOp())
          work.push_back(d);
    }
  }

  // The constant bound of a callee without a clause, from its body: what
  // its calls add, the most of either branch at each `if`. A loop, or
  // recursion, has no constant bound; `why` then says what is in the way.
  std::optional<uint64_t> inferredCost(const std::string &symbol,
                                       const std::string &counter,
                                       std::set<std::string> &visiting,
                                       std::string &why) {
    auto f = module_.lookupSymbol<mlir::func::FuncOp>(symbol);
    if (!f) {
      why = "has no body here";
      return std::nullopt;
    }
    // A C function has no loop of Pia's: its call is the event.
    if (f->hasAttr("pia.extern"))
      return 0;
    // A callee that cannot call the counted function spends nothing on it,
    // whatever loops or recursion it has.
    if (!isEventCounter(counter)) {
      std::set<std::string> seen;
      if (!mayReach(symbol, counter, seen))
        return 0;
    }
    if (f->hasAttr(PiaDialect::getImportAttrName()) || f.isExternal()) {
      why = "is defined in another module";
      return std::nullopt;
    }
    if (!visiting.insert(symbol).second) {
      why = "is recursive";
      return std::nullopt;
    }
    std::optional<uint64_t> c = regionCost(f.getBody(), counter, visiting, why);
    visiting.erase(symbol);
    return c;
  }

  static uint64_t satAdd(uint64_t a, uint64_t b) {
    return a > UINT64_MAX - b ? UINT64_MAX : a + b;
  }

  std::optional<uint64_t> regionCost(mlir::Region &r,
                                     const std::string &counter,
                                     std::set<std::string> &visiting,
                                     std::string &why) {
    uint64_t total = 0;
    for (Block &block : r)
      for (mlir::Operation &op : block) {
        if (op.getName().getDialectNamespace() == "pia_contract" ||
            op.hasAttr("pia.in_contract"))
          continue;
        if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(op)) {
          std::set<std::string> seen;
          bool reaches = isEventCounter(counter);
          for (mlir::Region &inner : op.getRegions())
            reaches = reaches || mayReach(inner, counter, seen);
          if (!reaches)
            continue;
          why = "has a loop";
          return std::nullopt;
        }
        if (auto ifOp = mlir::dyn_cast<mlir::scf::IfOp>(op)) {
          auto t = regionCost(ifOp.getThenRegion(), counter, visiting, why);
          if (!t)
            return t;
          auto e = regionCost(ifOp.getElseRegion(), counter, visiting, why);
          if (!e)
            return e;
          total = satAdd(total, std::max(*t, *e));
          continue;
        }
        if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op)) {
          std::string g = call.getCallee().str();
          auto callee = module_.lookupSymbol<mlir::func::FuncOp>(g);
          if (callee && (callee->hasAttr(PiaDialect::getSpecAttrName()) ||
                         callee->hasAttr(PiaDialect::getLemmaAttrName())))
            continue;
          uint64_t part;
          auto sig = sigs_.find(g);
          const Node *clause =
              sig != sigs_.end() ? costClause(sig->second, counter) : nullptr;
          if (clause) {
            const Node &e = *clause->kids[0];
            if (e.kind != NodeKind::IntLit) {
              why = "calls '" + sourceName(g) + "', whose bound on " + counter +
                    " depends on its arguments";
              return std::nullopt;
            }
            part = std::stoull(e.text);
          } else {
            std::string inner;
            auto c = inferredCost(g, counter, visiting, inner);
            if (!c) {
              why = "calls '" + sourceName(g) + "', which " + inner;
              return std::nullopt;
            }
            part = *c;
          }
          if (counter == "calls" || sourceName(g) == counter)
            part = satAdd(part, 1);
          total = satAdd(total, part);
          continue;
        }
        for (mlir::Region &inner : op.getRegions()) {
          auto c = regionCost(inner, counter, visiting, why);
          if (!c)
            return c;
          total = satAdd(total, *c);
        }
      }
    return total;
  }

  // Fills in each inferred bound, or says which callee needs a clause.
  void resolveCosts() {
    std::set<std::tuple<std::string, std::string, std::string>> reported;
    module_.walk([&](ConstantOp c) {
      auto callee = c->getAttrOfType<mlir::StringAttr>("pia.cost_of");
      if (!callee)
        return;
      std::string g = callee.getValue().str();
      auto text = [&](llvm::StringRef name) {
        return c->getAttrOfType<mlir::StringAttr>(name).getValue().str();
      };
      std::string counter = text("pia.cost_counter");
      std::string caller = text("pia.cost_caller");
      c->removeAttr("pia.cost_of");
      c->removeAttr("pia.cost_counter");
      c->removeAttr("pia.cost_caller");
      std::string why;
      std::set<std::string> visiting{caller};
      std::optional<uint64_t> k = inferredCost(g, counter, visiting, why);
      if (k) {
        c.setValueAttr(b_.getIntegerAttr(b_.getIntegerType(kWidth),
                                         llvm::APInt(kWidth, *k)));
        return;
      }
      if (!reported.insert({caller, g, counter}).second)
        return;
      // The proof of a requirement's bound names what states it.
      std::string whose =
          llvm::StringRef(caller).ends_with(".contract")
              ? "the bound its interface or concept states on " + counter
              : "the cost of '" + sourceName(caller) + "' on " + counter;
      diags_.error(costSites_[c.getOperation()],
                   "'" + sourceName(g) + "' has no bound on " + counter +
                       ", so " + whose + " cannot be proved; add 'costs " +
                       counter + " <= ...' to '" + sourceName(g) + "', which " +
                       why);
    });
    costSites_.clear();
  }

  // A function imported from another module's interface (ADR 0039): the
  // interface's `requires`, a result the verifier knows nothing more about,
  // and the interface's `ensures` about it. Callers are checked against
  // that contract, as against any callee's; the function itself is not
  // verified here, since its module proves it meets the interface.
  void genImport(const Node &item, const sema::FuncSig &sig,
                 mlir::func::FuncOp fn) {
    std::string from;
    llvm::SmallVector<llvm::StringRef> words;
    llvm::StringRef(item.flags).split(words, ' ', -1, false);
    bool trusted = false;
    for (llvm::StringRef w : words) {
      if (w.consume_front("from:")) from = w.str();
      // Its interface marks its contract `@trusted` (ADR 0098, section 5).
      trusted |= w == "trusted";
    }
    fn->setAttr(PiaDialect::getImportAttrName(), b_.getStringAttr(from));
    if (trusted)
      fn->setAttr("pia.trusted_contract", b_.getUnitAttr());
    fn.setPrivate();
    const Node &contracts = *item.kids[2];
    for (const syntax::NodePtr &c : contracts.kids) {
      if (c->kind != NodeKind::Requires) continue;
      R p = genPredicate(*c->kids[0]);
      if (!p) return;
      create<contract::RequiresOp>(loc(*c), p->value);
    }
    llvm::SmallVector<Value> rets;
    pushScope();
    if (sig.result && !isUnit(sig.result)) {
      Value r = create<ArbitraryOp>(loc(item), sig.result).getResult();
      rets.push_back(r);
      bind("result", r, sig.result, false);
    }
    // A threaded parameter's final value is unknown but for the `ensures`.
    for (size_t i : threaded(sig)) {
      Value v = create<ArbitraryOp>(loc(item), sig.params[i].type).getResult();
      rets.push_back(v);
      if (BindingPtr b = lookup(sig.params[i].name)) b->value = v;
    }
    for (const syntax::NodePtr &c : contracts.kids) {
      if (c->kind != NodeKind::Ensures) continue;
      R p = genPredicate(*c->kids[0]);
      if (!p) return;
      create<contract::EnsuresOp>(loc(*c), p->value);
    }
    popScope();
    create<mlir::func::ReturnOp>(loc(item), rets);
  }

  // `{ p : real where 0.0 <= p }`: a `requires` (or, for a result, an
  // `ensures`) per refined field of `v`'s record type, and of the records
  // in its fields, with the field's name standing for the field.
  bool refined(Type t) {
    auto rec = mlir::dyn_cast<RecordType>(t);
    if (!rec) return false;
    if (types_.refinements(rec.getName().str())) return true;
    for (Type ft : rec.getFieldTypes())
      if (refined(ft)) return true;
    return false;
  }

  // A shape's extents as a constant `[usize; r]` (ADR 0074), so `len s`
  // is its rank and `s.[i]` an extent.
  std::pair<Value, Type> shapeConstant(Location l,
                                       llvm::ArrayRef<llvm::APInt> extents) {
    Type t = ArrayType::get(&ctx_, extents.size(), types_.usize());
    llvm::SmallVector<mlir::Attribute> values;
    for (const llvm::APInt &e : extents)
      values.push_back(
          b_.getIntegerAttr(b_.getIntegerType(kWidth), e.sextOrTrunc(kWidth)));
    Value c =
        create<ConstArrayOp>(l, t, b_.getArrayAttr(values), mlir::StringAttr());
    return {c, t};
  }

  bool refine(Value v, Type t, bool ensures) {
    if (!refined(t)) return true;
    auto rec = mlir::cast<RecordType>(t);
    for (auto [name, ft] : llvm::zip(rec.getFieldNames(), rec.getFieldTypes()))
      if (mlir::isa<RecordType>(ft)) {
        Value f = create<FieldOp>(b_.getUnknownLoc(), ft, v, name);
        if (!refine(f, ft, ensures)) return false;
      }
    const auto *refs = types_.refinements(rec.getName().str());
    if (!refs) return true;
    for (const auto &[field, pred] : *refs) {
      Location l = loc(*pred);
      scopes_.emplace_back();
      // A field's refinement sees that field; the record's invariant (an
      // empty name, ADR 0074) sees them all.
      auto bindField = [&](llvm::StringRef name, Type ft) {
        Value f = create<FieldOp>(l, ft, v, b_.getStringAttr(name));
        auto binding = std::make_shared<Binding>();
        binding->name = name.str();
        binding->value = f;
        binding->type = ft;
        scopes_.back()[name.str()] = std::move(binding);
      };
      // An instance's value parameters are its constants: `n` in
      // `vec<u8, 4>`'s invariant is 4 (ADR 0074).
      if (const auto *values = types_.valueArgs(rec.getName().str()))
        for (const auto &[name, arg] : *values) {
          auto binding = std::make_shared<Binding>();
          binding->name = name;
          if (arg.isShape) {
            auto [value, type] = shapeConstant(l, arg.shape);
            binding->value = value;
            binding->type = type;
          } else {
            binding->value = create<ConstantOp>(
                l, arg.type,
                b_.getIntegerAttr(b_.getIntegerType(kWidth), arg.value));
            binding->type = arg.type;
          }
          scopes_.back()[name] = std::move(binding);
        }
      if (field.empty()) {
        for (auto [n, ft] : llvm::zip(rec.getFieldNames(), rec.getFieldTypes()))
          bindField(n.getValue(), ft);
      } else {
        auto index = rec.fieldIndex(field);
        if (!index) {
          scopes_.pop_back();
          continue;
        }
        bindField(field, rec.getFieldTypes()[*index]);
      }
      R p = genPredicate(*pred);
      scopes_.pop_back();
      if (!p) return false;
      if (ensures)
        create<contract::EnsuresOp>(l, p->value);
      else
        create<contract::RequiresOp>(l, p->value);
    }
    return true;
  }

  // An axiom (ADR 0036): its preconditions and postconditions, and its
  // triggers, with no body. The verifier quantifies them over the
  // parameters; nothing proves them, since without a model they are
  // trusted.
  void genAxiom(const Node &item, const sema::FuncSig &sig) {
    const Node &contracts = *item.kids[2];
    bool ensures = false;
    for (const syntax::NodePtr &c : contracts.kids) {
      if (c->kind == NodeKind::Requires || c->kind == NodeKind::Ensures) {
        R p = genPredicate(*c->kids[0]);
        if (!p) return;
        if (c->kind == NodeKind::Requires)
          create<contract::RequiresOp>(loc(*c), p->value);
        else
          create<contract::EnsuresOp>(loc(*c), p->value);
        ensures |= c->kind == NodeKind::Ensures;
      } else {
        fail(*c, "an axiom has only 'requires' and 'ensures'");
        return;
      }
    }
    if (!ensures) {
      fail(item, "the axiom '" + sig.name + "' states nothing: give it an "
                 "'ensures'");
      return;
    }
    if (sig.result && !isUnit(sig.result)) {
      fail(item, "an axiom has no result: what it states goes in 'ensures'");
      return;
    }
    for (const Node *t : triggers_) {
      llvm::SmallVector<Value> terms;
      for (const syntax::NodePtr &k : t->kids) {
        R v = genContractExpr(*k, Type());
        if (!v) return;
        terms.push_back(v->value);
      }
      create<contract::TriggerOp>(loc(*t), terms);
    }
    create<mlir::func::ReturnOp>(loc(item), mlir::ValueRange{});
  }

  // A lemma proved in Lean (ADR 0061): its preconditions and
  // postconditions, with no body, like an axiom's. Its proof is the Lean
  // theorem its receipt names, for the statement `piac --emit-lean` wrote.
  void genLeanLemma(const Node &item, const sema::FuncSig &sig) {
    if (sig.result && !isUnit(sig.result)) {
      fail(item, "a lemma returns unit: what it proves goes in 'ensures'");
      return;
    }
    for (const syntax::NodePtr &c : item.kids[2]->kids) {
      if (c->kind != NodeKind::Requires && c->kind != NodeKind::Ensures) {
        fail(*c, "a lemma proved in Lean states only 'requires' and "
                 "'ensures'");
        return;
      }
      R p = genPredicate(*c->kids[0]);
      if (!p)
        return;
      if (c->kind == NodeKind::Requires)
        create<contract::RequiresOp>(loc(*c), p->value);
      else
        create<contract::EnsuresOp>(loc(*c), p->value);
    }
    create<mlir::func::ReturnOp>(loc(item), mlir::ValueRange{});
  }

  static bool hasFlag(const Node &item, llvm::StringRef flag) {
    llvm::SmallVector<llvm::StringRef> words;
    llvm::StringRef(item.flags).split(words, ' ', -1, false);
    return llvm::is_contained(words, flag);
  }

  syntax::SourceLoc sourceLoc(Location l) {
    syntax::SourceLoc at;
    if (auto f = mlir::dyn_cast<mlir::FileLineColLoc>(l)) {
      at.line = f.getLine();
      at.column = f.getColumn();
    } else if (auto n = mlir::dyn_cast<mlir::NameLoc>(l)) {
      return sourceLoc(n.getChildLoc());
    } else if (auto f = mlir::dyn_cast<mlir::FusedLoc>(l);
               f && !f.getLocations().empty()) {
      return sourceLoc(f.getLocations().front());
    }
    return at;
  }

  // A spec function is pure and total, so the verifier can give its
  // definition to the solver: no loops, no writes, no `abort`, and calls
  // only to other spec functions. A recursive one needs a `decreases`
  // measure, and spec functions cannot be mutually recursive yet. Lemmas
  // are erased from code, so code cannot use what they compute.
  // An ordinary function whose body is a definition, as a spec function's
  // is: scalar parameters and result, and no loop, call, buffer, write or
  // `abort`, so it always returns exactly what its body computes. A spec
  // function may call one, such as a concept's `less` for u8, and the
  // verifier unfolds it there (docs/verifier.md).
  // A record of scalars counts as scalars: the verifier splits it into
  // its fields, as for a lambda's closure (ADR 0044). A call is allowed
  // to a spec function or another such function, without recursion.
  static bool scalarish(mlir::Type t) {
    if (mlir::isa<IntType>(t) || t.isInteger(1)) return true;
    if (auto r = mlir::dyn_cast<RecordType>(t)) {
      for (mlir::Type f : r.getFieldTypes())
        if (!scalarish(f)) return false;
      return true;
    }
    return false;
  }
  static bool definesValue(mlir::func::FuncOp f) {
    std::set<mlir::Operation *> visiting;
    return definesValue(f, visiting);
  }
  static bool definesValue(mlir::func::FuncOp f,
                           std::set<mlir::Operation *> &visiting) {
    if (!f || f.isExternal() || f.getNumResults() != 1) return false;
    // An imported function means what its interface's contract says.
    if (f->hasAttr(PiaDialect::getImportAttrName())) return true;
    if (!scalarish(f.getFunctionType().getResult(0))) return false;
    for (mlir::Type t : f.getFunctionType().getInputs())
      if (!scalarish(t)) return false;
    if (!visiting.insert(f.getOperation()).second) return false;
    auto module = f->getParentOfType<mlir::ModuleOp>();
    bool ok = true;
    f.walk([&](mlir::Operation *op) {
      if (auto c = mlir::dyn_cast<mlir::func::CallOp>(op)) {
        auto callee =
            module ? module.lookupSymbol<mlir::func::FuncOp>(c.getCallee())
                   : mlir::func::FuncOp();
        if (!callee ||
            !(callee->hasAttr(PiaDialect::getSpecAttrName()) ||
              definesValue(callee, visiting)))
          ok = false;
      } else if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp, AbortOp,
                           LoadOp, StoreOp>(op)) {
        ok = false;
      }
    });
    visiting.erase(f.getOperation());
    return ok;
  }

  void checkGhosts() {
    auto isSpec = [](mlir::func::FuncOp f) {
      return f && f->hasAttr(PiaDialect::getSpecAttrName());
    };
    std::map<std::string, std::vector<std::string>> calls;
    for (auto f : module_.getOps<mlir::func::FuncOp>()) {
      if (!isSpec(f) || f.isExternal()) continue;  // abstract: no body
      std::string name = f.getSymName().str();
      f.walk([&](mlir::Operation *op) {
        if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(op))
          diags_.error(sourceLoc(op->getLoc()),
                       "a spec function cannot contain a loop; write it "
                       "with recursion and 'decreases'");
        else if (mlir::isa<StoreOp>(op))
          diags_.error(sourceLoc(op->getLoc()),
                       "a spec function cannot write to a buffer");
        else if (mlir::isa<AbortOp>(op))
          diags_.error(sourceLoc(op->getLoc()),
                       "a spec function cannot 'abort'; give it a "
                       "precondition instead");
        else if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op)) {
          auto callee =
              module_.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
          if (isSpec(callee))
            calls[name].push_back(call.getCallee().str());
          else if (!definesValue(callee))
            diags_.error(sourceLoc(op->getLoc()),
                         "a spec function can call only spec functions and "
                         "pure functions of scalars (no loop, call, buffer "
                         "or 'abort'), and '" + call.getCallee().str() +
                             "' is neither");
        }
      });
      bool recursive = llvm::is_contained(calls[name], name);
      bool measured = !f.getBody().front().getOps<contract::DecreasesOp>().empty();
      if (recursive && !measured)
        diags_.error(sourceLoc(f.getLoc()),
                     "the recursive spec function '" + name +
                         "' needs a 'decreases' measure");
    }
    // A cycle through two or more spec functions.
    for (auto &[name, callees] : calls) {
      std::set<std::string> seen;
      std::vector<std::string> work;
      for (const std::string &c : callees)
        if (c != name) work.push_back(c);
      while (!work.empty()) {
        std::string c = work.back();
        work.pop_back();
        if (!seen.insert(c).second) continue;
        if (c == name) {
          auto f = module_.lookupSymbol<mlir::func::FuncOp>(name);
          diags_.error(sourceLoc(f.getLoc()),
                       "spec functions cannot be mutually recursive yet: '" +
                           name + "' calls itself through other spec functions");
          break;
        }
        for (const std::string &d : calls[c]) work.push_back(d);
      }
    }
  }

  // A model defines each abstract function with the theory's type, its
  // sorts replaced by the model's (ADR 0036).
  void checkModels() {
    for (const auto &entry : theoryInfo_.modelOf) {
      const std::string &item = entry.first;
      const std::string &model = entry.second;
      if (theoryInfo_.obligations.count(item) ||
          theoryInfo_.carriers.count(item) || theoryInfo_.witnesses.count(item))
        continue;
      auto f = module_.lookupSymbol<mlir::func::FuncOp>(item);
      if (!f) continue;
      std::string member = item.substr(model.size());  // ".x"
      mlir::func::FuncOp abstract;
      std::string theory;
      for (const auto &[t, m] : theoryInfo_.modelled)
        if (m == model) theory = t;
      for (const auto &[t, m] : theoryInfo_.foreignModelled)
        if (m == model)
          theory = t;
      abstract = module_.lookupSymbol<mlir::func::FuncOp>(theory + member);
      if (!abstract) continue;
      auto as = [&](Type t) -> Type {
        if (auto so = mlir::dyn_cast<SortType>(t)) {
          std::string name = so.getName().str();
          if (Type m = types_.named(model + name.substr(theory.size())))
            return m;
        }
        return t;
      };
      mlir::FunctionType want = abstract.getFunctionType();
      mlir::FunctionType have = f.getFunctionType();
      bool same = want.getNumInputs() == have.getNumInputs() &&
                  want.getNumResults() == have.getNumResults();
      for (unsigned i = 0; same && i < want.getNumInputs(); ++i)
        same = as(want.getInput(i)) == have.getInput(i);
      for (unsigned i = 0; same && i < want.getNumResults(); ++i)
        same = as(want.getResult(i)) == have.getResult(i);
      if (!same) {
        std::string w;
        for (unsigned i = 0; i < want.getNumInputs(); ++i)
          w += typeName(as(want.getInput(i))) + " -> ";
        w += want.getNumResults() ? typeName(as(want.getResult(0))) : "unit";
        diags_.error(sourceLoc(f.getLoc()),
                     "the model '" + model + "' defines '" + theory + member +
                         "' with the wrong type: in this model it is " + w);
      }
    }
  }

  // Every axiom needs a trigger, or the solver would never use it, or use
  // it without limit (ADR 0036).
  void checkAxioms() {
    for (auto f : module_.getOps<mlir::func::FuncOp>()) {
      if (!f->hasAttr(PiaDialect::getAxiomAttrName())) continue;
      // A buffer parameter is quantified as its contents and its length;
      // a buffer of slices would need its elements' lengths too.
      for (mlir::Type t : f.getFunctionType().getInputs()) {
        mlir::Type e;
        if (auto a = mlir::dyn_cast<ArrayType>(t))
          e = a.getElementType();
        if (auto sl = mlir::dyn_cast<SliceType>(t))
          e = sl.getElementType();
        if (e && mlir::isa<ArrayType, SliceType>(e)) {
          diags_.error(sourceLoc(f.getLoc()),
                       "an axiom's buffer parameters hold values, not "
                       "buffers");
          return;
        }
      }
      verify::AxiomTriggers t = verify::axiomTriggers(module_, f);
      if (t.triggers.empty() && !t.error.empty())
        diags_.error(sourceLoc(f.getLoc()), "the axiom '" +
                                                f.getSymName().str() +
                                                "' has no trigger: " + t.error);
    }
  }

  // `@overflow(wrap)` on the return annotation sets the function's mode.
  // A generated case says what it checks, so that its goal reads as the
  // case and not as a lemma's postcondition (ADR 0056). A specification
  // check that fails means no result could meet the contract at the case's
  // inputs: the contract is wrong, whatever the code does, and the hint
  // says so rather than letting the case pass from a contradiction.
  bool genCase(const Node &a, bool isLemma, mlir::func::FuncOp fn) {
    const char *usage = "@case takes spec, oracle or law, the function (or "
                        "the axiom), the case's number and, for a sampled "
                        "row, its seed, as in @case(spec, clamp, 3)";
    if (!isLemma) {
      fail(a, "@case applies only to a lemma");
      return false;
    }
    // A sampled row's seed comes fourth (ADR 0093, section 4).
    if ((a.kids.size() != 3 && a.kids.size() != 4) ||
        a.kids[0]->kind != NodeKind::Name ||
        a.kids[1]->kind != NodeKind::Name ||
        a.kids[2]->kind != NodeKind::IntLit ||
        (a.kids.size() == 4 && a.kids[3]->kind != NodeKind::IntLit)) {
      fail(a, usage);
      return false;
    }
    const std::string &what = a.kids[0]->text;
    std::string f = "'" + a.kids[1]->text + "'";
    std::string k = "case " + a.kids[2]->text +
                    (a.kids.size() == 4 ? " (seed " + a.kids[3]->text + ")"
                                        : std::string()) +
                    ": ";
    std::string claim, hint;
    if (what == "spec") {
      claim = k + "some result can meet the ensures of " + f;
      hint = "specification failure: no value of " + f +
             "'s result type satisfies its ensures at these inputs, so the "
             "contract is wrong, whatever the code does; correct the ensures, "
             "or add a requires that rules these inputs out";
    } else if (what == "oracle") {
      claim = k + f + " meets its ensures";
      hint = f + " breaks its contract at these inputs";
    } else if (what == "law") {
      // An instance of a theory's axiom over terms the theory builds, or
      // of a concept's law at a type (ADR 0093): `f` is the axiom or law.
      claim = k + f + " holds of these values";
      hint = f + " is false of these values, so the model or the "
                 "functions that meet it, or the axiom or law itself, is "
                 "wrong";
    } else {
      fail(a, usage);
      return false;
    }
    fn->setAttr("pia.obligation", b_.getStringAttr(claim));
    fn->setAttr("pia.case_failure", b_.getStringAttr(hint));
    return true;
  }

  bool genAttributes(const Node &attrs) {
    for (const syntax::NodePtr &a : attrs.kids) {
      if (a->text == "overflow" && a->kids.size() == 1 &&
          a->kids[0]->kind == NodeKind::Name) {
        const std::string &m = a->kids[0]->text;
        if (m == "proof") overflow_ = OverflowMode::proof;
        else if (m == "wrap") overflow_ = OverflowMode::wrap;
        else if (m == "saturate") overflow_ = OverflowMode::saturate;
        else if (m == "trap") overflow_ = OverflowMode::trap;
        else {
          fail(*a, "@overflow takes proof, wrap, saturate or trap");
          return false;
        }
        continue;
      }
      // A string, or the name a metaprogram splices from one.
      if (a->text == "claim" && a->kids.size() == 1 &&
          (a->kids[0]->kind == NodeKind::StringLit ||
           a->kids[0]->kind == NodeKind::Name)) {
        const std::string &t = a->kids[0]->text;
        claim_ = a->kids[0]->kind == NodeKind::StringLit && t.size() >= 2
                     ? t.substr(1, t.size() - 2)
                     : t;
        continue;
      }
      // `@fp(reassoc)`, `@fp(contract)` or both (ADR 0012): the licence
      // to reorder the function's float sums and products and to fuse a
      // multiply and an add into one FMA. It rides on each float op as
      // its fast-math flags, which LLVM's vectoriser and instruction
      // selection read, so it reaches no other function, not even one
      // this one calls.
      if (a->text == "fp") {
        auto flags = mlir::arith::FastMathFlags::none;
        bool names = !a->kids.empty();
        for (const syntax::NodePtr &k : a->kids) {
          if (k->kind == NodeKind::Name && k->text == "reassoc")
            flags = flags | mlir::arith::FastMathFlags::reassoc;
          else if (k->kind == NodeKind::Name && k->text == "contract")
            flags = flags | mlir::arith::FastMathFlags::contract;
          else
            names = false;
        }
        if (!names) {
          fail(*a, "@fp takes reassoc, contract or both, as in "
                   "@fp(reassoc, contract)");
          return false;
        }
        fpFlags_ = fpFlags_ | flags;
        continue;
      }
      // `@opaque` (ADR 0063): the definition is a fact only where a proof
      // reveals it.
      if (a->text == "opaque" && a->kids.empty()) {
        opaque_ = true;
        continue;
      }
      if (a->text == "fuel" && a->kids.size() == 1 &&
          a->kids[0]->kind == NodeKind::IntLit) {
        auto lit = sema::parseIntLiteral(a->kids[0]->text);
        if (!lit || !lit->suffix.empty() || lit->value.isZero() ||
            lit->value.ugt(16)) {
          fail(*a, "@fuel takes a number from 1 to 16");
          return false;
        }
        fuel_ = static_cast<unsigned>(lit->value.getZExtValue());
        continue;
      }
      // `@solver(nlsat)` or `@solver(tactic = "(then simplify smt)")`
      // chooses the Z3 strategy for the function's goals (ADR 0036).
      if (a->text == "solver") {
        std::string strategy;
        // `nlsat` names Z3's nonlinear real arithmetic strategy,
        // `qfnra-nlsat`, which prepares the goal for the nlsat tactic.
        if (a->kids.size() == 1 && a->kids[0]->kind == NodeKind::Name)
          strategy = a->kids[0]->text == "nlsat" ? "qfnra-nlsat"
                                                  : a->kids[0]->text;
        else if (a->kids.size() == 1 && a->kids[0]->kind == NodeKind::NamedArg &&
                 a->kids[0]->text == "tactic" &&
                 a->kids[0]->kids[0]->kind == NodeKind::StringLit)
        {
          strategy = a->kids[0]->kids[0]->text;
          if (strategy.size() >= 2 && strategy.front() == '"' &&
              strategy.back() == '"')
            strategy = strategy.substr(1, strategy.size() - 2);
        }
        if (strategy.empty()) {
          fail(*a, "@solver takes a Z3 tactic's name, as in @solver(nlsat), "
                   "or a strategy, as in @solver(tactic = \"(then simplify "
                   "smt)\")");
          return false;
        }
        if (std::optional<std::string> why = verify::checkStrategy(strategy)) {
          fail(*a, "@solver: " + *why);
          return false;
        }
        solver_ = strategy;
        continue;
      }
      // `@variadic(n)` on a foreign declaration: the C function has n
      // named parameters, and the rest are its variadic ones (ADR 0051).
      if (a->text == "variadic" && a->kids.size() == 1 &&
          a->kids[0]->kind == NodeKind::IntLit) {
        auto lit = sema::parseIntLiteral(a->kids[0]->text);
        if (!lit || !lit->suffix.empty() || lit->value.ugt(64)) {
          fail(*a, "@variadic takes the number of the C function's named "
                   "parameters");
          return false;
        }
        variadic_ = static_cast<unsigned>(lit->value.getZExtValue());
        variadicNode_ = a.get();
        continue;
      }
      // `@lower("mlir")` gives the function an MLIR form, which codegen
      // puts in place of the body (ADR 0065). A metaprogram's call,
      // `@lower(gen args)`, has become the string it computed by now.
      if (a->text == "lower") {
        if (a->kids.size() != 1 || a->kids[0]->kind != NodeKind::StringLit) {
          fail(*a, "@lower takes one string of MLIR, or a call of a 'let "
                   "meta' that computes one, as in "
                   "@lower(\"linalg.matmul ins($a, $b : $a.type, $b.type) "
                   "outs($c : $c.type)\")");
          return false;
        }
        lower_ = a.get();
        continue;
      }
      // `@collective(xs)`: every iteration of a spread calls the function
      // once, together, over the slice of their arguments for `xs` (ADR
      // 0086); checked with the signature.
      if (a->text == "collective" &&
          llvm::all_of(a->kids, [](const syntax::NodePtr &k) {
            return k->kind == NodeKind::Name;
          })) {
        collective_ = a.get();
        continue;
      }
      // `@deref` on a foreign declaration: the C function returns a
      // pointer to the result, and the call reads through it, so the
      // pointer never reaches Pia. errno is the case (ADR 0057, section 5).
      if (a->text == "deref" && a->kids.empty()) {
        deref_ = a.get();
        continue;
      }
      // `@length(n)` on a foreign declaration: the C function returns a
      // pointer to `n` elements, such as the pages `mmap` maps, and the
      // call gives a slice of them; checked with the signature.
      if (a->text == "length" && a->kids.size() == 1 &&
          a->kids[0]->kind == NodeKind::Name) {
        length_ = a.get();
        continue;
      }
      // `@allow(range_requires)` silences a lint (ADR 0037); lints run on
      // the syntax tree, so there is nothing to generate.
      // `@trigger(t1, t2)` on an axiom: one pattern (ADR 0036).
      if (a->text == "trigger" && !a->kids.empty()) {
        triggers_.push_back(a.get());
        continue;
      }
      // `@owns(buf, owner, b)`: the function touches only the cells c of
      // `buf` with `owner.[c] = b` (ADR 0060); checked with the body.
      if (a->text == "owns" && a->kids.size() == 3 &&
          llvm::all_of(a->kids, [](const syntax::NodePtr &k) {
            return k->kind == NodeKind::Name;
          })) {
        owns_.push_back(a.get());
        continue;
      }
      // `@case(spec, f, k)` or `@case(oracle, f, k)` on a lemma that a
      // test generator wrote (ADR 0056); checked once the lemma is known.
      if (a->text == "case") {
        case_ = a.get();
        continue;
      }
      // `@init`: the module's init, which the launch runs before `main`
      // (ADR 0033); syntax::moduleInit checks its shape, and sema's
      // moduleState generates the call.
      if (a->text == "init" && a->kids.empty())
        continue;
      if (a->text == "allow" && !a->kids.empty()) {
        bool names = true;
        for (const syntax::NodePtr &k : a->kids)
          names &= k->kind == NodeKind::Name;
        if (names) continue;
        fail(*a, "@allow takes lint names, such as @allow(range_requires)");
        return false;
      }
      fail(*a, "the attribute @" + a->text + " is not supported yet");
      return false;
    }
    return true;
  }

  // --- expressions ----------------------------------------------------

  R genPredicate(const Node &n) {
    R p = genContractExpr(n, boolType());
    if (!p) return p;
    if (!isBool(p->type))
      return fail(n, "a contract must be a bool, found " + typeName(p->type));
    return p;
  }

  // `ownMode` for a spec function's body, which computes in the mode its
  // @overflow states, as code does: `mulw a b = a * b` with
  // @overflow(wrap) is the wrapped product.
  R genContractExpr(const Node &n, Type expected, bool ownMode = false) {
    bool saved = contract_;
    bool savedStated = modeStated_;
    contract_ = true;
    modeStated_ = ownMode;
    R r = genExpr(n, expected);
    contract_ = saved;
    modeStated_ = savedStated;
    return r;
  }

  // The overflow mode of arithmetic written here. A contract means exact
  // mathematics whatever the function's mode, so its arithmetic is
  // `proof`, which the verifier reads exactly, unless the contract states
  // a mode itself. Code keeps its mode wherever its value goes, even only
  // into an assert or a cost counter, so the verifier reads what it
  // computes (#1235).
  OverflowMode arithMode() const {
    return contract_ && !modeStated_ ? OverflowMode::proof : overflow_;
  }

  // Every expression in code is checked for a spec-only type, so neither
  // `int` nor `real` reaches code generation (ADR 0036).
  R genExpr(const Node &n, Type expected) {
    lent_.erase(&n);
    writable_.erase(&n);
    // The `Err` arm of a match on `take` or `consume`: the box was not
    // emptied, so it is usable here.
    if (auto u = unmoveAt_.find(&n); u != unmoveAt_.end())
      moved_.erase(u->second);
    // A spec-only place in code, such as `p.heap <- Alloc.take p.heap s`
    // or a spec-only argument: its value is specification, as in a
    // contract, and codegen erases it (ADR 0041).
    if (!contract_ && !ghost_ && isSpecScalar(expected)) {
      contract_ = true;
      R r = genExprOf(n, expected);
      contract_ = false;
      return r;
    }
    R r = genExprOf(n, expected);
    if (r && !contract_ && !ghost_ && isSpecScalar(r->type))
      return fail(n, "this expression has " + specOnlyMessage(r->type) +
                     "; code can only store it in a spec-only place, such as "
                     "a field, local or parameter of that type (ADR 0041)");
    if (r) noteLenders(n, *r);
    return r;
  }

  R genExprOf(const Node &n, Type expected) {
    if (spread_ && !spread_->footprint && spread_->compounds.count(&n) &&
        inCompound_ != &n)
      return genCollectiveCompound(n, expected);
    if (!frames_.empty() && frames_.back().tails.count(&n))
      if (const Node *t = hoistable(n)) return genTry(n, *t, expected);
    switch (n.kind) {
      case NodeKind::IntLit: {
        if (Type ft = floatSuffix(n.text))
          return genFloatConst(n, n.text, false, ft);
        auto lit = sema::parseIntLiteral(n.text);
        // An int literal has no bounds (ADR 0036).
        if (!lit && isExact(expected)) {
          std::string digits;
          for (char c : n.text)
            if (!syntax::isDigitSeparator(c))
              digits.push_back(c);
          if (!digits.empty() &&
              llvm::all_of(digits, [](char c) { return c >= '0' && c <= '9'; }))
            return exactConst(loc(n), expected,
                              llvm::toString(llvm::APInt(8 + 4 * digits.size(),
                                                         digits, 10),
                                             10, false));
        }
        if (!lit) return fail(n, "invalid integer literal '" + n.text + "'");
        return genIntConst(n, lit->value, lit->suffix, expected);
      }
      case NodeKind::FloatLit:
        return genRealConst(n, n.text, false, expected);
      case NodeKind::BoolLit:
        return TV{boolConst(loc(n), n.text == "true"), boolType()};
      case NodeKind::Unit:
        return unit();
      case NodeKind::Name:
        return genName(n, expected);
      case NodeKind::Binary:
        return genBinary(n, n.text, *n.kids[0], *n.kids[1], expected);
      case NodeKind::Neg:
        return genNeg(n, expected);
      case NodeKind::Apply:
        return genApply(n, expected);
      case NodeKind::Instantiate: {
        const Node &f = *n.kids[0];
        auto set = f.kind == NodeKind::Name
                       ? overloadSet(f.text)
                       : std::vector<sema::FuncSig *>{};
        if (set.size() > 1)
          return genOverloadedCall(n, f.text, set, &n, {}, expected);
        if (set.empty() || !set[0]->isGeneric())
          return fail(n, "only a generic function takes type arguments here");
        return genGenericCall(n, *set[0], &n, {}, expected);
      }
      case NodeKind::Index:
        return genIndex(n);
      case NodeKind::ListLit: {
        // `[]` where a slice is expected: a slice of no elements, as a
        // record of slices starts before it is lent any (#1254).
        if (auto st = mlir::dyn_cast_or_null<SliceType>(expected);
            st && n.kids.empty())
          return TV{create<EmptyOp>(loc(n), st).getResult(), st};
        auto arr = mlir::dyn_cast_or_null<ArrayType>(expected);
        if (!arr)
          return fail(n, "an array literal needs its type from the context, "
                         "as in 'let t : [u8; 3] = [1; 2; 3]'");
        // Computed elements need storage of their own.
        if (!contract_ && !ghost_ && !constantElements(n))
          return genLocalArray(n, arr);
        auto values = constValues(n, arr);
        if (!values) return std::nullopt;
        auto op = create<ConstArrayOp>(loc(n), arr, *values,
                                       mlir::StringAttr());
        return TV{op.getResult(), arr};
      }
      case NodeKind::ArrayFor:
        return genArrayFor(n, expected);
      case NodeKind::RecordLit:
        return genRecordLit(n, expected);
      case NodeKind::Field:
        return genField(n, expected);
      case NodeKind::Assign:
        return genAssign(n);
      case NodeKind::If:
        return genIf(n, expected);
      case NodeKind::For:
        return genFor(n);
      case NodeKind::Spread:
        return genSpread(n);
      case NodeKind::While:
        return genWhile(n);
      case NodeKind::Sequence: {
        if (n.kids[0]->kind == NodeKind::Defer) return genDefer(n, expected);
        R first = genExpr(*n.kids[0], Type());
        if (!first) return first;
        if (!mustUse(*first, *n.kids[0])) return std::nullopt;
        return genExpr(*n.kids[1], expected);
      }
      case NodeKind::Try:
        return fail(n, tryMisplaced());
      case NodeKind::Handle:
        return genHandle(n, expected);
      case NodeKind::Defer:
        return fail(n, "'defer' registers cleanup for the rest of its "
                       "sequence, so something must follow it, as in "
                       "'defer close f; use f'");
      case NodeKind::Cleanup:
        return genCleanup(n, expected);
      case NodeKind::LetIn:
        return genLetIn(n, expected);
      case NodeKind::Reveal:
        return genReveal(n, expected);
      case NodeKind::Assert:
      case NodeKind::Assume: {
        // An assumption is never checked, so it is a trusted item, and
        // only a file marked @trusted may make one (ADR 0023).
        // An imported generic's body was checked when its own module,
        // marked @trusted, was compiled (Pia.Mem.Heap's `hold`).
        bool imported = !adlModule_.empty() && adlModule_ != moduleName_;
        if (n.kind == NodeKind::Assume && !trusted_ && !imported)
          return fail(n, "'assume' is only allowed in a file marked "
                         "'@trusted' (ADR 0023), since nothing checks it: "
                         "prove the fact with 'assert' or a lemma, make it "
                         "a 'requires' if callers can promise it, or mark "
                         "the file '@trusted' on a line of its own");
        bool savedOk = spentOk_;
        spentOk_ = true;
        R p = genPredicate(*n.kids[0]);
        spentOk_ = savedOk;
        if (!p) return p;
        if (n.kind == NodeKind::Assert)
          create<contract::AssertOp>(loc(n), p->value);
        else
          create<contract::AssumeOp>(loc(n), p->value);
        return unit();
      }
      case NodeKind::Quantifier:
        if (!contract_)
          return fail(n, "quantifiers are only allowed in contracts and "
                         "assertions");
        return genQuantifier(n, 0);
      case NodeKind::Range:
        return fail(n, "a range is only allowed in a for loop or a "
                       "quantifier for now");
      case NodeKind::Match:
        return genMatch(n, expected);
      case NodeKind::Lambda: {
        // A lambda as a value is its closure (ADR 0044, section 6).
        if (contract_ || ghost_)
          return fail(n, "a lambda cannot be a value in a contract yet");
        std::optional<Captures> caps = capturesOf(n);
        if (!caps) return std::nullopt;
        std::optional<Closure> c = closureOf(n, nullptr, {}, "", *caps);
        if (!c) return std::nullopt;
        R v = genExpr(*c->value, c->type);
        if (v && !c->lenders.empty()) lent_[&n] = c->lenders;
        if (v) closureRefs_[&n] = c->refs;
        return v;
      }
      default:
        return fail(n, std::string("'") + syntax::nodeKindName(n.kind) +
                           "' is not supported yet (IRGen covers the scalar "
                           "subset)");
    }
  }

  R genIntConst(const Node &n, llvm::APInt v, const std::string &suffix,
                Type expected) {
    if (suffix.empty() && isFloat(expected))
      return fail(n, "an integer literal is not a float: write " +
                         llvm::toString(v, 10, true) + ".0 for an " +
                         typeName(expected));
    Type t;
    if (suffix.empty() && isExact(expected))
      return exactConst(loc(n), expected, llvm::toString(v, 10, true));
    if (!suffix.empty()) {
      t = types_.builtin(suffix);
    } else if (mlir::isa_and_nonnull<IntType>(expected)) {
      t = expected;
    } else {
      // No context: i32 as in the design's `sum [1; 2; 3]`, else the
      // first of i64 and u64 that holds the value.
      for (const char *name : {"i32", "i64", "u64"}) {
        t = types_.builtin(name);
        if (mlir::cast<IntType>(t).contains(v)) break;
      }
    }
    auto it = mlir::cast<IntType>(t);
    if (!it.contains(v))
      return fail(n, llvm::toString(v, 10, true) + " does not fit in " +
                         typeName(t));
    Value c = create<ConstantOp>(
        loc(n), t, b_.getIntegerAttr(b_.getIntegerType(kWidth), v));
    return TV{c, t};
  }

  // `0.5`, `1.0e3`: a real, exact, unless a suffix or the context makes
  // it a float: `0.5f32`, or `0.5` where an f64 is expected.
  R genRealConst(const Node &n, llvm::StringRef text, bool negate,
                 Type expected) {
    if (Type ft = floatSuffix(text))
      return genFloatConst(n, text, negate, ft);
    if (text.find_first_of("fiu") != llvm::StringRef::npos)
      return fail(n,
                  "'" + text.str() +
                      "': a literal with a decimal point "
                      "is a float with the suffix f32 or f64, or a spec-only "
                      "real with none");
    if (isFloat(expected))
      return genFloatConst(n, text, negate, expected);
    std::optional<std::string> v = realLiteral(text, negate);
    if (!v) return fail(n, "invalid real literal '" + text.str() + "'");
    (void)expected;  // a mismatch is reported where the value is used
    return exactConst(loc(n), RealType::get(&ctx_), *v);
  }

  R genName(const Node &n, Type expected) {
    if (n.flags.empty())
      if (BindingPtr b = lookup(n.text)) {
        if (!usable(b, n)) return std::nullopt;
        if (!parts_.empty() && !contract_ && !ghost_ && !inFieldChain_ &&
            !matchSource_)
          if (!wholeUsable(b, {}, n))
            return std::nullopt;
        if (b->spec && !contract_ && !ghost_)
          return fail(n, specReadMessage(*b));
        // A referenced capture is the lambda's alone while it is live, as
        // is a value an `inout` binder refers to.
        if (!contract_ && !ghost_)
          if (auto [x, use] = writerOf(b, n); x) {
            if (x->refMode == "inout")
              return fail(n, "'" + b->name + "' is lent to '" + x->name +
                                 "' as 'inout' until the last use of '" +
                                 x->name +
                                 "', where its writes go back "
                                 "into '" +
                                 b->name +
                                 "', so it cannot be "
                                 "read here; read '" +
                                 x->name + "' instead, or read '" + b->name +
                                 "' after that");
            return fail(n, "'" + b->name + "' is captured by '" + x->name +
                               "' as 'inout', so it cannot be read here; " +
                               stillUsed(x, n, use) + ", and its writes are "
                               "seen after its last use");
          }
        consumeValue(b, n);
        TV v{b->value, b->type};
        // A ref, or a spot from `entry m k ?`, where its value is wanted,
        // such as in an `if` branch beside one, reads through (ADR 0103).
        if (expected && expected != b->type &&
            (isRefType(b->type) || boundSpot(n, b->type)))
          return readRef(n, v);
        // A ref binder's value that holds no buffer is read as a copy,
        // which borrows nothing.
        if (!b->refMode.empty() && !mayBorrow(b->type))
          lent_[&n] = {};
        return v;
      }
    if (types_.isCtorName(n.text)) {
      const sema::Ctor *c = ctorFor(n, n.text, expected, std::nullopt);
      if (!c) return std::nullopt;
      if (c->payload)
        return fail(n, "'" + n.text + "' takes a payload of type " +
                           typeName(c->payload) + ", as in '" + n.text +
                           " x'");
      return genCtor(n, *c, std::nullopt);
    }
    if (auto c = consts_.find(n.text); c != consts_.end()) {
      auto op = create<ConstArrayOp>(loc(n), c->second.type, c->second.values,
                                     b_.getStringAttr(n.text));
      return TV{op.getResult(), c->second.type};
    }
    if (auto e = embeds_.find(n.text); e != embeds_.end()) {
      auto op = create<EmbedOp>(loc(n), e->second.type,
                                b_.getStringAttr(e->second.symbol),
                                b_.getI64IntegerAttr(e->second.length));
      return TV{op.getResult(), e->second.type};
    }
    auto set = overloadSet(n.text);
    if (set.size() > 1)
      return genOverloadedCall(n, n.text, set, nullptr, {}, expected);
    if (!set.empty()) {
      sema::FuncSig &sig = *set[0];
      if (sig.isGeneric())
        return genGenericCall(n, sig, nullptr, {}, expected);
      // A function that takes only statics' buffers is still called by its
      // bare name, which passes them (ADR 0120, section 2).
      ensureStaticParams(sig);
      if (!sig.params.empty() && sig.params[0].isStatic)
        return genCall(n, sig, {});
      // `Some succ` for an `option (u8 -> u8)`: a reference checked
      // against the bare arrow (ADR 0071).
      if (auto ft = mlir::dyn_cast_or_null<mlir::FunctionType>(expected);
          ft && !sig.params.empty())
        if (const Node *bare = types_.bareArrow(ft))
          return referenceValue(n, arrowOf(*bare), ft, "'" + n.text + "'");
      // A distinct arrow type is made only by applying it (ADR 0064).
      if (!sig.params.empty() && arrowField(expected)) {
        std::string t = typeName(expected);
        return fail(n, "'" + n.text + "' is a function, not a value of " + t +
                           "; write '" + t + " " + n.text + "' (ADR 0071)");
      }
      if (!sig.params.empty())
        return fail(n, "functions as values are not supported yet; apply '" +
                           n.text + "' to all its arguments");
      return genCall(n, sig, {});
    }
    if (hofs_.count(n.text))
      return fail(n, "'" + n.text + "' takes a function; passing it as a "
                     "value comes later (ADR 0044)");
    return fail(n, "unknown name '" + n.text + "'");
  }

  // Lowers both operands. A literal takes its type from the other side, so
  // `0 < x` and `x < 0` both compare at x's type. On the right of a record
  // whose derive defines `op`, it takes that function's second parameter's
  // type, so `l * 3` scales a distinct type by a u32 (ADR 0064, section 4).
  std::optional<std::pair<TV, TV>> genOperands(const Node &lhs, const Node &rhs,
                                               Type expected,
                                               const std::string &op = "") {
    // Of two literals, one with a float suffix gives the other its type:
    // `0.1 + 0.2f64`.
    auto suffixed = [&](const Node &k) {
      const Node &v =
          k.kind == NodeKind::Neg && k.kids.size() == 1 ? *k.kids[0] : k;
      return (v.kind == NodeKind::FloatLit || v.kind == NodeKind::IntLit) &&
             floatSuffix(v.text);
    };
    // A literal beside a value of a licensed type, `x * 0.5` with `x :
    // fast f32`, is of its field's type (ADR 0012).
    auto litType = [&](Type t) {
      if (auto lic = floatLicence(t))
        return lic->field;
      return t;
    };
    if ((isLiteral(lhs) && !isLiteral(rhs)) ||
        (isLiteral(lhs) && suffixed(rhs) && !suffixed(lhs))) {
      R r = genExpr(rhs, expected);
      if (!r) return std::nullopt;
      r = throughRef(rhs, *r);
      if (!r)
        return std::nullopt;
      R l = genExpr(lhs, exactBeside(lhs, litType(r->type)));
      if (!l) return std::nullopt;
      return std::make_pair(*l, *r);
    }
    R l = genExpr(lhs, expected);
    if (!l) return std::nullopt;
    l = throughRef(lhs, *l);
    if (!l)
      return std::nullopt;
    R r = genExpr(rhs, rhsType(*l, rhs, op));
    if (!r)
      return std::nullopt;
    r = throughRef(rhs, *r);
    if (!r)
      return std::nullopt;
    return std::make_pair(*l, *r);
  }

  // The type the right operand of `op` takes once the left one is `l`:
  // `l`'s, or, for a literal beside a value of a licensed type, its field's
  // (ADR 0012), or, for a record whose derive defines `op`, that function's
  // second parameter's (ADR 0064, section 4).
  Type rhsType(const TV &l, const Node &rhs, const std::string &op) {
    Type want = l.type;
    if (isLiteral(rhs))
      if (auto lic = floatLicence(l.type))
        want = lic->field;
    if (auto rt = mlir::dyn_cast<RecordType>(l.type))
      if (const sema::FuncSig *sig = recordOpSig(op, rt))
        if (sig->params.size() == 2)
          want = sig->params[1].type;
    return exactBeside(rhs, want);
  }

  // The type a literal beside a value of type `t` takes. In a contract,
  // whose arithmetic is exact, an integer literal that does not fit `t` is
  // an `int`, so `2^128 * result` and `result * result <= 65025` with a u8
  // `result` mean what they say (#934); the other side then joins `int`.
  // A literal that fits keeps `t`, so ordinary contracts keep their
  // encoding.
  Type exactBeside(const Node &lit, Type t) {
    if (!contract_ || !mlir::isa_and_nonnull<IntType>(t))
      return t;
    bool neg = lit.kind == NodeKind::Neg && lit.kids.size() == 1;
    const Node &k = neg ? *lit.kids[0] : lit;
    if (k.kind != NodeKind::IntLit || floatSuffix(k.text))
      return t;
    auto v = sema::parseIntLiteral(k.text);
    if (v) {
      if (!v->suffix.empty())
        return t;
      llvm::APInt x = neg ? -v->value : v->value;
      if (mlir::cast<IntType>(t).contains(x))
        return t;
      return UnboundedIntType::get(&ctx_);
    }
    // Too large for a 128-bit literal: decimal digits are read exactly as
    // an `int` (see genExprOf); anything else stays an error.
    for (char c : k.text)
      if (!syntax::isDigitSeparator(c) && (c < '0' || c > '9'))
        return t;
    return UnboundedIntType::get(&ctx_);
  }

  // The name of the function an operator on a record calls: `eq_<t>` for
  // `=`, which @derive(eq) makes, and `lt_<t>`, `add_<t>`, `mul_<t>` and
  // the rest, which @derive(ord), @derive(add) and @derive(scale) make
  // (ADR 0064, section 4). Empty for an operator no derive defines.
  static std::string recordOpName(const std::string &op, llvm::StringRef type) {
    static const std::map<std::string, std::string> names = {
        {"=", "eq"},  {"<>", "eq"}, {"<", "lt"},  {"<=", "le"},
        {">", "gt"},  {">=", "ge"}, {"+", "add"}, {"-", "sub"},
        {"*", "mul"}, {"/", "div"}, {"%", "rem"}};
    auto it = names.find(op);
    if (it == names.end())
      return "";
    return it->second + "_" + type.str();
  }

  const sema::FuncSig *recordOpSig(const std::string &op, RecordType rt) {
    std::string name = recordOpName(op, rt.getName());
    if (name.empty())
      return nullptr;
    auto it = sigs_.find(name);
    return it == sigs_.end() ? nullptr : &it->second;
  }

  // Brings two integers to their joined type.
  std::optional<std::pair<TV, TV>> unify(TV a, TV c, const Node &n,
                                         const std::string &op,
                                         const Node &lhs, const Node &rhs) {
    if (isExact(a.type) || isExact(c.type)) {
      // An integer joins `int` exactly; a real meets only a real.
      Type t = mlir::isa<RealType>(c.type) || !isExact(a.type) ? c.type
                                                                 : a.type;
      auto fits = [&](Type x) {
        return x == t || (mlir::isa<IntType>(x) &&
                          mlir::isa<UnboundedIntType>(t));
      };
      bool ok = fits(a.type) && fits(c.type);
      if (!ok) {
        std::string hint = mlir::isa<RealType>(t)
                               ? "; convert an integer with 'real x'"
                               : "";
        fail(n, "'" + op + "' needs operands of one type, found " +
                    typeName(a.type) + " and " + typeName(c.type) + hint);
        return std::nullopt;
      }
      R a2 = coerce(a, t, lhs);
      R c2 = coerce(c, t, rhs);
      if (!a2 || !c2) return std::nullopt;
      return std::make_pair(*a2, *c2);
    }
    auto at = mlir::dyn_cast<IntType>(a.type);
    auto ct = mlir::dyn_cast<IntType>(c.type);
    if (!at || !ct) {
      fail(n, "'" + op + "' needs integer operands, found " +
                  typeName(a.type) + " and " + typeName(c.type));
      return std::nullopt;
    }
    IntType j = join(at, ct);
    R a2 = coerce(a, j, lhs);
    R c2 = coerce(c, j, rhs);
    if (!a2 || !c2) return std::nullopt;
    return std::make_pair(*a2, *c2);
  }

  // A binary operation. After metaprogram expansion it arrives as a call of
  // a core builtin, such as `add a b` for `a + b` (docs/meta.md); `n` is the
  // node it is reported at.
  R genBinary(const Node &n, const std::string &op, const Node &lhsNode,
              const Node &rhsNode, Type expected) {
    if (isLogic(op)) return genLogic(n, op, lhsNode, rhsNode);
    if (isComparison(op)) {
      auto ops = genOperands(lhsNode, rhsNode, Type(), op);
      if (!ops) return std::nullopt;
      auto [a, c] = *ops;
      Location l = loc(n);
      if (isBool(a.type) && isBool(c.type) && (op == "=" || op == "<>")) {
        Value v = create<mlir::arith::CmpIOp>(
            l,
            op == "=" ? mlir::arith::CmpIPredicate::eq
                      : mlir::arith::CmpIPredicate::ne,
            a.value, c.value);
        return TV{v, boolType()};
      }
      if (isFloat(a.type) || isFloat(c.type)) {
        if (auto lic = floatLicence(a.type, c.type))
          return genLicensedArith(n, op, *lic, a, c);
        return genFloatCmp(n, op, a, c);
      }
      if (auto lic = floatLicence(a.type, c.type))
        return genLicensedArith(n, op, *lic, a, c);
      if (archetypes_.count(a.type) || archetypes_.count(c.type)) {
        // A contract may compare values of a type parameter's type: what
        // it means is decided for each instance.
        if (contract_ && a.type == c.type && (op == "=" || op == "<>")) {
          // At the definition, equality of the values themselves, which a
          // generic proof encodes as equality in its sort (ADR 0043).
          Value eq = standInEq(l, a.value, c.value, a.type);
          if (op == "<>")
            eq = create<mlir::arith::XOrIOp>(l, eq, boolConst(l, true));
          return TV{eq, boolType()};
        }
        Type t = archetypes_.count(a.type) ? a.type : c.type;
        return fail(n, "'" + op + "' is not defined for every '" +
                           typeName(t) + "'; a generic body can use only "
                           "what its constraints promise");
      }
      if (contract_ && a.type == c.type && (op == "=" || op == "<>") &&
          (mlir::isa<ArrayType>(a.type) || mlir::isa<SliceType>(a.type)))
        return genBufferEq(n, op, a, c);
      if (mlir::isa<SortType>(a.type) || mlir::isa<SortType>(c.type)) {
        // A theory's sort has equality and nothing else (ADR 0036).
        if (a.type != c.type)
          return fail(n, "'" + op + "' needs operands of one type, found " +
                             typeName(a.type) + " and " + typeName(c.type));
        if (op != "=" && op != "<>")
          return fail(n, "'" + op + "' is not defined on the sort " +
                             typeName(a.type) + ", which has only = and <>");
        return TV{create<ExactCmpOp>(l, b_.getI1Type(),
                                     CmpPredicateAttr::get(
                                         &ctx_, op == "=" ? CmpPredicate::eq
                                                          : CmpPredicate::ne),
                                     a.value, c.value),
                  boolType()};
      }
      if (mlir::isa<RecordType>(a.type) || mlir::isa<RecordType>(c.type))
        return genRecordEq(n, op, a, lhsNode, c, rhsNode);
      // Recursive values (ADR 0047) compare in contracts, as values.
      if (mlir::isa<RecType>(a.type) || mlir::isa<RecType>(c.type)) {
        if ((op != "=" && op != "<>") || a.type != c.type)
          return fail(n, "'" + op + "' compares two values of one recursive "
                         "type with '=' or '<>', found " + typeName(a.type) +
                         " and " + typeName(c.type));
        if (!contract_)
          return fail(n, "comparing values of the recursive type " +
                             typeName(a.type) + " is only supported in "
                             "contracts yet; code compares them with "
                             "@derive(eq), which comes with ADR 0047, step 4");
        Location l = loc(n);
        Value eq = create<RecEqOp>(l, a.value, c.value);
        if (op == "<>")
          eq = create<mlir::arith::XOrIOp>(l, eq, boolConst(l, true));
        return TV{eq, boolType()};
      }
      auto u = unify(a, c, n, op, lhsNode, rhsNode);
      if (!u) return std::nullopt;
      CmpPredicate p = op == "="    ? CmpPredicate::eq
                       : op == "<>" ? CmpPredicate::ne
                       : op == "<"  ? CmpPredicate::lt
                       : op == "<=" ? CmpPredicate::le
                       : op == ">"  ? CmpPredicate::gt
                                    : CmpPredicate::ge;
      if (isExact(u->first.type))
        return TV{create<ExactCmpOp>(l, b_.getI1Type(),
                                     CmpPredicateAttr::get(&ctx_, p),
                                     u->first.value, u->second.value),
                  boolType()};
      return TV{cmp(l, p, u->first.value, u->second.value), boolType()};
    }
    if (isArith(op))
      return genArithChain(n, op, lhsNode, rhsNode, expected);
    return fail(n, "the operator '" + op + "' is not supported yet");
  }

  // The type an arithmetic operator's left operand is generated at.
  static Type arithOperandType(Type expected) {
    return mlir::isa_and_nonnull<IntType>(expected) || isExact(expected) ||
                   isFloat(expected)
               ? expected
               : Type();
  }

  // `x + 1 + 1 + ...`, nested on the left as the parser and a metaprogram's
  // fold make it. Recursing through genExpr for each left operand took
  // kilobytes of stack a link and overflowed it at about a thousand (#642),
  // so the left spine is walked here: the innermost link's operands are
  // generated as genOperands would, then each link outward takes the value
  // so far and its right operand, at the types the recursion gave them.
  R genArithChain(const Node &n, const std::string &op, const Node &lhsNode,
                  const Node &rhsNode, Type expected) {
    struct Link {
      const Node *node;
      std::string op;
      const Node *lhs, *rhs;
      Type expected;
    };
    std::vector<Link> spine{{&n, op, &lhsNode, &rhsNode, expected}};
    for (;;) {
      const Link &outer = spine.back();
      Type inner = arithOperandType(outer.expected);
      // genExpr would generate the left operand as specification here.
      if (!contract_ && !ghost_ && isSpecScalar(inner))
        break;
      auto p = binaryParts(*outer.lhs);
      if (!p || !isArith(p->op))
        break;
      lent_.erase(outer.lhs);
      writable_.erase(outer.lhs);
      spine.push_back({outer.lhs, p->op, p->lhs, p->rhs, inner});
    }
    const Link &first = spine.back();
    auto ops = genOperands(*first.lhs, *first.rhs,
                           arithOperandType(first.expected), first.op);
    if (!ops)
      return std::nullopt;
    R v = genArith(*first.node, first.op, ops->first, ops->second, *first.lhs,
                   *first.rhs, first.expected);
    for (size_t i = spine.size() - 1; i-- > 0;) {
      if (!v)
        return v;
      // What genExpr does on the way out of the link below.
      const Node &below = *spine[i + 1].node;
      if (!contract_ && !ghost_ && isSpecScalar(v->type))
        return fail(below, "this expression has " + specOnlyMessage(v->type) +
                               "; code can only store it in a spec-only "
                               "place, such as a field, local or parameter "
                               "of that type (ADR 0041)");
      noteLenders(below, *v);
      const Link &link = spine[i];
      R r = genExpr(*link.rhs, rhsType(*v, *link.rhs, link.op));
      if (!r)
        return r;
      r = throughRef(*link.rhs, *r);
      if (!r)
        return r;
      v = genArith(*link.node, link.op, *v, *r, *link.lhs, *link.rhs,
                   link.expected);
    }
    return v;
  }

  // An arithmetic operator on its operands, generated.
  R genArith(const Node &n, const std::string &op, TV first, TV second,
             const Node &lhsNode, const Node &rhsNode, Type expected) {
    auto ops = std::make_optional(std::make_pair(first, second));
    if (auto lic = floatLicence(ops->first.type, ops->second.type))
      return genLicensedArith(n, op, *lic, ops->first, ops->second);
    if (mlir::isa<RecordType>(ops->first.type) ||
        mlir::isa<RecordType>(ops->second.type))
      return genRecordArith(n, op, ops->first, ops->second);
    if (isFloat(ops->first.type) || isFloat(ops->second.type))
      return genFloatArith(n, op, ops->first, ops->second);
    if (isExact(ops->first.type) || isExact(ops->second.type))
      return genExactArith(n, op, ops->first, ops->second, lhsNode, rhsNode);
    // A spec function's `int` result, or another exact context, takes
    // the exact value: `b * 16` with a range-typed `b` cannot overflow.
    if (isExact(expected) &&
        (op == "+" || op == "-" || op == "*" || op == "/" || op == "%") &&
        mlir::isa<IntType>(ops->first.type) &&
        mlir::isa<IntType>(ops->second.type)) {
      R l2 = coerce(ops->first, expected, lhsNode);
      if (!l2)
        return std::nullopt;
      return genExactArith(n, op, *l2, ops->second, lhsNode, rhsNode);
    }
    // Arithmetic happens at the join of the operand types and, when the
    // context expects a wider integer, at that type: `dst.[i] <- src.[i] * 3`
    // with u8 `src` and u16 `dst` multiplies at u16.
    TV lhs = ops->first, rhs = ops->second;
    // A shift happens at the type of the value shifted, widened to what
    // the context expects; the amount keeps its own type.
    if (isShift(op))
      return genShift(n, op, lhs, rhs, lhsNode, expected);
    if (auto want = mlir::dyn_cast_or_null<IntType>(expected)) {
      auto lt = mlir::dyn_cast<IntType>(lhs.type);
      auto rt = mlir::dyn_cast<IntType>(rhs.type);
      if (lt && rt) {
        IntType j = join(join(lt, rt), want);
        R l2 = coerce(lhs, j, lhsNode);
        R r2 = coerce(rhs, j, rhsNode);
        if (!l2 || !r2)
          return std::nullopt;
        lhs = *l2;
        rhs = *r2;
      }
    }
    auto u = unify(lhs, rhs, n, op, lhsNode, rhsNode);
    if (!u)
      return std::nullopt;
    Value a = u->first.value, c = u->second.value;
    Type t = u->first.type;
    Location l = loc(n);
    OverflowMode m =
        op == "+|" || op == "-|" ? OverflowMode::saturate : arithMode();
    auto mode = OverflowModeAttr::get(&ctx_, m);
    Value v;
    if (op == "+" || op == "+|")
      v = create<AddOp>(l, t, a, c, mode);
    else if (op == "-" || op == "-|")
      v = create<SubOp>(l, t, a, c, mode);
    else if (op == "*")
      v = create<MulOp>(l, t, a, c, mode);
    else if (op == "/")
      v = create<DivOp>(l, t, a, c, mode);
    else if (op == "&")
      v = create<BAndOp>(l, t, a, c, mode);
    else if (op == "|")
      v = create<BOrOp>(l, t, a, c, mode);
    else if (op == "^")
      v = create<BXorOp>(l, t, a, c, mode);
    else
      v = create<RemOp>(l, t, a, c, mode);
    return TV{v, t};
  }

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

  // The float type a literal's suffix names, as in `0.5f32` or `1f64`.
  Type floatSuffix(llvm::StringRef text) {
    if (text.starts_with("0x") || text.starts_with("0X"))
      return {};
    if (text.ends_with("f32"))
      return mlir::Float32Type::get(&ctx_);
    if (text.ends_with("f64"))
      return mlir::Float64Type::get(&ctx_);
    return {};
  }

  // A float literal, rounded to the nearest value of `t` (ties to even), as
  // IEEE 754 reads a decimal. One too large for `t`, or one that is not
  // zero but rounds to zero, is an error rather than an infinity or a zero.
  R genFloatConst(const Node &n, llvm::StringRef text, bool negate, Type t) {
    auto ft = mlir::cast<mlir::FloatType>(t);
    std::string digits;
    for (char c : text)
      if (!syntax::isDigitSeparator(c))
        digits.push_back(c);
    llvm::StringRef spelling(digits);
    if (floatSuffix(spelling))
      spelling = spelling.drop_back(3);
    llvm::APFloat v(ft.getFloatSemantics());
    auto status =
        v.convertFromString(spelling, llvm::APFloat::rmNearestTiesToEven);
    if (!status) {
      llvm::consumeError(status.takeError());
      return fail(n, "invalid float literal '" + text.str() + "'");
    }
    if (*status & llvm::APFloat::opOverflow)
      return fail(n, "'" + text.str() + "' is too large for " + typeName(t) +
                         ", whose largest finite value is " +
                         sema::floatText(llvm::APFloat::getLargest(
                             ft.getFloatSemantics())));
    if ((*status & llvm::APFloat::opUnderflow) && v.isZero())
      return fail(n, "'" + text.str() + "' is too small for " + typeName(t) +
                         ", where it rounds to zero; write 0.0 for zero");
    if (negate)
      v.changeSign();
    Value c = create<mlir::arith::ConstantOp>(
        loc(n), mlir::cast<mlir::TypedAttr>(b_.getFloatAttr(ft, v)));
    return TV{c, t};
  }

  // The field of a distinct type (ADR 0064): `raw#length` of `length`,
  // `raw#fast` of an instance `fast<f32>`. None for any other type.
  std::optional<std::pair<mlir::StringAttr, Type>> distinctField(Type t) {
    auto rt = mlir::dyn_cast_or_null<RecordType>(t);
    if (!rt || types_.isVariant(rt) || rt.getFieldNames().size() != 1)
      return std::nullopt;
    llvm::StringRef f = rt.getFieldNames()[0].getValue();
    llvm::StringRef name = rt.getName();
    if (!f.consume_front("raw#") ||
        !(name == f ||
          (name.starts_with(f) && name.drop_front(f.size()).starts_with("<"))))
      return std::nullopt;
    return std::make_pair(rt.getFieldNames()[0], rt.getFieldTypes()[0]);
  }

  // `u32 l` or `f32 x` of a distinct type over u32 or f32 reads its field,
  // with no function of its own (ADR 0064, section 2). `want` says which
  // kind of field the conversion unwraps.
  std::optional<TV> unwrapDistinct(Location l, const TV &v, bool wantFloat) {
    auto f = distinctField(v.type);
    if (!f ||
        (wantFloat ? !isFloat(f->second) : !mlir::isa<IntType>(f->second)))
      return std::nullopt;
    return TV{create<FieldOp>(l, f->second, v.value, f->first), f->second};
  }

  // `length 5` or `fast x`, a distinct type applied to a value of its
  // underlying type (ADR 0064): the value in its record, built in place of
  // a call of `length#of`, which says no more. So `fast 0.0` is the
  // constant a licensed reduction starts from, as the verifier's
  // order-free rule for loops needs (ADR 0038, step 4). None when `name`
  // is not such a conversion, or has other overloads to choose from.
  std::optional<R> genDistinctMake(const Node &n, const std::string &name,
                                   Type expected) {
    llvm::StringRef base(name);
    if (!base.consume_back("#of") || overloadSet(name).size() != 1)
      return std::nullopt;
    const Node &arg = *n.kids[1];
    if (const sema::Generic *g = types_.generic(base.str())) {
      const Node *body = g->value ? g->value->kids[0].get() : nullptr;
      if (g->params.size() != 1 ||
          (!g->valueTypes.empty() && g->valueTypes[0]) || !body ||
          body->kind != NodeKind::RecordType || body->kids.size() != 1 ||
          body->kids[0]->text != "raw#" + base.str())
        return std::nullopt;
      Type want;
      if (const sema::Instance *in = types_.instanceOf(expected);
          in && in->generic == base && in->args.size() == 1)
        want = in->args[0];
      R v = genExpr(arg, want);
      if (!v)
        return v;
      if (want) {
        v = coerce(*v, want, arg);
        if (!v)
          return v;
      }
      Type rec = types_.instantiate(base.str(), {v->type}, n.loc);
      if (!rec)
        return R(std::nullopt);
      auto rt = mlir::cast<RecordType>(rec);
      return R(TV{
          create<RecordOp>(loc(n), rt, mlir::ValueRange{v->value}).getResult(),
          rec});
    }
    auto f = distinctField(types_.named(base.str()));
    if (!f)
      return std::nullopt;
    R v = genExpr(arg, f->second);
    if (!v)
      return v;
    v = coerce(*v, f->second, arg);
    if (!v)
      return v;
    auto rt = mlir::cast<RecordType>(types_.named(base.str()));
    return R(
        TV{create<RecordOp>(loc(n), rt, mlir::ValueRange{v->value}).getResult(),
           rt});
  }

  // A type whose arithmetic `@fp` licenses (ADR 0012): its record, its
  // float field, and the fast-math flags its operations carry.
  struct FloatLicence {
    RecordType record;
    Type field;
    mlir::arith::FastMathFlags flags;
  };
  std::optional<FloatLicence> floatLicence(Type t) {
    auto rt = mlir::dyn_cast_or_null<RecordType>(t);
    if (!rt || rt.getFieldTypes().size() != 1)
      return std::nullopt;
    unsigned bits = types_.floatLicence(rt.getName().str());
    if (!bits)
      return std::nullopt;
    auto flags = mlir::arith::FastMathFlags::none;
    if (bits & sema::TypeResolver::kReassoc)
      flags = flags | mlir::arith::FastMathFlags::reassoc;
    if (bits & sema::TypeResolver::kContract)
      flags = flags | mlir::arith::FastMathFlags::contract;
    return FloatLicence{rt, rt.getFieldTypes()[0], flags};
  }
  std::optional<FloatLicence> floatLicence(Type a, Type c) {
    if (auto x = floatLicence(a))
      return x;
    return floatLicence(c);
  }

  // A licensed value's float, or a float of its field's type as it is.
  std::optional<TV> licensedOperand(const Node &n, const std::string &op,
                                    const FloatLicence &lic, const TV &v) {
    if (v.type == lic.field)
      return v;
    if (v.type != Type(lic.record)) {
      fail(n, "'" + op + "' needs operands of one type, found " +
                  typeName(v.type) + " with " + typeName(lic.record));
      return std::nullopt;
    }
    Location l = loc(n);
    auto name = lic.record.getFieldNames()[0];
    return TV{create<FieldOp>(l, lic.field, v.value, name), lic.field};
  }

  // `a + b` on values of a licensed type, `fast f32`: one float operation
  // on their fields carrying the type's flags, so the verifier sees the
  // operation itself, as in an `@fp` function, and LLVM's reordering of
  // it is within the bounds proved (ADR 0038, step 4). A literal operand
  // is of the field's type. Comparisons are IEEE's, unlicensed.
  R genLicensedArith(const Node &n, const std::string &op,
                     const FloatLicence &lic, TV a, TV c) {
    auto x = licensedOperand(n, op, lic, a);
    auto y = licensedOperand(n, op, lic, c);
    if (!x || !y)
      return std::nullopt;
    if (isComparison(op))
      return genFloatCmp(n, op, *x, *y);
    auto saved = fpFlags_;
    fpFlags_ = fpFlags_ | lic.flags;
    R v = genFloatArith(n, op, *x, *y);
    fpFlags_ = saved;
    if (!v)
      return v;
    return TV{create<RecordOp>(loc(n), lic.record, mlir::ValueRange{v->value})
                  .getResult(),
              lic.record};
  }

  // `+ - * /` on two floats of one type, each one IEEE operation, unless
  // the function's `@fp` licence lets codegen reorder or fuse it. A
  // contract is the specification, so it is always strict.
  R genFloatArith(const Node &n, const std::string &op, TV a, TV c) {
    if (a.type != c.type)
      return fail(n, "'" + op + "' needs operands of one type, found " +
                         typeName(a.type) + " and " + typeName(c.type) +
                         floatMixHint(a.type, c.type));
    Location l = loc(n);
    auto fm = mlir::arith::FastMathFlagsAttr::get(
        &ctx_,
        contract_ || ghost_ ? mlir::arith::FastMathFlags::none : fpFlags_);
    Value v;
    if (op == "+")
      v = create<mlir::arith::AddFOp>(l, a.value, c.value, fm);
    else if (op == "-")
      v = create<mlir::arith::SubFOp>(l, a.value, c.value, fm);
    else if (op == "*")
      v = create<mlir::arith::MulFOp>(l, a.value, c.value, fm);
    else if (op == "/")
      v = create<mlir::arith::DivFOp>(l, a.value, c.value, fm);
    else
      return fail(n, "'" + op + "' is not defined on " + typeName(a.type) +
                         "; floats have + - * /, negation and comparisons");
    return TV{v, a.type};
  }

  // A comparison of two floats as IEEE 754 defines it: NaN is unordered,
  // so every comparison with it is false except `<>`, and -0.0 = 0.0.
  R genFloatCmp(const Node &n, const std::string &op, TV a, TV c) {
    if (a.type != c.type)
      return fail(n, "'" + op + "' needs operands of one type, found " +
                         typeName(a.type) + " and " + typeName(c.type) +
                         floatMixHint(a.type, c.type));
    using P = mlir::arith::CmpFPredicate;
    P p = op == "="    ? P::OEQ
          : op == "<>" ? P::UNE
          : op == "<"  ? P::OLT
          : op == "<=" ? P::OLE
          : op == ">"  ? P::OGT
                       : P::OGE;
    return TV{create<mlir::arith::CmpFOp>(loc(n), p, a.value, c.value),
              boolType()};
  }

  // What to write when a float meets an integer or a real.
  static std::string floatMixHint(Type a, Type c) {
    Type other = isFloat(a) ? c : a;
    if (mlir::isa<IntType>(other))
      return "; a float literal has a decimal point, such as 2.0, and an "
             "integer converts to a float only explicitly, as in 'f32 n'";
    if (mlir::isa<RealType>(other))
      return "; a real is spec-only, and a float literal in code has the "
             "suffix f32 or f64, such as 0.5f32";
    return "";
  }

  // `+ - *` on `int` and `real`, and `/` on `real`: exact, so there is
  // nothing to overflow (ADR 0036).
  R genExactArith(const Node &n, const std::string &op, TV lhs, TV rhs,
                  const Node &lhsNode, const Node &rhsNode) {
    if (op != "+" && op != "-" && op != "*" && op != "/")
      return fail(n, "'" + op + "' is not defined on " +
                         typeName(isExact(lhs.type) ? lhs.type : rhs.type) +
                         "; int and real have + - * and comparisons, and "
                         "real also has /");
    auto u = unify(lhs, rhs, n, op, lhsNode, rhsNode);
    if (!u) return std::nullopt;
    Type t = u->first.type;
    Value a = u->first.value, c = u->second.value;
    Location l = loc(n);
    Value v;
    if (op == "+") v = create<ExactAddOp>(l, t, a, c);
    else if (op == "-") v = create<ExactSubOp>(l, t, a, c);
    else if (op == "*") v = create<ExactMulOp>(l, t, a, c);
    else if (mlir::isa<RealType>(t)) v = create<ExactDivOp>(l, t, a, c);
    else
      return fail(n, "'/' is not defined on int; convert to real with "
                     "'real x' to divide");
    return TV{v, t};
  }

  // `f32 x` and `f64 x`: an integer as the nearest float (ties to even),
  // or a float of the other width, widened exactly or narrowed to nearest.
  // A float literal is read as the target type directly, so `f32 0.1` is
  // the f32 nearest 0.1, not the f64 nearest it rounded again.
  R genToFloat(const Node &n, const std::string &to, const Node &arg) {
    Type target = types_.builtin(to);
    if (arg.kind == NodeKind::FloatLit ||
        (isLiteral(arg) && arg.kind == NodeKind::Neg &&
         arg.kids[0]->kind == NodeKind::FloatLit))
      return genExpr(arg, target);
    R v = genExpr(arg, Type());
    if (!v)
      return v;
    Location l = loc(n);
    if (auto raw = unwrapDistinct(l, *v, /*wantFloat=*/true))
      v = raw;
    if (v->type == target)
      return v;
    if (mlir::isa<IntType>(v->type))
      return TV{create<IntToFloatOp>(l, target, v->value), target};
    if (isFloat(v->type)) {
      unsigned from = v->type.getIntOrFloatBitWidth();
      if (from < target.getIntOrFloatBitWidth())
        // Without the flags, the only builder that takes (type, value) is
        // the deprecated attribute-list one, which -Werror refuses.
        return TV{create<mlir::arith::ExtFOp>(l, target, v->value,
                                              mlir::arith::FastMathFlagsAttr()),
                  target};
      return TV{create<mlir::arith::TruncFOp>(l, target, v->value), target};
    }
    return fail(arg, "'" + to + "' converts an integer or a float, not " +
                         typeName(v->type));
  }

  // `i32 x` of a float: truncated toward zero, as C's cast does. A goal
  // that `x` is not NaN and that its truncation fits, so the conversion
  // never has C's undefined behaviour. Applied to an integer, a type name
  // is not a conversion: an integer widens implicitly, and narrows where a
  // narrower type is expected, with its goal.
  R genFromFloat(const Node &n, const std::string &to, const Node &arg) {
    R v = genExpr(arg, Type());
    if (!v)
      return v;
    // `u32 l` of a distinct type over an integer: its field, which widens,
    // or narrows with its goal, to the type applied (ADR 0064, section 2).
    if (auto raw = unwrapDistinct(loc(n), *v, /*wantFloat=*/false))
      return coerce(*raw, types_.builtin(to), arg);
    if (!isFloat(v->type))
      return fail(n, "'" + to +
                         " x' converts a float to an integer, but "
                         "this is " +
                         typeName(v->type) +
                         "; an integer "
                         "converts where a " +
                         to +
                         " is expected, as in 'let y "
                         ": " +
                         to + " = x'");
    Type target = types_.builtin(to);
    return TV{create<FloatToIntOp>(loc(n), target, v->value), target};
  }

  // The unsigned integer of a float's width: u32 for f32, u64 for f64.
  Type bitsOf(Type f) {
    return types_.builtin(f.getIntOrFloatBitWidth() == 32 ? "u32" : "u64");
  }

  // `to_bits x`: a float's IEEE 754 encoding, as an unsigned integer of its
  // width. `from_bits u`: the float a u32 or u64 encodes; which one comes
  // from a float expected type, or else from the argument's type.
  R genFloatBits(const Node &n, const std::string &fn, const Node &arg,
                 Type expected) {
    Location l = loc(n);
    if (fn == "to_bits") {
      R v = genExpr(arg, Type());
      if (!v)
        return v;
      if (!isFloat(v->type))
        return fail(arg, "'to_bits' takes an f32 or f64, found " +
                             typeName(v->type));
      Type t = bitsOf(v->type);
      return TV{create<ToBitsOp>(l, t, v->value), t};
    }
    Type ft = isFloat(expected) ? expected : Type();
    R v = genExpr(arg, ft ? bitsOf(ft) : Type());
    if (!v)
      return v;
    if (!ft) {
      if (v->type == types_.builtin("u32"))
        ft = mlir::Float32Type::get(&ctx_);
      else if (v->type == types_.builtin("u64"))
        ft = mlir::Float64Type::get(&ctx_);
      else
        return fail(arg, "'from_bits' takes a u32, for an f32, or a u64, "
                         "for an f64, found " +
                             typeName(v->type) +
                             "; give the result a float type, as in 'let x : "
                             "f32 = from_bits u'");
    }
    R u = coerce(*v, bitsOf(ft), arg);
    if (!u)
      return u;
    return TV{create<FromBitsOp>(l, ft, u->value), ft};
  }

  // `int x` and `real x`: an integer as an exact int or real.
  R genExactConversion(const Node &n, const std::string &to, const Node &arg) {
    Type target = to == "int" ? Type(UnboundedIntType::get(&ctx_))
                              : Type(RealType::get(&ctx_));
    if (isLiteral(arg)) return genExpr(arg, target);
    R v = genExpr(arg, Type());
    if (!v) return v;
    if (v->type == target) return v;
    bool ok = mlir::isa<IntType>(v->type) ||
              (mlir::isa<UnboundedIntType>(v->type) &&
               mlir::isa<RealType>(target));
    if (!ok)
      return fail(arg, "'" + to + "' converts an integer" +
                           std::string(to == "real" ? " or an int" : "") +
                           ", not " + typeName(v->type));
    return TV{create<ExactConvertOp>(loc(n), target, v->value), target};
  }

  R genShift(const Node &n, const std::string &op, TV lhs, TV rhs,
             const Node &lhsNode, Type expected) {
    auto lt = mlir::dyn_cast<IntType>(lhs.type);
    auto rt = mlir::dyn_cast<IntType>(rhs.type);
    if (!lt || !rt)
      return fail(n, "'" + op + "' needs integer operands, found " +
                         typeName(lhs.type) + " and " + typeName(rhs.type));
    if (auto want = mlir::dyn_cast_or_null<IntType>(expected)) {
      IntType j = join(lt, want);
      R l2 = coerce(lhs, j, lhsNode);
      if (!l2) return std::nullopt;
      lhs = *l2;
      lt = j;
    }
    auto mode = OverflowModeAttr::get(&ctx_, arithMode());
    Value v = op == "<<" ? Value(create<ShlOp>(loc(n), lt, lhs.value,
                                               rhs.value, mode))
                         : Value(create<ShrOp>(loc(n), lt, lhs.value,
                                               rhs.value, mode));
    return TV{v, lt};
  }

  // The instance of the generic that owns constructor `name`, when the
  // expected type is one.
  Type instanceFor(const std::string &name, Type expected) {
    const sema::GenericCtor *g = types_.genericCtor(name);
    const sema::Instance *inst = expected ? types_.instanceOf(expected) : nullptr;
    return g && inst && inst->generic == g->generic ? expected : Type();
  }

  // The constructor `name` builds: of its own variant, or of the instance
  // of its generic that the expected type or the payload's type gives.
  const sema::Ctor *ctorFor(const Node &at, const std::string &name,
                            Type expected, std::optional<Type> payload) {
    if (const sema::Ctor *c = types_.ctor(name)) return c;
    const sema::GenericCtor *g = types_.genericCtor(name);
    if (!g) {
      fail(at, "unknown constructor '" + name + "'");
      return nullptr;
    }
    Type variant = instanceFor(name, expected);
    if (!variant) {
      const sema::Generic *gen = types_.generic(g->generic);
      std::map<std::string, Type> bound;
      if (payload && *payload && g->payload &&
          !types_.unify(*g->payload, *payload, gen->params, bound)) {
        fail(at, "cannot tell which " + g->generic + " '" + name +
                     "' builds from a payload of type " + typeName(*payload));
        return nullptr;
      }
      llvm::SmallVector<Type> args;
      for (const std::string &p : gen->params) {
        auto it = bound.find(p);
        if (it == bound.end()) {
          fail(at, "cannot tell which " + g->generic + " '" + name +
                       "' builds: '" + p + "' is unknown; give the type, as "
                       "in 'let r : " + g->generic + " ... = " + name + " ...'");
          return nullptr;
        }
        args.push_back(it->second);
      }
      variant = types_.instantiate(g->generic, args, at.loc);
      if (!variant) return nullptr;
    }
    const sema::Ctor *c = types_.ctorIn(name, variant);
    if (!c) fail(at, "internal error: no constructor '" + name + "' in " +
                         typeName(variant));
    return c;
  }

  // A variant value: its tag, the payload in its constructor's field, and a
  // fixed value in every other payload field, which nothing reads.
  R genCtor(const Node &n, const sema::Ctor &c, std::optional<TV> payload) {
    Location l = loc(n);
    // A recursive variant (ADR 0047) is built by its constructor's name.
    if (auto rec = mlir::dyn_cast<RecType>(c.variant)) {
      llvm::SmallVector<Value> operands;
      if (payload && c.payload) operands.push_back(payload->value);
      return TV{create<RecMakeOp>(l, rec, b_.getStringAttr(c.name), operands)
                    .getResult(),
                rec};
    }
    auto rt = mlir::cast<RecordType>(c.variant);
    llvm::SmallVector<Value> fields;
    for (auto [name, ft] : llvm::zip(rt.getFieldNames(), rt.getFieldTypes())) {
      if (name.getValue() == "tag") {
        fields.push_back(create<ConstantOp>(
            l, ft,
            b_.getIntegerAttr(b_.getIntegerType(kWidth),
                              llvm::APInt(kWidth, c.tag))));
      } else if (name.getValue() == c.name && payload) {
        fields.push_back(payload->value);
      } else {
        Value d = defaultValue(l, ft);
        if (!d)
          return fail(n, "cannot build a value of " + typeName(ft) +
                             " for an unused payload");
        fields.push_back(d);
      }
    }
    return TV{create<RecordOp>(l, rt, fields).getResult(), rt};
  }

  // The tag of the constructor that carries a reference, when `t` is a
  // variant of two constructors, one with no payload and one whose
  // payload is only a function reference, perhaps inside one-field
  // records such as a distinct arrow type (ADR 0071, amendment of
  // 2026-11-28). Such a value crosses the C boundary as one address, zero
  // for the constructor without a payload.
  std::optional<unsigned> oneAddressTag(Type t) {
    std::vector<const sema::Ctor *> ctors = types_.ctorsOf(t);
    if (ctors.size() != 2)
      return std::nullopt;
    const sema::Ctor *some = ctors[0]->payload ? ctors[0] : ctors[1];
    const sema::Ctor *none = some == ctors[0] ? ctors[1] : ctors[0];
    if (none->payload || !some->payload)
      return std::nullopt;
    Type leaf = some->payload;
    while (auto r = mlir::dyn_cast<RecordType>(leaf)) {
      if (r.getFieldTypes().size() != 1 || types_.isVariant(r))
        return std::nullopt;
      leaf = r.getFieldTypes()[0];
    }
    if (!mlir::isa<mlir::FunctionType>(leaf))
      return std::nullopt;
    return some->tag;
  }

  // Where a value of `t` holds an `option` of a reference, as pairs of
  // its tag's leaf, in the order ScalarizeRecords gives a record's leaves,
  // and the tag of the constructor with the reference; null when it holds
  // none. A buffer's elements keep their own layout.
  mlir::DenseI64ArrayAttr oneAddresses(Type t) {
    llvm::SmallVector<int64_t> marks;
    int64_t leaf = 0;
    std::function<void(Type)> walk = [&](Type u) {
      if (auto tag = oneAddressTag(u)) {
        marks.append({leaf, int64_t(*tag)});
        leaf += 2;
        return;
      }
      if (auto r = mlir::dyn_cast<RecordType>(u)) {
        for (Type f : r.getFieldTypes())
          walk(f);
        return;
      }
      llvm::SmallVector<Type> leaves;
      transforms::recordLeaves(u, leaves);
      leaf += leaves.size();
    };
    walk(t);
    if (marks.empty())
      return {};
    return b_.getDenseI64ArrayAttr(marks);
  }

  // A function reference that nothing calls, for an unused payload of a
  // variant (ADR 0071): the address of a private function per type, which
  // returns its result's default. Only the constructor's own payload is
  // ever read, so no call reaches it.
  Value placeholderReference(Location l, mlir::FunctionType ft) {
    std::string symbol =
        "pia$no_function$" + std::to_string(placeholders_.size());
    if (auto it = placeholders_.find(ft.getAsOpaquePointer());
        it != placeholders_.end())
      symbol = it->second;
    else {
      placeholders_[ft.getAsOpaquePointer()] = symbol;
      mlir::OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointToEnd(module_.getBody());
      auto fn = create<mlir::func::FuncOp>(l, symbol, ft);
      fn.setPrivate();
      b_.setInsertionPointToStart(fn.addEntryBlock());
      llvm::SmallVector<Value> rets;
      for (Type r : ft.getResults())
        rets.push_back(defaultValue(l, r));
      create<mlir::func::ReturnOp>(l, rets);
    }
    return create<mlir::func::ConstantOp>(
               l, ft, mlir::FlatSymbolRefAttr::get(b_.getContext(), symbol))
        .getResult();
  }

  // Some value of `t`: its lowest integer, false, an empty slice, an
  // arbitrary spec-only value, or a record of those.
  Value defaultValue(Location l, Type t) {
    if (auto it = mlir::dyn_cast<IntType>(t)) {
      llvm::APInt v = it.contains(llvm::APInt(kWidth, 0))
                          ? llvm::APInt(kWidth, 0)
                          : it.getLo().sextOrTrunc(kWidth);
      return create<ConstantOp>(
          l, it, b_.getIntegerAttr(b_.getIntegerType(kWidth), v));
    }
    if (isBool(t)) return boolConst(l, false);
    // A spec-only `int`, such as a block's owner (ADR 0041): 0, exactly.
    if (mlir::isa<UnboundedIntType>(t)) {
      llvm::APInt zero(kWidth, 0);
      Type z = IntType::get(&ctx_, zero, zero);
      Value c = create<ConstantOp>(
          l, z, b_.getIntegerAttr(b_.getIntegerType(kWidth), zero));
      return create<ExactConvertOp>(l, t, c);
    }
    // A theory's sort or a real, such as an allocator's spec-only heap: a
    // value the verifier knows nothing of, since nothing reads it, and
    // codegen erases it.
    if (mlir::isa<SortType, RealType>(t))
      return create<ArbitraryOp>(l, t).getResult();
    if (auto st = mlir::dyn_cast<SliceType>(t))
      return create<EmptyOp>(l, st).getResult();
    if (auto ft = mlir::dyn_cast<mlir::FunctionType>(t))
      return placeholderReference(l, ft);
    // An array of integers: constant data of each element's default.
    if (auto at = mlir::dyn_cast<ArrayType>(t)) {
      Type et = at.getElementType();
      llvm::SmallVector<mlir::Attribute> values;
      llvm::APInt v(kWidth, 0);
      if (auto it = mlir::dyn_cast<IntType>(et)) {
        if (!it.contains(v)) v = it.getLo().sextOrTrunc(kWidth);
      } else if (isBool(et)) {
        // Constant data holds integers; zeroed storage is every `false`.
        return create<RegionOp>(l, at).getResult();
      } else {
        return Value();
      }
      for (uint64_t i = 0; i < at.getLength(); ++i)
        values.push_back(b_.getIntegerAttr(b_.getIntegerType(kWidth), v));
      return create<ConstArrayOp>(l, at, b_.getArrayAttr(values),
                                  mlir::StringAttr()).getResult();
    }
    if (auto rt = mlir::dyn_cast<RecordType>(t)) {
      llvm::SmallVector<Value> fields;
      for (Type ft : rt.getFieldTypes()) {
        Value d = defaultValue(l, ft);
        if (!d) return Value();
        fields.push_back(d);
      }
      return create<RecordOp>(l, rt, fields).getResult();
    }
    // A recursive value (ADR 0047): a constructor that needs no value of
    // the type, which inhabitation guarantees, such as `Leaf`, or one
    // whose payload has a default without one, such as an empty vec.
    if (auto rec = mlir::dyn_cast<RecType>(t)) {
      if (!defaulting_.insert(t).second) return Value();
      Value out;
      for (const sema::Ctor *c : types_.ctorsOf(rec)) {
        llvm::SmallVector<Value> payload;
        if (c->payload) {
          Value d = defaultValue(l, c->payload);
          if (!d) continue;
          payload.push_back(d);
        }
        out = create<RecMakeOp>(l, rec, b_.getStringAttr(c->name), payload)
                  .getResult();
        break;
      }
      defaulting_.erase(t);
      return out;
    }
    return Value();
  }
  // The recursive types defaultValue is making a value of.
  llvm::DenseSet<Type> defaulting_;

  // `match e with | C x -> a | D -> b | _ -> c` on a variant. It becomes a
  // chain of `if`s on the tag, each arm binding its payload, so carried
  // mutable locals and result types work as they do for `if`. The arms must
  // cover every constructor, and none may be redundant.
  R genMatch(const Node &n, Type expected) {
    lastEmptied_ = {};
    // A named scrutinee may have parts moved out already: its pattern
    // checks the parts it takes (genRecordMatch).
    std::vector<std::string> path;
    bool saved = matchSource_;
    matchSource_ = placeOf(*n.kids[0], path) != nullptr;
    R s = genExpr(*n.kids[0], Type());
    matchSource_ = saved;
    if (!s) return s;
    // A match on `take b d` or `consume b`: `b` is emptied in the `Ok`
    // arms only.
    BindingPtr emptied;
    if (lastEmptied_.first)
      for (const syntax::NodePtr &k : n.kids[0]->kids)
        if (k.get() == lastEmptied_.second)
          emptied = lastEmptied_.first;
    lastEmptied_ = {};
    if (auto rt = mlir::dyn_cast<RecordType>(s->type);
        rt && !types_.isVariant(rt))
      return genRecordMatch(n, *s, rt, expected);
    if (!types_.isVariant(s->type))
      return fail(*n.kids[0], "'match' on " + typeName(s->type) +
                                  " is not supported yet; it works on "
                                  "variants");
    std::vector<const sema::Ctor *> ctors = types_.ctorsOf(s->type);
    std::string hidden = "#match" + std::to_string(matchCounter_++);
    // Matching a value this function only borrows binds its payload as a
    // borrow: the caller still owns it, so the arm must not drop it
    // (#1241).
    bool borrowedSource = false;
    if (!contract_ && !ghost_) {
      std::vector<std::string> p;
      if (BindingPtr root = placeOf(*n.kids[0], p))
        borrowedSource =
            !root->refMode.empty() || root->borrowedPart ||
            (root->isParam && !sema::hasModifier(root->modifiers, "moved"));
    }

    // Each arm: the constructor it tests (null for a catch-all) and the name
    // it binds (empty for none, or `_`).
    struct ArmInfo {
      const sema::Ctor *ctor = nullptr;
      std::string bind;
      std::string as;  // `p as x` binds `x` to the whole value
      syntax::SourceLoc asAt;
      const Node *contracts = nullptr;  // `requires` and `ensures` (ADR 0035)
      const Node *body = nullptr;
      const Node *at = nullptr;
      // A record or tuple pattern on the payload, `Ok (e, found)`, which
      // takes apart the payload bound to `bind` (ADR 0112).
      const Node *payloadPattern = nullptr;
      // "borrowed" when `Some (borrowed x)` binds the payload as a ref to
      // the matched value in place.
      std::string mode;
    };
    std::vector<ArmInfo> arms;
    std::set<std::string> covered;
    bool catchAll = false;
    for (size_t i = 1; i < n.kids.size(); ++i) {
      const Node &arm = *n.kids[i];
      const Node &pat = corePattern(*arm.kids[0]);
      ArmInfo a;
      if (arm.kids.size() > 2) a.contracts = arm.kids[2].get();
      if (arm.kids[0]->kind == NodeKind::PAs) {
        a.as = arm.kids[0]->text;
        a.asAt = arm.kids[0]->loc;
      }
      a.body = arm.kids[1].get();
      a.at = &pat;
      if (catchAll)
        return fail(pat, "this arm is never reached: an earlier arm "
                         "matches everything");
      if (pat.kind == NodeKind::PVar && !types_.isCtorName(pat.text)) {
        if (pat.flags == "borrowed" || pat.flags == "inout")
          return fail(pat, "a '" + pat.flags +
                               "' binder on a variant is "
                               "not supported yet; bind it by value, or "
                               "'moved'");
        catchAll = true;
        if (pat.text != "_") a.bind = pat.text;
        else if (a.as.empty())
          for (const sema::Ctor *c : ctors)
            if (!covered.count(c->name) && c->payload && isLinear(c->payload))
              return fail(pat, "this arm drops the @linear payload of '" +
                                   c->name + "'; match '" + c->name +
                                   "' with a name and consume it");
      } else if (pat.kind == NodeKind::PVar ||
                 (pat.kind == NodeKind::PCtor)) {
        const sema::Ctor *c = types_.ctorIn(pat.text, s->type);
        if (!c && !types_.isCtorName(pat.text))
          return fail(pat, "unknown constructor '" + pat.text + "'");
        if (!c) {
          if (const sema::Ctor *other = types_.ctor(pat.text))
            return fail(pat, "'" + pat.text + "' is a constructor of " +
                                 typeName(other->variant) + ", not of " +
                                 typeName(s->type));
          return fail(pat, "'" + pat.text + "' is not a constructor of " +
                               typeName(s->type));
        }
        if (covered.count(c->name))
          return fail(pat, "'" + c->name + "' is already matched by an "
                           "earlier arm");
        size_t subs = pat.kind == NodeKind::PCtor ? pat.kids.size() : 0;
        // `Ok ()` matches a constructor whose payload is unit.
        bool unitSub = subs == 1 && !c->payload &&
                       pat.kids[0]->kind == NodeKind::PLit &&
                       pat.kids[0]->text == "()";
        if (subs > (c->payload || unitSub ? 1u : 0u))
          return fail(pat, "'" + c->name + "' has " +
                               (c->payload ? "one payload" : "no payload"));
        if (subs == 1 && !unitSub) {
          const Node &sub = *pat.kids[0];
          // A constructor that is its variant's only one matches every
          // payload, as `OutOfMemory` does in `Err OutOfMemory`.
          bool only = sub.kind == NodeKind::PVar &&
                      types_.ctorIn(sub.text, c->payload) &&
                      types_.ctorsOf(c->payload).size() == 1;
          if (sub.kind == NodeKind::PRecord || sub.kind == NodeKind::PTyped) {
            a.bind = "#pat" + std::to_string(matchCounter_++);
            a.payloadPattern = &sub;
            covered.insert(c->name);
            a.ctor = c;
            arms.push_back(a);
            continue;
          }
          if (sub.kind == NodeKind::PVar && sub.flags == "inout")
            return fail(sub, "an 'inout' binder on a payload is not "
                             "supported yet; bind it by value, 'moved' or "
                             "'borrowed'");
          if (sub.kind == NodeKind::PVar && sub.flags == "borrowed")
            a.mode = "borrowed";
          if (!only && (sub.kind != NodeKind::PVar ||
                        types_.isCtorName(sub.text)))
            return fail(sub, "only a name, '_' or a variant's only "
                             "constructor can match a payload for now");
          if (!only && sub.text != "_") a.bind = sub.text;
          if (!only && sub.text == "_" && a.as.empty() && isLinear(c->payload))
            return fail(sub, "'_' drops this @linear payload; bind it with a "
                             "name and consume it");
        }
        covered.insert(c->name);
        a.ctor = c;
      } else {
        return fail(pat, "this pattern is not supported yet; match a "
                         "constructor, a name or '_'");
      }
      arms.push_back(a);
    }
    // A `borrowed` payload binder (ADR 0112, section 2) refers to the
    // payload in place: a loan of the matched value, which must be a named
    // value or a field of one, and which the match then leaves whole.
    std::vector<std::string> refBase;
    BindingPtr refRoot;
    {
      bool refs = false, moves = false;
      for (const ArmInfo &a : arms) {
        if (!a.mode.empty())
          refs = true;
        else if (!a.bind.empty() && a.ctor && a.ctor->payload &&
                 owning(a.ctor->payload))
          moves = true;
      }
      if (refs && !contract_ && !ghost_) {
        refRoot = placeOf(*n.kids[0], refBase);
        for (const ArmInfo &a : arms)
          if (!a.mode.empty() && !refRoot)
            return fail(*a.at, "'" + a.bind +
                                   "' is bound 'borrowed', a ref to the "
                                   "matched value's payload in place, but "
                                   "that value is a temporary; bind it with "
                                   "'let' first, or bind '" +
                                   a.bind + "' by value");
        if (moves)
          return fail(n, "a 'match' that both refers to a payload and "
                         "moves one out is not supported yet; bind every "
                         "payload 'borrowed', or none");
        unconsume(*n.kids[0]);
      }
    }
    if (!catchAll) {
      std::string missing;
      for (const sema::Ctor *c : ctors)
        if (!covered.count(c->name))
          missing += (missing.empty() ? "" : ", ") + c->name;
      if (!missing.empty())
        return fail(n, "the match does not cover " + missing +
                           "; add an arm for each, or '_'");
    } else if (covered.size() == ctors.size()) {
      return fail(*arms.back().at, "this arm is never reached: the arms "
                                   "before it cover every constructor");
    }

    // The chain, built as syntax over the hidden name: the last arm needs
    // no test, since the arms are exhaustive.
    syntax::SourceLoc at = n.loc;
    auto hiddenName = [&]() {
      return syntax::makeNode(NodeKind::Name, at, hidden);
    };
    auto letIn = [&](const std::string &name, syntax::SourceLoc l,
                     syntax::NodePtr value, syntax::NodePtr body) {
      auto let = syntax::makeNode(NodeKind::LetIn, l, name);
      madeLets_.insert(let.get());
      if (borrowedSource)
        borrowedLets_.insert(let.get());
      let->add(syntax::makeNode(NodeKind::Params, l));
      let->add(syntax::makeNode(NodeKind::None, l));
      let->add(syntax::makeNode(NodeKind::Contracts, l));
      let->add(std::move(value));
      let->add(std::move(body));
      return let;
    };
    bool tail = !frames_.empty() && frames_.back().tails.count(&n);
    auto armBody = [&](const ArmInfo &a) -> syntax::NodePtr {
      syntax::NodePtr body = syntax::clone(*a.body);
      if (a.contracts) body = withArmContracts(*a.contracts, std::move(body));
      // An arm of a match that ends its scope ends it too, so a `?` there
      // can end it as well.
      if (tail) addTails(*body);
      if (a.payloadPattern) {
        auto m = syntax::makeNode(NodeKind::Match, a.payloadPattern->loc);
        m->flags = "let";
        m->add(syntax::makeNode(NodeKind::Name, a.payloadPattern->loc, a.bind));
        auto arm = syntax::makeNode(NodeKind::Arm, a.payloadPattern->loc);
        arm->add(syntax::clone(*a.payloadPattern));
        arm->add(std::move(body));
        m->add(std::move(arm));
        body = std::move(m);
      }
      if (!a.bind.empty()) {
        syntax::NodePtr value;
        if (a.ctor) {
          value = syntax::makeNode(NodeKind::Apply, a.at->loc);
          auto fn = syntax::makeNode(NodeKind::Name, a.at->loc, "#payload");
          fn->flags = "prelude";
          value->add(std::move(fn));
          value->add(hiddenName());
          value->add(
              syntax::makeNode(NodeKind::Name, a.at->loc, a.ctor->name));
        } else {
          value = hiddenName();
        }
        body = letIn(a.bind, a.at->loc, std::move(value), std::move(body));
        if (!a.mode.empty() && refRoot)
          refLets_[body.get()] = {refRoot, refBase, a.mode, n.kids[0].get()};
      }
      if (!a.as.empty())
        body = letIn(a.as, a.asAt, hiddenName(), std::move(body));
      if (emptied && a.ctor && a.ctor->name == "Err")
        unmoveAt_[body.get()] = emptied;
      return body;
    };
    syntax::NodePtr chain = armBody(arms.back());
    for (size_t i = arms.size() - 1; i-- > 0;) {
      auto test = syntax::makeNode(NodeKind::Apply, arms[i].at->loc);
      auto fn = syntax::makeNode(NodeKind::Name, arms[i].at->loc, "#is");
      fn->flags = "prelude";
      test->add(std::move(fn));
      test->add(hiddenName());
      test->add(syntax::makeNode(NodeKind::Name, arms[i].at->loc,
                                 arms[i].ctor->name));
      auto ifNode = syntax::makeNode(NodeKind::If, arms[i].at->loc);
      ifNode->add(std::move(test));
      ifNode->add(armBody(arms[i]));
      ifNode->add(std::move(chain));
      chain = std::move(ifNode);
    }
    pushScope();
    {
      BindingPtr h = bind(hidden, s->value, s->type, false);
      h->lenders = lendersOf(*n.kids[0]);
      h->writable = writable(*n.kids[0]);
    }
    R r = genExpr(*chain, expected);
    popScope();
    passLenders(n, *chain);
    matchTrees_.push_back(std::move(chain));  // diagnostics may point into it
    return r;
  }

  // `match r with | { a; b = x } -> e` on a record: binds its fields, as
  // `let a = r.a in let x = r.b in e`. Matching consumes `r`, so this is
  // how a @linear record is finally taken apart (#56). A tuple is the record
  // whose fields are `_0`, `_1`, ... (ADR 0112), so `let a, b = t in e` and
  // `| (0, y) -> e` come here too: a field's pattern may be a name, `_`, a
  // typed name, a nested record or tuple, or, when a later arm matches
  // every value, a literal, which the arm tests.
  R genRecordMatch(const Node &n, const TV &s, RecordType rt, Type expected) {
    std::string hidden = "#match" + std::to_string(matchCounter_++);
    struct ArmShape {
      std::vector<RecordBind> binds;
      std::vector<std::pair<std::vector<std::string>, const Node *>>
          tests; // field path, literal
      const Node *arm = nullptr;
    };
    std::vector<ArmShape> shapes;
    for (size_t k = 1; k < n.kids.size(); ++k) {
      const Node &arm = *n.kids[k];
      if (arm.kids.size() > 2 && !arm.kids[2]->kids.empty())
        return fail(*arm.kids[2], "arm contracts on a record 'match' are not "
                                  "supported yet");
      ArmShape shape;
      shape.arm = &arm;
      if (!recordPattern(*arm.kids[0], rt, {}, /*top=*/true, shape.binds,
                         shape.tests))
        return std::nullopt;
      if (!shapes.empty() && shapes.back().tests.empty())
        return fail(*arm.kids[0], "this arm is never reached: an earlier arm "
                                  "matches every value");
      shapes.push_back(std::move(shape));
    }
    if (!shapes.back().tests.empty())
      return fail(n, "the match does not cover every value of " + typeName(rt) +
                         "; end it with an arm that matches "
                         "every value, such as '_'");
    // Binder modes (ADR 0112, section 2): what each binder consumes out of
    // the matched value, or refers to in place.
    std::vector<std::string> base;
    BindingPtr root = contract_ || ghost_ ? nullptr : placeOf(*n.kids[0], base);
    auto isRef = [](const RecordBind &b) {
      return b.mode == "borrowed" || b.mode == "inout";
    };
    auto consumes = [&](const RecordBind &b) {
      return !isRef(b) && owning(b.elem);
    };
    auto full = [&](const RecordBind &b) {
      std::vector<std::string> p = base;
      p.insert(p.end(), b.path.begin(), b.path.end());
      return p;
    };
    bool refs = false, moves = false, whole = false;
    for (const ArmShape &shape : shapes)
      for (const RecordBind &b : shape.binds) {
        if (contract_ || ghost_)
          break;
        if (isRef(b)) {
          refs = true;
          if (!root)
            return failAt(b.at, "'" + b.name + "' is bound '" + b.mode +
                                    "', a ref to the matched value in place, "
                                    "but that value is a temporary, which "
                                    "ends at 'in'; bind it with 'let' first, "
                                    "or bind '" +
                                    b.name + "' by value");
          if (b.mode == "inout" && !root->isMutable && !writableValue(*root))
            return failAt(b.at, "'" + b.name +
                                    "' is bound 'inout', so its "
                                    "writes go back into '" +
                                    root->name +
                                    "', which cannot be written; make it "
                                    "'mutable', or take it 'inout'");
          if (b.mode == "inout" && (!base.empty() || b.path.size() > 1))
            return failAt(b.at, "an 'inout' binder takes an element of a "
                                "named value for now; bind the value that "
                                "holds this one 'inout' first, and take that "
                                "apart");
        }
        if (!consumes(b))
          continue;
        moves = true;
        if (full(b).empty())
          whole = true;
        // An `inout` parameter may be taken apart if it is put back whole
        // before every exit, which the function's end checks.
        if (root && root->isParam &&
            !sema::hasModifier(root->modifiers, "moved") &&
            !sema::hasModifier(root->modifiers, "inout"))
          return failAt(b.at, "'" + root->name +
                                  "' is borrowed by this "
                                  "function, so '" +
                                  b.name +
                                  "' cannot "
                                  "take " +
                                  typeName(b.elem) +
                                  " out of it; "
                                  "bind it 'borrowed', or take '" +
                                  root->name + "' as 'moved'");
      }
    if (refs && moves && shapes.size() > 1)
      return fail(n, "a 'match' with several arms that both refers to and "
                     "moves parts of its value is not supported yet; take "
                     "the value apart with 'let' first");
    // Matching a value marked @linear, or one with a `drop`, releases it
    // whole, so its drop does not run, unless a ref keeps it.
    bool release = (markedLinear(rt) || hasDrop(rt)) && !refs;
    if (root) {
      for (const ArmShape &shape : shapes) {
        for (const RecordBind &b : shape.binds)
          if (!wholeUsable(root, full(b), *n.kids[0]))
            return std::nullopt;
        for (auto &[path, lit] : shape.tests) {
          std::vector<std::string> p = base;
          p.insert(p.end(), path.begin(), path.end());
          if (!wholeUsable(root, p, *n.kids[0]))
            return std::nullopt;
        }
      }
      if (!whole && (refs || (shapes.size() == 1 && !release)))
        unconsume(*n.kids[0]);
      if (!whole && shapes.size() == 1 && !release)
        for (const RecordBind &b : shapes[0].binds)
          if (consumes(b))
            moved_[part(root, full(b))] = Move{b.at,  "moved out by a pattern",
                                               false, n.kids[0].get(),
                                               false, loopDepth_};
    }
    auto fieldPath = [&](const std::vector<std::string> &path,
                         syntax::SourceLoc l) {
      syntax::NodePtr e = syntax::makeNode(NodeKind::Name, l, hidden);
      for (const std::string &f : path) {
        auto fld = syntax::makeNode(NodeKind::Field, l, f);
        fld->add(std::move(e));
        e = std::move(fld);
      }
      return e;
    };
    bool tail = !frames_.empty() && frames_.back().tails.count(&n);
    auto armBody = [&](const ArmShape &shape) {
      syntax::NodePtr body = syntax::clone(*shape.arm->kids[1]);
      if (tail)
        addTails(*body);
      for (auto it = shape.binds.rbegin(); it != shape.binds.rend(); ++it) {
        auto let = syntax::makeNode(NodeKind::LetIn, it->at, it->name);
        madeLets_.insert(let.get());
        if (isRef(*it) && root)
          refLets_[let.get()] = {root, full(*it), it->mode, n.kids[0].get()};
        let->add(syntax::makeNode(NodeKind::Params, it->at));
        if (it->type) {
          auto ret = syntax::makeNode(NodeKind::RetAnnot, it->at);
          auto annot = syntax::makeNode(NodeKind::Annot, it->at);
          annot->add(syntax::makeNode(NodeKind::Modifiers, it->at));
          annot->add(syntax::clone(*it->type));
          annot->add(syntax::makeNode(NodeKind::None, it->at));
          ret->add(std::move(annot));
          ret->add(syntax::makeNode(NodeKind::Attrs, it->at));
          let->add(std::move(ret));
        } else {
          let->add(syntax::makeNode(NodeKind::None, it->at));
        }
        let->add(syntax::makeNode(NodeKind::Contracts, it->at));
        let->add(it->path.empty()
                     ? syntax::makeNode(NodeKind::Name, it->at, hidden)
                     : fieldPath(it->path, it->at));
        let->add(std::move(body));
        body = std::move(let);
      }
      return body;
    };
    syntax::NodePtr chain = armBody(shapes.back());
    for (size_t k = shapes.size() - 1; k-- > 0;) {
      syntax::NodePtr test;
      for (auto &[field, lit] : shapes[k].tests) {
        auto eq = syntax::makeNode(NodeKind::Apply, lit->loc);
        auto fn = syntax::makeNode(NodeKind::Name, lit->loc, "eq");
        fn->flags = "prelude";
        eq->add(std::move(fn));
        eq->add(fieldPath(field, lit->loc));
        eq->add(literalOf(*lit));
        if (!test) {
          test = std::move(eq);
          continue;
        }
        auto both = syntax::makeNode(NodeKind::Apply, lit->loc);
        auto andFn = syntax::makeNode(NodeKind::Name, lit->loc, "and");
        andFn->flags = "prelude";
        both->add(std::move(andFn));
        both->add(std::move(test));
        both->add(std::move(eq));
        test = std::move(both);
      }
      auto ifNode = syntax::makeNode(NodeKind::If, shapes[k].arm->loc);
      ifNode->add(std::move(test));
      ifNode->add(armBody(shapes[k]));
      ifNode->add(std::move(chain));
      chain = std::move(ifNode);
    }
    if (!frames_.empty() && frames_.back().tails.count(&n))
      addTails(*chain);
    const Node &body = *chain;
    matchTrees_.push_back(std::move(chain)); // diagnostics may point into it
    pushScope();
    {
      BindingPtr h = bind(hidden, s.value, s.type, false);
      h->lenders = lendersOf(*n.kids[0]);
      h->taken = ownsSlices(s.type);
      // Taken apart, a lease's slices are the arm's alone, and its type
      // lends them `mutable`, so they may be written.
      h->writable = writable(*n.kids[0]) || h->taken;
    }
    if (auto mk = entryCall(*n.kids[0]))
      tupleSpots_[hidden] = *mk;
    R r = genExpr(body, expected);
    popScope();
    passLenders(n, body);
    return r;
  }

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

  // That `rt` has no field `name`, or for a tuple, no element `_N`.
  std::string noField(RecordType rt, const std::string &name) {
    if (rt.getName().contains("__pia_tuple") && name.size() > 1 &&
        name[0] == '_')
      return typeName(rt) + " has no element " + name.substr(1) + "; it has " +
             std::to_string(rt.getFieldNames().size());
    return typeName(rt) + " has no field '" + name + "'";
  }

  // The literal a pattern compares with, as an expression.
  static syntax::NodePtr literalOf(const Node &lit) {
    const std::string &t = lit.text;
    if (t == "()")
      return syntax::makeNode(NodeKind::Unit, lit.loc);
    if (t == "true" || t == "false")
      return syntax::makeNode(NodeKind::BoolLit, lit.loc, t);
    if (!t.empty() && t[0] == '"')
      return syntax::makeNode(NodeKind::StringLit, lit.loc, t);
    return syntax::makeNode(NodeKind::IntLit, lit.loc, t);
  }

  // Walks a record pattern `p` against the record type `rt`, at `path` from
  // the matched value: each name it binds, and each literal it tests. False
  // after an error.
  bool recordPattern(
      const Node &p, RecordType rt, std::vector<std::string> path, bool top,
      std::vector<RecordBind> &binds,
      std::vector<std::pair<std::vector<std::string>, const Node *>> &tests) {
    const Node *pat = &p;
    const Node *type = nullptr;
    if (pat->kind == NodeKind::PTyped) {
      type = pat->kids[1].get();
      pat = pat->kids[0].get();
    }
    if (pat->kind == NodeKind::PVar && !types_.isCtorName(pat->text)) {
      if (pat->text == "_") {
        if (isLinear(rt)) {
          fail(*pat, "'_' drops this @linear value; bind its fields "
                     "and consume the @linear ones");
          return false;
        }
        return true;
      }
      binds.push_back({pat->text, path, type, pat->loc, pat->flags, rt});
      return true;
    }
    if (pat->kind != NodeKind::PRecord) {
      fail(*pat, top ? "a record is matched by '{ a; b = x }', a tuple by "
                       "'(a, b)', or either by a name or '_'"
                     : "this pattern is not supported in a record or tuple "
                       "yet; match a name, '_', a literal, or a record or "
                       "tuple of those");
      return false;
    }
    bool tuple = pat->flags == "tuple";
    // How a message names a field: "element 0" of a tuple, "'at'" of a
    // record.
    auto which = [&](const std::string &f) {
      return tuple ? "element " + f.substr(1) : "the field '" + f + "'";
    };
    if (tuple && pat->kids.size() != rt.getFieldNames().size()) {
      fail(*pat, "this pattern takes " + std::to_string(pat->kids.size()) +
                     " elements apart, but " + typeName(rt) + " has " +
                     std::to_string(rt.getFieldNames().size()));
      return false;
    }
    std::set<std::string> seen;
    for (const syntax::NodePtr &f : pat->kids) {
      std::optional<unsigned> i = rt.fieldIndex(f->text);
      if (!i) {
        fail(*f, tuple ? typeName(rt) + " is not a tuple"
                       : typeName(rt) + " has no field '" + f->text + "'");
        return false;
      }
      if (!seen.insert(f->text).second) {
        fail(*f, "'" + f->text + "' is already matched");
        return false;
      }
      Type ft = rt.getFieldTypes()[*i];
      std::vector<std::string> sub = path;
      sub.push_back(f->text);
      if (f->kids.empty() || f->kids[0]->kind == NodeKind::None) {
        binds.push_back({f->text, sub, nullptr, f->loc, "", ft});
        continue;
      }
      const Node &sp = *f->kids[0];
      if (sp.kind == NodeKind::PLit) {
        tests.emplace_back(sub, &sp);
        continue;
      }
      const Node &core = sp.kind == NodeKind::PTyped ? *sp.kids[0] : sp;
      const Node *subType =
          sp.kind == NodeKind::PTyped ? sp.kids[1].get() : nullptr;
      if (core.kind == NodeKind::PVar && !types_.isCtorName(core.text)) {
        if (core.text != "_") {
          binds.push_back({core.text, sub, subType, core.loc, core.flags, ft});
          continue;
        }
        if (isLinear(ft)) {
          fail(*f, "'_' drops " + which(f->text) +
                       ", which is @linear; bind it and consume it");
          return false;
        }
        continue;
      }
      if (core.kind == NodeKind::PRecord) {
        auto inner = mlir::dyn_cast<RecordType>(ft);
        if (!inner || types_.isVariant(inner)) {
          fail(core,
               (tuple ? "element " + f->text.substr(1) : "'" + f->text + "'") +
                   " is " + typeName(ft) + ", not a record or tuple");
          return false;
        }
        if (!recordPattern(core, inner, sub, false, binds, tests))
          return false;
        continue;
      }
      fail(core, "this pattern is not supported in a record or tuple yet; "
                 "match a name, '_', a literal, or a record or tuple of "
                 "those");
      return false;
    }
    // A record pattern names every field, or says with `; _` that it
    // leaves the rest, so a field added later finds every pattern that
    // meant to see them all (ADR 0112, section 2). Spec fields are not
    // read by code, so a pattern need not name them.
    for (auto [j, field] : llvm::enumerate(rt.getFieldNames())) {
      std::string name = field.getValue().str();
      if (seen.count(name))
        continue;
      if (isLinear(rt.getFieldTypes()[j])) {
        fail(*pat, "this pattern drops " + which(name) +
                       ", which is @linear; bind it and consume it");
        return false;
      }
      if (!tuple && pat->flags != "rest" && !rt.isSpecField(j)) {
        fail(*pat, "this pattern does not name the field '" + name + "' of " +
                       typeName(rt) +
                       "; name it, or end the "
                       "pattern with '; _' to leave the other fields");
        return false;
      }
    }
    return true;
  }

  // `body` of an `inout` binder `name`, with `back`, the write into its
  // source, deferred to the end of the statements up to its last use at
  // the top of `body`'s sequence: so the source may be read again after
  // that, and every exit before it, such as a `?`, writes back too.
  static syntax::NodePtr writtenBack(const Node &body, const Node &back,
                                     const std::string &name) {
    auto mentions = [&](const Node &n) {
      return firstNode(n, [&](const Node &k) {
               return k.kind == NodeKind::Name && k.text == name;
             }) != nullptr;
    };
    // Splits the sequence `n` into the statements up to the last use and
    // the rest, if any.
    std::function<std::pair<syntax::NodePtr, syntax::NodePtr>(const Node &)>
        split =
            [&](const Node &n) -> std::pair<syntax::NodePtr, syntax::NodePtr> {
      if (n.kind != NodeKind::Sequence || n.kids.size() != 2 ||
          n.kids[0]->kind == NodeKind::Defer)
        return {syntax::clone(n), nullptr};
      if (!mentions(*n.kids[1]))
        return {syntax::clone(*n.kids[0]), syntax::clone(*n.kids[1])};
      auto [region, rest] = split(*n.kids[1]);
      auto seq = syntax::makeNode(NodeKind::Sequence, n.loc);
      seq->add(syntax::clone(*n.kids[0]));
      seq->add(std::move(region));
      return {std::move(seq), std::move(rest)};
    };
    auto [region, rest] = split(body);
    auto defer = syntax::makeNode(NodeKind::Defer, back.loc);
    defer->add(syntax::clone(back));
    auto inner = syntax::makeNode(NodeKind::Sequence, body.loc);
    inner->add(std::move(defer));
    inner->add(std::move(region));
    if (!rest)
      return inner;
    auto seq = syntax::makeNode(NodeKind::Sequence, body.loc);
    seq->add(std::move(inner));
    seq->add(std::move(rest));
    return seq;
  }

  // An arm's contracts (ADR 0035) as assertions: each `requires` is proved
  // for every value that reaches the arm, before its body, and each
  // `ensures` of the arm's value, named `result` there.
  syntax::NodePtr withArmContracts(const Node &contracts,
                                   syntax::NodePtr body) {
    syntax::SourceLoc at = contracts.loc;
    std::string value = "#arm" + std::to_string(matchCounter_++);
    std::vector<const Node *> ensures;
    for (const syntax::NodePtr &c : contracts.kids)
      if (c->kind == NodeKind::Ensures) ensures.push_back(c.get());
    if (!ensures.empty()) {
      syntax::NodePtr rest = syntax::makeNode(NodeKind::Name, at, value);
      for (auto it = ensures.rbegin(); it != ensures.rend(); ++it) {
        auto assert = syntax::makeNode(NodeKind::Assert, (*it)->loc);
        assert->add(renamed(*(*it)->kids[0], "result", value));
        auto seq = syntax::makeNode(NodeKind::Sequence, (*it)->loc);
        seq->add(std::move(assert));
        seq->add(std::move(rest));
        rest = std::move(seq);
      }
      auto let = syntax::makeNode(NodeKind::LetIn, at, value);
      madeLets_.insert(let.get());
      let->add(syntax::makeNode(NodeKind::Params, at));
      let->add(syntax::makeNode(NodeKind::None, at));
      let->add(syntax::makeNode(NodeKind::Contracts, at));
      let->add(std::move(body));
      let->add(std::move(rest));
      body = std::move(let);
    }
    for (size_t i = contracts.kids.size(); i-- > 0;) {
      const Node &c = *contracts.kids[i];
      if (c.kind != NodeKind::Requires) continue;
      auto assert = syntax::makeNode(NodeKind::Assert, c.loc);
      assert->add(syntax::clone(*c.kids[0]));
      auto seq = syntax::makeNode(NodeKind::Sequence, c.loc);
      seq->add(std::move(assert));
      seq->add(std::move(body));
      body = std::move(seq);
    }
    return body;
  }

  // A copy of `n` with the name `from` spelled `to`.
  static syntax::NodePtr renamed(const Node &n, const std::string &from,
                                 const std::string &to) {
    syntax::NodePtr c = syntax::clone(n);
    syntax::preorder(*c, [&](Node &x) {
      if (x.kind == NodeKind::Name && x.text == from)
        x.text = to;
      return true;
    });
    return c;
  }

  // `#is s C` and `#payload s C`, which only `match` produces.
  R genMatchBuiltin(const Node &n) {
    BindingPtr b = lookup(n.kids[1]->text);
    const sema::Ctor *c = b ? types_.ctorIn(n.kids[2]->text, b->type) : nullptr;
    if (!b || !c) return fail(n, "internal error in 'match'");
    Location l = loc(n);
    if (auto rec = mlir::dyn_cast<RecType>(b->type)) {
      if (n.kids[0]->text == "#is") {
        size_t count = types_.ctorsOf(rec).size();
        Type tt = IntType::get(&ctx_, llvm::APInt(kWidth, 0),
                               llvm::APInt(kWidth, count - 1));
        Value tag = create<RecTagOp>(l, tt, b->value);
        Value k = create<ConstantOp>(
            l, tt,
            b_.getIntegerAttr(b_.getIntegerType(kWidth),
                              llvm::APInt(kWidth, c->tag)));
        return TV{tagTest(cmp(l, CmpPredicate::eq, tag, k)), boolType()};
      }
      auto p = create<RecPayloadOp>(l, mlir::TypeRange{c->payload}, b->value,
                                    b_.getStringAttr(c->name));
      passPayloadLenders(n, *b);
      return stored(n, TV{p->getResult(0), c->payload});
    }
    auto rt = mlir::cast<RecordType>(b->type);
    if (n.kids[0]->text == "#is") {
      Type tt = rt.getFieldTypes()[*rt.fieldIndex("tag")];
      Value tag = create<FieldOp>(l, tt, b->value, b_.getStringAttr("tag"));
      Value k = create<ConstantOp>(
          l, tt,
          b_.getIntegerAttr(b_.getIntegerType(kWidth),
                            llvm::APInt(kWidth, c->tag)));
      return TV{tagTest(cmp(l, CmpPredicate::eq, tag, k)), boolType()};
    }
    Value v = create<FieldOp>(l, c->payload, b->value,
                              b_.getStringAttr(c->name));
    passPayloadLenders(n, *b);
    return stored(n, TV{v, c->payload});
  }

  // Marks `c`, a test of a variant's tag (`#is`, which `match`, `?` and
  // handlers are made of), so that the verifier asks whether each arm it
  // guards can run (#685), however records are laid out by then.
  Value tagTest(Value c) {
    if (mlir::Operation *op = c.getDefiningOp())
      op->setAttr("pia.tag_test", b_.getUnitAttr());
    return c;
  }

  // A payload is lent from whatever its variant was, so `match find m x
  // with Some w -> ...` keeps `m` lent while `w` is live, as binding the
  // option with `let` first does.
  void passPayloadLenders(const Node &n, const Binding &b) {
    if (contract_ || ghost_ || b.lenders.empty())
      return;
    lent_[&n] = b.lenders;
    if (writableValue(b))
      writable_.insert(&n);
  }

  // `abort ()`: proved unreachable. In a context that wants a value it has
  // that type, though it never produces one.
  R genAbort(const Node &n, Type expected) {
    Location l = loc(n);
    if (!expected || isUnit(expected)) {
      create<AbortOp>(l, mlir::TypeRange{});
      return unit();
    }
    if (!mlir::isa<IntType>(expected) && !isBool(expected))
      return fail(n, "'abort' where a " + typeName(expected) +
                         " is expected is not supported yet");
    auto op = create<AbortOp>(l, mlir::TypeRange{expected});
    return TV{op->getResult(0), expected};
  }

  // `~x`: every bit of x's representation flipped. On an unsigned type that
  // is `max - x` at x's machine width; on a signed one, `-1 - x`.
  R genBNot(const Node &n, const Node &operand, Type expected) {
    R v = genExpr(operand, expected);
    if (!v) return v;
    auto t = mlir::dyn_cast<IntType>(v->type);
    if (!t) return fail(n, "'~' needs an integer, found " + typeName(v->type));
    Location l = loc(n);
    auto mode = OverflowModeAttr::get(&ctx_, overflow_);
    if (t.isSigned()) {
      llvm::APInt m1 = llvm::APInt::getAllOnes(kWidth);
      auto kt = IntType::get(&ctx_, m1, m1);
      Value k = create<ConstantOp>(l, kt, b_.getIntegerAttr(
                                              b_.getIntegerType(kWidth), m1));
      Value r = create<SubOp>(l, t, k, v->value, mode);
      return TV{r, t};
    }
    llvm::APInt ones =
        llvm::APInt::getMaxValue(t.getStorageWidth()).zext(kWidth);
    auto full = IntType::get(&ctx_, llvm::APInt(kWidth, 0), ones);
    Value k = create<ConstantOp>(
        l, full, b_.getIntegerAttr(b_.getIntegerType(kWidth), ones));
    Value r = create<BXorOp>(l, full, v->value, k, mode);
    return TV{r, full};
  }

  // `clz x`, `ctz x`, `popcount x`, `bswap x`, `rotl x n` and `rotr x n`
  // work on the storage bits of an unsigned operand (docs/stdlib.md, group
  // 2). Their result types are exact: [0, w] for the counts, and the whole
  // w-bit unsigned type for the others.
  R genBitBuiltin(const Node &n, const std::string &name) {
    bool rotate = name == "rotl" || name == "rotr";
    size_t argc = n.kids.size() - 1;
    if (argc != (rotate ? 2u : 1u))
      return fail(n, "'" + name + "' takes " +
                         (rotate ? "two arguments" : "one argument"));
    R v = genExpr(*n.kids[1], Type());
    if (!v) return v;
    auto t = mlir::dyn_cast<IntType>(v->type);
    if (!t || t.getLo().isNegative())
      return fail(*n.kids[1], "'" + name + "' needs an unsigned integer, "
                                  "found " + typeName(v->type));
    unsigned w = t.getStorageWidth();
    Location l = loc(n);
    llvm::APInt zero(kWidth, 0);
    if (name == "clz" || name == "ctz" || name == "popcount") {
      auto rt = IntType::get(&ctx_, zero, llvm::APInt(kWidth, w));
      Value r;
      if (name == "clz") r = create<ClzOp>(l, rt, v->value);
      else if (name == "ctz") r = create<CtzOp>(l, rt, v->value);
      else r = create<PopcountOp>(l, rt, v->value);
      return TV{r, rt};
    }
    auto full = IntType::get(&ctx_, zero,
                             llvm::APInt::getMaxValue(w).zext(kWidth));
    if (name == "bswap") return TV{create<BSwapOp>(l, full, v->value), full};
    R amount = genExpr(*n.kids[2], Type());
    if (!amount) return amount;
    if (!mlir::isa<IntType>(amount->type))
      return fail(*n.kids[2], "'" + name + "' needs an integer amount, found " +
                                  typeName(amount->type));
    Value r = name == "rotl"
                  ? Value(create<RotlOp>(l, full, v->value, amount->value))
                  : Value(create<RotrOp>(l, full, v->value, amount->value));
    return TV{r, full};
  }

  // --- atomics (ADR 0052) ----------------------------------------------

  static bool isAtomicBuiltin(const std::string &name) {
    static const std::set<std::string> names = {
        "atomic_new", "atomic_load", "atomic_store", "atomic_swap",
        "atomic_cas", "atomic_add",  "atomic_sub",   "atomic_and",
        "atomic_or",  "atomic_xor",  "atomic_min",   "atomic_max",
        "fence",
    };
    return names.count(name) != 0;
  }

  static const char *orderName(MemoryOrder o) {
    switch (o) {
    case MemoryOrder::relaxed:
      return "relaxed";
    case MemoryOrder::acquire:
      return "acquire";
    case MemoryOrder::release:
      return "release";
    case MemoryOrder::acq_rel:
      return "acq_rel";
    case MemoryOrder::seq_cst:
      return "seq_cst";
    }
    return "?";
  }

  // "relaxed, acquire or seq_cst".
  static std::string orderList(llvm::ArrayRef<MemoryOrder> orders) {
    std::string out;
    for (size_t i = 0; i < orders.size(); ++i) {
      if (i)
        out += i + 1 == orders.size() ? " or " : ", ";
      out += orderName(orders[i]);
    }
    return out;
  }

  // The order written at `n`, which must be one of the five constants by
  // name: an order is fixed when the program is compiled, so it can never
  // be a run-time value that a compiler would have to treat as `seq_cst`.
  // The name is read here alone, so it means the order even where a
  // function of the same name exists (ADR 0052, section 2).
  std::optional<MemoryOrder> orderOf(const Node &n, const std::string &op,
                                     llvm::ArrayRef<MemoryOrder> allowed,
                                     const char *which = "") {
    std::optional<MemoryOrder> o;
    if (n.kind == NodeKind::Name)
      o = symbolizeMemoryOrder(n.text);
    if (!o) {
      fail(n, "the " + std::string(which) + "order of '" + op +
                  "' must be one of the constants " + orderList(allowed) +
                  ", written in place: an order is fixed when the program "
                  "is compiled");
      return std::nullopt;
    }
    if (!llvm::is_contained(allowed, *o)) {
      fail(n, "'" + op + "' takes the " + std::string(which) + "order " +
                  orderList(allowed) + ", not " + orderName(*o) +
                  " (ADR 0052, section 2)");
      return std::nullopt;
    }
    return o;
  }

  // A cell of a range type narrower than its machine integer, such as
  // `atomic int{0..64}`, is refined: the range is an invariant of the cell
  // across every task, proved one store at a time (ADR 0052, section 3).
  static bool refinedCell(AtomicType cell) {
    auto t = mlir::dyn_cast<IntType>(cell.getElementType());
    if (!t)
      return false;
    unsigned w = t.getStorageWidth();
    llvm::APInt lo = t.getLo().sextOrTrunc(kWidth);
    llvm::APInt hi = t.getHi().sextOrTrunc(kWidth);
    if (lo.isZero() && hi == llvm::APInt::getMaxValue(w).zext(kWidth))
      return false;
    return !(lo == llvm::APInt::getSignedMinValue(w).sext(kWidth) &&
             hi == llvm::APInt::getSignedMaxValue(w).sext(kWidth));
  }

  // The cell an atomic op names. Naming it only borrows it.
  std::optional<std::pair<Value, AtomicType>> genCell(const Node &n,
                                                      const std::string &op) {
    R c = genExpr(n, Type());
    if (!c)
      return std::nullopt;
    unconsume(n);
    auto cell = mlir::dyn_cast<AtomicType>(c->type);
    if (!cell) {
      fail(n, "'" + op + "' needs an atomic cell, found " + typeName(c->type));
      return std::nullopt;
    }
    return std::make_pair(c->value, cell);
  }

  // A value to store in `cell`, or to combine with what it holds: it must
  // be of the cell's type, so a refined cell's range is a goal here.
  std::optional<Value> genCellValue(const Node &n, AtomicType cell) {
    Type elem = cell.getElementType();
    R v = genExpr(n, elem);
    if (!v)
      return std::nullopt;
    R cv = coerce(*v, elem, n);
    if (!cv)
      return std::nullopt;
    return cv->value;
  }

  // `atomic_new v`, `atomic_load o c`, `atomic_store o c v`, `atomic_swap o
  // c v`, `atomic_cas ok fail c expected desired`, the read-modify-writes
  // and `fence o` (ADR 0052, section 2). `mode` is the overflow mode stated
  // on this very expression, as in `@wrap (atomic_add o c v)`.
  R genAtomic(const Node &n, const std::string &name, Type expected,
              std::optional<OverflowMode> mode) {
    if (contract_ || ghost_)
      return fail(n, "'" + name +
                         "' is not allowed in a contract or ghost "
                         "code: what another task may write is not a value a "
                         "specification can name (ADR 0052, section 3)");
    using O = MemoryOrder;
    const O all[] = {O::relaxed, O::acquire, O::release, O::acq_rel,
                     O::seq_cst};
    size_t argc = n.kids.size() - 1;
    auto arity = [&](size_t k, const char *form) -> bool {
      if (argc == k)
        return true;
      fail(n, "'" + name + "' takes " + std::to_string(k) + " argument" +
                  (k == 1 ? "" : "s") + ", as in '" + form + "'");
      return false;
    };
    Location l = loc(n);
    if (name == "fence") {
      if (!arity(1, "fence seq_cst"))
        return std::nullopt;
      auto o = orderOf(*n.kids[1], name,
                       {O::acquire, O::release, O::acq_rel, O::seq_cst});
      if (!o)
        return std::nullopt;
      create<FenceOp>(l, *o);
      return unit();
    }
    if (name == "atomic_new") {
      if (!arity(1, "atomic_new 0"))
        return std::nullopt;
      auto want = mlir::dyn_cast_or_null<AtomicType>(expected);
      R v = genExpr(*n.kids[1], want ? want.getElementType() : Type());
      if (!v)
        return v;
      if (want) {
        v = coerce(*v, want.getElementType(), *n.kids[1]);
        if (!v)
          return v;
      }
      if (!mlir::isa<IntType>(v->type) && !isBool(v->type))
        return fail(*n.kids[1], "an atomic cell holds an integer or bool, "
                                "not " +
                                    typeName(v->type));
      auto cell = want ? want : AtomicType::get(&ctx_, v->type);
      return TV{create<AtomicNewOp>(l, cell, v->value).getResult(), cell};
    }
    if (name == "atomic_load") {
      if (!arity(2, "atomic_load acquire c"))
        return std::nullopt;
      auto o = orderOf(*n.kids[1], name, {O::relaxed, O::acquire, O::seq_cst});
      if (!o)
        return std::nullopt;
      auto c = genCell(*n.kids[2], name);
      if (!c)
        return std::nullopt;
      Type elem = c->second.getElementType();
      auto load = create<AtomicLoadOp>(l, elem, *o, c->first);
      // `@ordered` asks for what acquire and seq_cst already give.
      if (orderedNode_ == &n && *o == O::relaxed)
        load.setOrdered(true);
      return TV{load.getResult(), elem};
    }
    if (name == "atomic_store") {
      if (!arity(3, "atomic_store release c v"))
        return std::nullopt;
      auto o = orderOf(*n.kids[1], name, {O::relaxed, O::release, O::seq_cst});
      if (!o)
        return std::nullopt;
      auto c = genCell(*n.kids[2], name);
      if (!c)
        return std::nullopt;
      auto v = genCellValue(*n.kids[3], c->second);
      if (!v)
        return std::nullopt;
      create<AtomicStoreOp>(l, *o, *v, c->first);
      return unit();
    }
    if (name == "atomic_cas") {
      if (!arity(5, "atomic_cas acq_rel acquire c expected desired"))
        return std::nullopt;
      auto ok = orderOf(*n.kids[1], name, all, "success ");
      if (!ok)
        return std::nullopt;
      // The failure order only reads, and it may not be stronger than the
      // success order, so the cases C leaves undefined cannot be written.
      llvm::SmallVector<O> fails = {O::relaxed};
      if (*ok == O::acquire || *ok == O::acq_rel || *ok == O::seq_cst)
        fails.push_back(O::acquire);
      if (*ok == O::seq_cst)
        fails.push_back(O::seq_cst);
      auto bad = orderOf(*n.kids[2], name, fails, "failure ");
      if (!bad)
        return std::nullopt;
      auto c = genCell(*n.kids[3], name);
      if (!c)
        return std::nullopt;
      auto e = genCellValue(*n.kids[4], c->second);
      if (!e)
        return std::nullopt;
      auto d = genCellValue(*n.kids[5], c->second);
      if (!d)
        return std::nullopt;
      Type elem = c->second.getElementType();
      Value old = create<AtomicCasOp>(l, elem, *ok, *bad, c->first, *e, *d);
      return TV{old, elem};
    }
    return genAtomicRmw(n, name, mode);
  }

  R genAtomicRmw(const Node &n, const std::string &name,
                 std::optional<OverflowMode> mode) {
    static const std::map<std::string, RmwKind> kinds = {
        {"atomic_swap", RmwKind::swap}, {"atomic_add", RmwKind::add},
        {"atomic_sub", RmwKind::sub},   {"atomic_and", RmwKind::band},
        {"atomic_or", RmwKind::bor},    {"atomic_xor", RmwKind::bxor},
        {"atomic_min", RmwKind::min},   {"atomic_max", RmwKind::max},
    };
    RmwKind kind = kinds.at(name);
    if (n.kids.size() != 4)
      return fail(n, "'" + name + "' takes 3 arguments, as in '" + name +
                         " acq_rel c v'");
    using O = MemoryOrder;
    auto o =
        orderOf(*n.kids[1], name,
                {O::relaxed, O::acquire, O::release, O::acq_rel, O::seq_cst});
    if (!o)
      return std::nullopt;
    auto c = genCell(*n.kids[2], name);
    if (!c)
      return std::nullopt;
    AtomicType cell = c->second;
    Type elem = cell.getElementType();
    bool refined = refinedCell(cell);
    bool arith = kind == RmwKind::add || kind == RmwKind::sub;
    bool bitwise =
        kind == RmwKind::band || kind == RmwKind::bor || kind == RmwKind::bxor;
    if (isBool(elem) && (arith || kind == RmwKind::min || kind == RmwKind::max))
      return fail(n, "'" + name + "' needs a cell of an integer type, found " +
                         typeName(cell));
    // Nothing is known of the result of a bitwise op on a value that any
    // task may have left there, so none can be proved to meet a range.
    if (refined && bitwise)
      return fail(n, "'" + name + "' is not allowed on the refined cell " +
                         typeName(cell) +
                         ", since its result cannot be "
                         "proved to stay in the range; use a compare-and-"
                         "swap loop that checks the new value (ADR 0052, "
                         "section 3)");
    OverflowMode overflow = OverflowMode::proof;
    if (arith) {
      // An atomic add states its own overflow handling, never the
      // function's: nothing is assumed of what the hardware does.
      if (!mode)
        return fail(n, "'" + name +
                           "' must state its overflow mode on the "
                           "expression itself, as in '@wrap (" +
                           name +
                           " o c v)', or '@trap', '@saturate' or '@proof'; "
                           "an enclosing @overflow(...) does not apply "
                           "(ADR 0052, section 2)");
      overflow = *mode;
      if (refined && overflow != OverflowMode::proof)
        return fail(n, "'" + name + "' on the refined cell " + typeName(cell) +
                           " must be '@proof', with a goal "
                           "that the result stays in the range for every "
                           "value the cell may hold (ADR 0052, section 3)");
      if (!refined && overflow == OverflowMode::proof)
        return fail(n, "'@proof' on '" + name +
                           "' needs a refined cell, "
                           "such as 'atomic int{0..64}': another task may "
                           "have left any value of " +
                           typeName(elem) +
                           " in this one, so the result cannot be proved "
                           "to fit");
    }
    auto v = genCellValue(*n.kids[3], cell);
    if (!v)
      return std::nullopt;
    Location l = loc(n);
    Value old = create<AtomicRmwOp>(l, elem, kind, *o, c->first, *v, overflow);
    // The goal of `@proof`: from any value the range allows, the result
    // stays in it. `old` is such a value, and nothing else is known of it.
    // The sum itself is only checked; codegen drops it.
    if (arith && overflow == OverflowMode::proof) {
      auto pm = OverflowModeAttr::get(&ctx_, OverflowMode::proof);
      if (kind == RmwKind::add)
        create<AddOp>(l, elem, old, *v, pm);
      else
        create<SubOp>(l, elem, old, *v, pm);
    }
    return TV{old, elem};
  }

  // `@wrap e`, `@trap e`, `@saturate e`, `@proof e`: `e` under that
  // overflow mode (docs/design.md). The parser writes it `#overflow m e`.
  // `@ordered (atomic_load relaxed c)`: the load is ordered before every
  // later access of its thread (ADR 0052, notes from step 3). The parser
  // writes it `#ordered e`, and it applies to an atomic load only.
  R genOrderedExpr(const Node &n, Type expected) {
    const Node &inner = *n.kids[1];
    if (inner.kind != NodeKind::Apply || inner.kids.empty() ||
        inner.kids[0]->kind != NodeKind::Name ||
        inner.kids[0]->text != "atomic_load")
      return fail(n, "'@ordered' applies to an atomic load, as in "
                     "'@ordered (atomic_load relaxed c)'");
    const Node *saved = orderedNode_;
    orderedNode_ = &inner;
    R r = genExpr(inner, expected);
    orderedNode_ = saved;
    return r;
  }

  // `moved s.[i]` in a contract (#1227): whether the element in slot `i`
  // was moved out of it. Only an element that is linear or has a drop and
  // holds no slices has such a state; one that owns slices says so by
  // their lengths (ADR 0048, section 6).
  R genMovedExpr(const Node &n) {
    const Node &place = *n.kids[1];
    if (!contract_ && !ghost_)
      return fail(n, "'moved' as a test is for contracts");
    if (place.kind != NodeKind::Index || place.kids[1]->kind == NodeKind::Range)
      return fail(place, "'moved' tests one element of a buffer, as in "
                         "'moved s.[i]'");
    R buf = genExpr(*place.kids[0], Type());
    if (!buf)
      return buf;
    Type elem;
    if (auto st = mlir::dyn_cast<SliceType>(buf->type))
      elem = st.getElementType();
    else if (auto at = mlir::dyn_cast<ArrayType>(buf->type))
      elem = at.getElementType();
    if (!elem)
      return fail(place, "'moved' tests an element of a buffer");
    // A type parameter's element, in a generic body proved once, may be
    // linear at an instance, so it may be tested too. Its stand-in is a
    // record with no fields, and so is one an importer makes of it again.
    auto rt = mlir::dyn_cast<RecordType>(elem);
    bool param = standIns_.contains(elem) ||
                 (rt && rt.getFieldNames().empty() &&
                  !llvm::StringRef(rt.getName()).contains('.'));
    if (!param && !hasSlotState(elem))
      return fail(place, "only an element that is @linear or has a 'drop', "
                         "and holds no slices, is moved out of its slot; " +
                             typeName(elem) + " is not");
    std::optional<Value> idx = genIndexValue(*place.kids[1]);
    if (!idx)
      return std::nullopt;
    Value v = create<MovedOp>(loc(n), b_.getI1Type(), buf->value, *idx);
    return TV{v, types_.boolType()};
  }

  R genModeExpr(const Node &n, Type expected) {
    auto m = symbolizeOverflowMode(n.kids[1]->text);
    if (!m)
      return fail(*n.kids[1], "unknown overflow mode");
    OverflowMode saved = overflow_;
    bool savedStated = modeStated_;
    const Node *savedNode = statedNode_;
    std::optional<OverflowMode> savedMode = statedMode_;
    overflow_ = *m;
    modeStated_ = true;
    statedNode_ = n.kids[2].get();
    statedMode_ = *m;
    R r = genExpr(*n.kids[2], expected);
    overflow_ = saved;
    modeStated_ = savedStated;
    statedNode_ = savedNode;
    statedMode_ = savedMode;
    return r;
  }

  // `m` as `l op r`, when generating it would reach genBinary with `op` and
  // nothing else on the way: the infix form, or the core builtin a quote or
  // the parser wrote (`and l r`), when no local, overload, imported
  // function or constructor of that name takes the call first (see
  // genApply), and genExpr has nothing to do for it first.
  struct BinaryParts {
    std::string op;
    const Node *lhs, *rhs;
  };
  std::optional<BinaryParts> binaryParts(const Node &m) {
    if (unmoveAt_.count(&m) || (spread_ && spread_->compounds.count(&m)) ||
        (!frames_.empty() && frames_.back().tails.count(&m)))
      return std::nullopt;
    if (m.kind == NodeKind::Binary && m.kids.size() == 2)
      return BinaryParts{m.text, m.kids[0].get(), m.kids[1].get()};
    if (m.kind != NodeKind::Apply || !m.flags.empty() || m.kids.size() != 3 ||
        m.kids[0]->kind != NodeKind::Name)
      return std::nullopt;
    const Node &f = *m.kids[0];
    const char *o = builtinOperator(f.text);
    if (!o)
      return std::nullopt;
    if (f.flags != "prelude" &&
        (!f.flags.empty() || lookup(f.text) || !overloadSet(f.text).empty() ||
         findHof(f.text) != hofs_.end() || collectiveSig(f.text) ||
         types_.isCtorName(f.text) || isAtomicBuiltin(f.text)))
      return std::nullopt;
    return BinaryParts{o, m.kids[1].get(), m.kids[2].get()};
  }

  // `m`'s operands when it is `l op r` (binaryParts).
  std::optional<std::pair<const Node *, const Node *>>
  logicOperands(const Node &m, const std::string &op) {
    auto p = binaryParts(m);
    if (!p || p->op != op)
      return std::nullopt;
    return std::make_pair(p->lhs, p->rhs);
  }

  // A chain of one of `&&` and `||`, such as a metaprogram's conjunction of
  // thousands of facts (a litmus test's, src/syntax/Prelude.cpp) or the
  // parser's `a && b && c`, nested on the right. Recursing through genExpr
  // took kilobytes of stack a link and overflowed it (#642), so the links
  // are walked with explicit stacks instead.
  R genLogicChain(const Node &n, const std::string &op, const Node &lhsNode,
                  const Node &rhsNode) {
    auto operand = [&](const Node &e) -> R {
      R v = genExpr(e, boolType());
      if (!v)
        return v;
      if (!isBool(v->type))
        return fail(e, "'" + op + "' needs bool operands, found " +
                           typeName(v->type));
      return v;
    };
    // What genExpr does on entry, for a link it no longer visits.
    auto enter = [&](const Node &link) {
      lent_.erase(&link);
      writable_.erase(&link);
    };
    if (!contract_ && (op == "&&" || op == "||"))
      return genShortCircuit(n, op, lhsNode, rhsNode, operand, enter);
    if (!contract_ && op == "==>")
      return genImplies(n, lhsNode, rhsNode, operand, enter);
    // In a contract they are plain `arith` logic, as `<==>` is in code,
    // made in the order and to the tree the recursion made, so the solver
    // sees the same terms.
    struct Item {
      bool combine;
      const Node *node;
    };
    std::vector<Item> todo{{true, &n}, {false, &rhsNode}, {false, &lhsNode}};
    std::vector<Value> vals;
    while (!todo.empty()) {
      Item it = todo.back();
      todo.pop_back();
      if (!it.combine) {
        if (auto inner = logicOperands(*it.node, op)) {
          enter(*it.node);
          todo.push_back({true, it.node});
          todo.push_back({false, inner->second});
          todo.push_back({false, inner->first});
          continue;
        }
        R v = operand(*it.node);
        if (!v)
          return v;
        vals.push_back(v->value);
        continue;
      }
      Value c = vals.back();
      vals.pop_back();
      Value a = vals.back();
      vals.pop_back();
      Location l = loc(*it.node);
      if (op == "&&")
        vals.push_back(create<mlir::arith::AndIOp>(l, a, c));
      else if (op == "||")
        vals.push_back(create<mlir::arith::OrIOp>(l, a, c));
      else if (op == "==>")
        vals.push_back(implies(l, a, c));
      else
        vals.push_back(create<mlir::arith::CmpIOp>(
            l, mlir::arith::CmpIPredicate::eq, a, c));
    }
    return TV{vals.back(), boolType()};
  }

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
      R c = operand(rhs);
      if (!c) return c;
      llvm::SmallVector<Value> yields{c->value};
      yields.append(values(spent));
      create<mlir::scf::YieldOp>(l, yields);
      setValues(spent, before);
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
    return TV{ifOp.getResult(0), boolType()};
  }

  // `&&`, `||` and `==>` short-circuit in code, so they lower to `scf.if`.
  // In contracts, which have no effects, they are plain `arith` logic, as
  // `<==>` always is.
  R genLogic(const Node &n, const std::string &op, const Node &lhsNode,
             const Node &rhsNode) {
    return genLogicChain(n, op, lhsNode, rhsNode);
  }

  // Creates `scf.if` and moves the prepared blocks into its regions.
  mlir::scf::IfOp makeIf(Location l, mlir::TypeRange types, Value cond,
                         std::unique_ptr<Block> thenBlock,
                         std::unique_ptr<Block> elseBlock) {
    auto op = create<mlir::scf::IfOp>(l, types, cond,
                                         /*withElseRegion=*/true);
    op.getThenRegion().getBlocks().clear();
    op.getThenRegion().push_back(thenBlock.release());
    op.getElseRegion().getBlocks().clear();
    op.getElseRegion().push_back(elseBlock.release());
    // A branch in a contract, such as a postcondition's `match`, never
    // runs: codegen erases it with its contract even when it calls a
    // function it cannot see is pure, such as a concept's `same`.
    if (contract_)
      op->setAttr("pia.in_contract", b_.getUnitAttr());
    return op;
  }

  R genNeg(const Node &n, Type expected) {
    const Node &operand = *n.kids[0];
    if (operand.kind == NodeKind::FloatLit)
      return genRealConst(n, operand.text, true, expected);
    if (operand.kind == NodeKind::IntLit)
      if (Type ft = floatSuffix(operand.text))
        return genFloatConst(n, operand.text, true, ft);
    if (operand.kind == NodeKind::IntLit && !isExact(expected)) {
      auto lit = sema::parseIntLiteral(operand.text);
      if (!lit) return fail(operand, "invalid integer literal");
      return genIntConst(n, -lit->value, lit->suffix, expected);
    }
    R v = genExpr(operand, expected);
    if (!v) return v;
    // IEEE negation flips the sign, so -0.0 and 0.0 differ and it is exact.
    if (isFloat(v->type))
      return TV{create<mlir::arith::NegFOp>(loc(n), v->value), v->type};
    if (auto lic = floatLicence(v->type)) {
      auto x = licensedOperand(n, "-", *lic, *v);
      Value neg = create<mlir::arith::NegFOp>(loc(n), x->value);
      return TV{create<RecordOp>(loc(n), lic->record, mlir::ValueRange{neg})
                    .getResult(),
                lic->record};
    }
    if (isExact(v->type)) {
      TV zero = exactConst(loc(n), v->type, "0");
      return TV{create<ExactSubOp>(loc(n), v->type, zero.value, v->value),
                v->type};
    }
    auto t = mlir::dyn_cast<IntType>(v->type);
    if (!t)
      return fail(n, "'-' needs an integer or a float, found " +
                         typeName(v->type));
    Value zero = create<ConstantOp>(
        loc(n), t, b_.getIntegerAttr(b_.getIntegerType(kWidth), 0));
    if (!t.contains(llvm::APInt(kWidth, 0)))
      return fail(n, "cannot negate a value of " + typeName(t) +
                         ", whose range does not include 0");
    Value r = create<SubOp>(loc(n), t, zero, v->value,
                            OverflowModeAttr::get(&ctx_, arithMode()));
    return TV{r, t};
  }

  // The integer type that `a`, the argument of `min a` or `max a`, names,
  // or null if it names no integer type: a value, a function or nothing.
  // A name as written, or one a quote made. A quote's names carry
  // "toplevel" or "prelude" and never resolve to a local at the expansion
  // site (docs/meta.md, "Hygiene"), so only a written name can be one.
  bool boundName(const Node &n) {
    if (n.kind != NodeKind::Name)
      return false;
    if (n.flags.empty())
      return !lookup(n.text);
    return n.flags == "toplevel" || n.flags == "prelude";
  }

  Type boundOperandType(const Node &a) {
    if (!boundName(a) || !overloadSet(a.text).empty())
      return {};
    auto name = syntax::makeNode(NodeKind::TypeName, a.loc, a.text);
    size_t errors = diags_.count();
    Type t = types_.resolve(*name);
    diags_.truncate(errors);
    return t;
  }

  // `min t` and `max t`: the bounds of the integer type `t` (ADR 0059).
  // They overload Pia.Core.Order's `min a b` and `max a b` by their one
  // argument being a type, so they are folded here, before overload
  // resolution sees a type where it expects a value. The result is the
  // bound as a literal, which takes its context's type like any literal,
  // so `ensures a * b > max u16 ==> ...` reads exactly as the number did.
  // Each bound comes from the type as Sema resolved it, so `max usize`
  // follows the pointer width that the target's model gives usize.
  std::optional<R> genTypeBound(const Node &n, Type expected) {
    if (n.kids.size() != 2)
      return std::nullopt;
    const Node &f = *n.kids[0];
    if (!boundName(f) || (f.text != "min" && f.text != "max"))
      return std::nullopt;
    const Node &a = *n.kids[1];
    Type t = boundOperandType(a);
    if (!t)
      return std::nullopt;
    auto it = mlir::dyn_cast<IntType>(t);
    if (!it)
      return fail(a, "'" + f.text + " " + a.text +
                         "' needs an integer type, "
                         "and '" +
                         a.text + "' is not one");
    llvm::APInt bound = f.text == "min" ? it.getLo() : it.getHi();
    bool negative = bound.isNegative();
    llvm::APInt magnitude = negative ? -bound : bound;
    auto lit = syntax::makeNode(NodeKind::IntLit, n.loc,
                                llvm::toString(magnitude, 10, false));
    if (!negative)
      return genExpr(*keep(std::move(lit)), expected);
    auto neg = syntax::makeNode(NodeKind::Neg, n.loc);
    neg->add(std::move(lit));
    return genExpr(*keep(std::move(neg)), expected);
  }

  // `eps t` and `tiny t` of a float type (ADR 0038): the unit roundoff,
  // 2^-24 for f32 and 2^-53 for f64, and the absolute error of rounding in
  // the subnormal range, half the smallest subnormal, 2^-150 and 2^-1075.
  // Like `min t` they name a fact about the type, so they are folded to
  // exact `real` constants here. A program's own `eps` or `tiny` wins.
  std::optional<R> genFloatBound(const Node &n) {
    if (n.kids.size() != 2)
      return std::nullopt;
    const Node &f = *n.kids[0];
    if (!boundName(f) || (f.text != "eps" && f.text != "tiny") ||
        !overloadSet(f.text).empty())
      return std::nullopt;
    Type t = boundOperandType(*n.kids[1]);
    if (!t)
      return std::nullopt;
    if (!isFloat(t))
      return fail(*n.kids[1], "'" + f.text + " " + n.kids[1]->text +
                                  "' needs a float type, f32 or f64");
    bool f32 = t.isF32();
    unsigned shift = f.text == "eps" ? (f32 ? 24 : 53) : (f32 ? 150 : 1075);
    llvm::APInt den = llvm::APInt::getOneBitSet(shift + 1, shift);
    std::string text = "1/" + llvm::toString(den, 10, false);
    Type real = RealType::get(&ctx_);
    return TV{create<ExactConstantOp>(loc(n), real, b_.getStringAttr(text)),
              real};
  }

  // `finite x`: x is neither infinite nor NaN, so its exponent bits are
  // not all ones. Written over `to_bits`, so it is exact in proofs and
  // compiles to two instructions in code.
  R genFinite(const Node &n, const Node &arg) {
    R v = genExpr(arg, Type());
    if (!v)
      return v;
    if (auto raw = unwrapDistinct(loc(n), *v, /*wantFloat=*/true))
      v = raw;
    if (!isFloat(v->type))
      return fail(arg,
                  "'finite' takes an f32 or f64, found " + typeName(v->type));
    Location l = loc(n);
    Type t = bitsOf(v->type);
    llvm::APInt mask = v->type.isF32()
                           ? llvm::APInt(kWidth, 0x7f800000u)
                           : llvm::APInt(kWidth, 0x7ff0000000000000ull);
    Value exp = create<ConstantOp>(
        l, t, b_.getIntegerAttr(b_.getIntegerType(kWidth), mask));
    Value bits = create<ToBitsOp>(l, t, v->value);
    // The mask keeps bits in range, so nothing can overflow.
    auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
    Value masked = exactWrap(create<BAndOp>(l, t, bits, exp, wrap));
    return TV{cmp(l, CmpPredicate::ne, masked, exp), boolType()};
  }

  // `to_real x`: the real value of a float (ADR 0038). Spec-only, like
  // every `real`; for an infinity or NaN it is some real, unknown, so a
  // contract says `finite x` first.
  R genToReal(const Node &n, const Node &arg) {
    R v = genExpr(arg, Type());
    if (!v)
      return v;
    if (auto raw = unwrapDistinct(loc(n), *v, /*wantFloat=*/true))
      v = raw;
    if (!isFloat(v->type))
      return fail(arg, "'to_real' takes an f32 or f64, found " +
                           typeName(v->type) +
                           "; an integer converts with 'real x'");
    Type real = RealType::get(&ctx_);
    return TV{create<ExactConvertOp>(loc(n), real, v->value), real};
  }

  // The spec functions a `with f, g` names (ADR 0063), as symbols, or
  // nothing after an error.
  std::optional<std::vector<std::string>> revealed(const Node &n) {
    std::vector<std::string> out;
    // A clause has only names; an expression ends with its body.
    size_t names = n.flags == "clause" ? n.kids.size() : n.kids.size() - 1;
    for (size_t i = 0; i < names; ++i) {
      const Node &f = *n.kids[i];
      if (f.kind != NodeKind::Name) {
        fail(f, "'with' takes the names of spec functions, as in 'with f, g'");
        return std::nullopt;
      }
      // An overloaded name, such as a map's `valid` and a set's, reveals
      // every overload that is opaque.
      auto set = overloadSet(f.text);
      bool specs = !set.empty();
      for (const sema::FuncSig *s : set)
        specs &= s->item && hasFlag(*s->item, "spec");
      if (!specs) {
        fail(f, "'with' reveals spec functions, and '" + f.text +
                    "' is not one (ADR 0063)");
        return std::nullopt;
      }
      size_t before = out.size();
      for (const sema::FuncSig *s : set)
        if (isOpaqueItem(*s->item))
          out.push_back(s->name);
      if (out.size() == before) {
        fail(f, "'" + f.text +
                    "' is not @opaque, so its definition is "
                    "always a fact; drop it from 'with'");
        return std::nullopt;
      }
    }
    return out;
  }

  // `with f, g in e`: f and g revealed in e only (ADR 0063).
  R genReveal(const Node &n, Type expected) {
    auto fs = revealed(n);
    if (!fs)
      return std::nullopt;
    Location l = loc(n);
    for (const std::string &f : *fs)
      create<contract::RevealOp>(l, f);
    R body = genExpr(*n.kids.back(), expected);
    for (const std::string &f : *fs)
      create<contract::RevealOp>(l, f)->setAttr("pia.end", b_.getUnitAttr());
    return body;
  }

  // Whether a spec function's definition says @opaque (ADR 0063).
  static bool isOpaqueItem(const Node &item) {
    if (item.kids.size() < 2 || item.kids[1]->kind != NodeKind::RetAnnot ||
        item.kids[1]->kids.size() < 2)
      return false;
    for (const syntax::NodePtr &a : item.kids[1]->kids[1]->kids)
      if (a->text == "opaque")
        return true;
    return false;
  }

  R genApply(const Node &n, Type expected) {
    if (n.flags == "drop") return genDrop(n);
    if (n.flags == "region") return genRegion(n, expected);
    if (std::optional<R> b = genTypeBound(n, expected))
      return *b;
    if (std::optional<R> b = genFloatBound(n))
      return *b;
    // `extend s (a | b) ?` builds a set operation with no view: it calls
    // `extend s a b 2` (ADR 0105, section 4).
    if (const Node &f = *n.kids[0];
        n.kids.size() == 3 && f.kind == NodeKind::Name && f.flags.empty() &&
        (f.text == "extend" || llvm::StringRef(f.text).ends_with(".extend")))
      if (int op = setOpOf(*n.kids[2]); op >= 0) {
        const Node &ab = *n.kids[2];
        syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, n.loc);
        c->add(syntax::clone(f));
        c->add(syntax::clone(*n.kids[1]));
        c->add(syntax::clone(*ab.kids[1]));
        c->add(syntax::clone(*ab.kids[2]));
        c->add(syntax::makeNode(NodeKind::IntLit, ab.loc, std::to_string(op)));
        return genApply(*keep(std::move(c)), expected);
      }
    // `splice m.[lo .. hi] d ?` and `m.[lo .. hi] ~> d`, which the prelude
    // spells `move m.[lo .. hi] d`, move a key range of m into d: they
    // call `splice m lo hi d` and `move m lo hi d` (ADR 0105, section 3).
    // Only the two-argument form is rewritten, so `move m x d` of one key
    // is left alone. The prelude's quote marks its `move`, so the name's
    // flags are not checked.
    if (const Node &f = *n.kids[0];
        n.kids.size() == 3 && f.kind == NodeKind::Name && isRangeMove(f.text) &&
        n.kids[1]->kind == NodeKind::Index && n.kids[1]->kids.size() == 2 &&
        n.kids[1]->kids[1]->kind == NodeKind::Range) {
      const Node &range = *n.kids[1]->kids[1];
      if (range.kids.size() != 2 || range.kids[0]->kind == NodeKind::None ||
          range.kids[1]->kind == NodeKind::None)
        return fail(range, "moving a key range takes both bounds, "
                           "'m.[lo .. hi]', for now");
      syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, n.loc);
      // An unqualified name, as `~>` writes it, is the function of the
      // map's own module, as a walk's functions are.
      syntax::NodePtr callee = syntax::clone(f);
      if (const Node &m = *n.kids[1]->kids[0];
          f.text.find('.') == std::string::npos && m.kind == NodeKind::Name)
        if (BindingPtr mb = lookup(m.text))
          if (auto rt = mlir::dyn_cast<RecordType>(mb->type))
            if (std::string from = moduleOf(rt); !from.empty()) {
              std::string q = from + "." + f.text;
              if (!overloadSet(q).empty())
                callee->text = q;
            }
      c->add(std::move(callee));
      c->add(syntax::clone(*n.kids[1]->kids[0]));
      c->add(syntax::clone(*range.kids[0]));
      c->add(syntax::clone(*range.kids[1]));
      c->add(syntax::clone(*n.kids[2]));
      return genApply(*keep(std::move(c)), expected);
    }
    if (const Node &f = *n.kids[0]; f.kind == NodeKind::Name &&
                                     f.flags.empty() && !lookup(f.text) &&
                                     overloadSet(f.text).empty()) {
      if (f.text == "unsafe")
        return genUnsafe(n, expected);
      if (f.text == "with_arena")
        return fail(n, "'with_arena' takes the arena's size in bytes, an "
                       "integer literal, and a function of the arena, as "
                       "in 'with_arena 256 (let (a) => use a)'");
      if (f.text == "extern")
        return fail(n, "'extern \"symbol\"' is only a function's whole body, "
                       "as in 'let f (x : i32) : i32 ensures true = extern "
                       "\"f\"'");
    }
    // `f<u8> x` names the type arguments; the rest are deduced.
    const Node *targs = nullptr;
    const Node *callee = n.kids[0].get();
    if (callee->kind == NodeKind::Instantiate) {
      targs = callee;
      callee = callee->kids[0].get();
    }
    const Node &fn = *callee;
    // `lanes_theory<t, k>.lane v 0` (ADR 0088) or `r.op x` through a
    // function reference field (ADR 0071).
    if (fn.kind == NodeKind::Field && !targs)
      return genFieldReferenceCall(n, expected);
    if (fn.kind != NodeKind::Name)
      return fail(fn, "only named functions can be called for now");
    size_t argc = n.kids.size() - 1;
    Location l = loc(n);
    // A name a quote made resolves where the metaprogram was defined, never
    // to a local at the expansion site (docs/meta.md, "Hygiene").
    bool local = fn.flags.empty() && lookup(fn.text);
    // `h x` through a mutable function reference (ADR 0071).
    if (local && !targs)
      if (BindingPtr h = lookup(fn.text);
          mlir::isa<mlir::FunctionType>(h->type))
        return genReferenceCall(n, h, expected);
    // `f x` through a borrowed reference, which may hold a closure (ADR
    // 0071, section 4).
    if (local && !targs)
      if (BindingPtr h = lookup(fn.text); types_.borrowedArrow(h->type))
        return genBorrowedCall(n, h);
    // `f x` for `f` of a distinct arrow type calls through its one field.
    if (local && !targs)
      if (BindingPtr f = lookup(fn.text); arrowField(f->type)) {
        auto field =
            syntax::makeNode(NodeKind::Field, fn.loc, *arrowField(f->type));
        field->add(syntax::clone(fn));
        auto call = syntax::makeNode(NodeKind::Apply, n.loc);
        call->add(std::move(field));
        for (size_t i = 1; i < n.kids.size(); ++i)
          call->add(syntax::clone(*n.kids[i]));
        return genFieldReferenceCall(*keep(std::move(call)));
      }
    // `g x` for a function object `g` is `apply g x` (ADR 0044, section 4).
    if (local && !targs)
      if (BindingPtr g = lookup(fn.text);
          mlir::isa<RecordType>(g->type) && !overloadSet("apply").empty()) {
        auto call = syntax::makeNode(NodeKind::Apply, n.loc);
        call->add(syntax::makeNode(NodeKind::Name, fn.loc, "apply"));
        for (const NodePtr &k : n.kids) call->add(syntax::clone(*k));
        return genApply(*keep(std::move(call)), expected);
      }
    // A call of a `@collective` function in a spread body (ADR 0086).
    if (!local && fn.flags != "prelude" && &n != inCollective_ &&
        collectiveSig(fn.text))
      return genCollectiveApply(n, fn.text, expected);
    if (!local && fn.flags != "prelude")
      // In code from another module, its higher-order functions by their
      // own names, as its other functions are found (ADR 0039, section 6;
      // #257).
      if (auto h = findHof(fn.text); h != hofs_.end()) {
        std::vector<const Node *> args;
        for (size_t i = 1; i < n.kids.size(); ++i)
          args.push_back(n.kids[i].get());
        return genMixedCall(n, fn.text, h->second, targs, args, expected);
      }
    if (!local && !targs && fn.flags != "prelude" && argc == 1)
      if (std::optional<R> d = genDistinctMake(n, fn.text, expected))
        return *d;
    if (!local && fn.flags != "prelude") {
      auto set = overloadSet(fn.text);
      if (set.empty() && checking_ && !types_.isCtorName(fn.text))
        if (std::string hint = notPromised(fn.text, {}); !hint.empty())
          return fail(fn, hint);
      if (!set.empty()) {
        std::vector<const Node *> args;
        for (size_t i = 1; i < n.kids.size(); ++i)
          args.push_back(n.kids[i].get());
        // In a generic body, a call with an argument of a type parameter's
        // type must find what it calls among what the constraints promise.
        if (set.size() > 1 || (checking_ && !set[0]->isGeneric()))
          return genOverloadedCall(n, fn.text, set, targs, args, expected);
        sema::FuncSig &sig = *set[0];
        if (sig.isGeneric())
          return genGenericCall(n, sig, targs, args, expected);
        if (targs)
          return fail(*targs, "'" + fn.text + "' is not generic, so it takes "
                              "no type arguments");
        // `add 1`, with arguments left, is a function of the rest. The
        // buffers of statics' instances a callee takes are passed for it,
        // not left (#1271).
        ensureStaticParams(sig);
        if (args.size() < writtenParams(sig) && !args.empty() && !contract_ &&
            !ghost_)
          if (const Node *lam = partialLambda(n, sig))
            return genExpr(*lam, expected);
        return genCall(n, sig, args);
      }
    }
    if (targs)
      return fail(*targs, "only a generic function takes type arguments here; "
                          "a constructor takes them from its type, as in "
                          "'let r : option u8 = Some x'");
    if (!local && fn.flags != "prelude" && types_.isCtorName(fn.text)) {
      if (argc != 1) return fail(n, "'" + fn.text + "' takes one payload");
      const Node &arg = *n.kids[1];
      // A generic constructor with no expected instance takes its type
      // arguments from the payload: `Some x` with x : u8 is option<u8>.
      std::optional<TV> early;
      const sema::Ctor *c = nullptr;
      if (!types_.ctor(fn.text) && !instanceFor(fn.text, expected)) {
        if (arg.kind != NodeKind::Unit) {
          early = genExpr(arg, Type());
          if (!early) return std::nullopt;
        }
        c = ctorFor(fn, fn.text, expected, early ? early->type : Type());
      } else {
        c = ctorFor(fn, fn.text, expected, std::nullopt);
      }
      if (!c) return std::nullopt;
      // `Ok ()` is `Ok` when the payload type is unit.
      if (!c->payload) {
        if (arg.kind == NodeKind::Unit) return genCtor(n, *c, std::nullopt);
        return fail(n, "'" + fn.text + "' takes no payload");
      }
      R v = early ? early : genExpr(arg, c->payload);
      if (!v) return v;
      R cv = coerce(*v, c->payload, arg);
      if (!cv) return cv;
      return genCtor(n, *c, *cv);
    }
    if (fn.flags == "prelude" && (fn.text == "#is" || fn.text == "#payload"))
      return genMatchBuiltin(n);
    if (fn.flags == "prelude" && fn.text == "#overflow" && argc == 2)
      return genModeExpr(n, expected);
    if (fn.flags == "prelude" && fn.text == "#ordered" && argc == 1)
      return genOrderedExpr(n, expected);
    if (fn.flags == "prelude" && fn.text == "#moved" && argc == 1)
      return genMovedExpr(n);
    if (!local && isAtomicBuiltin(fn.text))
      return genAtomic(n, fn.text, expected,
                       statedNode_ == &n ? statedMode_ : std::nullopt);
    if (!local) {
      if (fn.text == "abort") {
        if (argc != 1 || n.kids[1]->kind != NodeKind::Unit)
          return fail(n, "'abort' takes '()'");
        return genAbort(n, expected);
      }
      if (fn.text == "bnot") {
        if (argc != 1) return fail(n, "'bnot' takes one argument");
        return genBNot(n, *n.kids[1], expected);
      }
      if (fn.text == "clz" || fn.text == "ctz" || fn.text == "popcount" ||
          fn.text == "bswap" || fn.text == "rotl" || fn.text == "rotr")
        return genBitBuiltin(n, fn.text);
      if (const char *op = builtinOperator(fn.text)) {
        if (argc != 2)
          return fail(n, "'" + fn.text + "' takes two arguments");
        return genBinary(n, op, *n.kids[1], *n.kids[2], expected);
      }
      if (fn.text == "int" || fn.text == "real") {
        if (argc != 1) return fail(n, "'" + fn.text + "' takes one argument");
        return genExactConversion(n, fn.text, *n.kids[1]);
      }
      // Conversions to and from floats (M11), a type applied to a value
      // as ADR 0064 writes conversions.
      if (fn.text == "f32" || fn.text == "f64") {
        if (argc != 1)
          return fail(n, "'" + fn.text + "' takes one argument");
        return genToFloat(n, fn.text, *n.kids[1]);
      }
      if (mlir::isa_and_nonnull<IntType>(types_.builtin(fn.text))) {
        if (argc != 1)
          return fail(n, "'" + fn.text + "' takes one argument");
        return genFromFloat(n, fn.text, *n.kids[1]);
      }
      if ((fn.text == "finite" || fn.text == "to_real") &&
          overloadSet(fn.text).empty()) {
        if (argc != 1)
          return fail(n, "'" + fn.text + "' takes one argument");
        return fn.text == "finite" ? genFinite(n, *n.kids[1])
                                   : genToReal(n, *n.kids[1]);
      }
      if (fn.text == "to_bits" || fn.text == "from_bits") {
        if (argc != 1)
          return fail(n, "'" + fn.text + "' takes one argument");
        return genFloatBits(n, fn.text, *n.kids[1], expected);
      }
      if (fn.text == "size_of" && overloadSet("size_of").empty()) {
        if (argc != 1)
          return fail(n, "'size_of' takes one argument, a type");
        return genSizeOf(n, expected);
      }
      if (fn.text == "cast" && overloadSet("cast").empty()) {
        if (argc != 1)
          return fail(n, "'cast' takes one argument, the bytes, as in 'let "
                         "w : [u32] = cast b'");
        return genCast(n, expected);
      }
      if (fn.text == "len") {
        if (argc != 1) return fail(n, "'len' takes one argument");
        R buf = genExpr(*n.kids[1], Type());
        if (!buf) return buf;
        unconsume(*n.kids[1]);
        if (!mlir::isa<ArrayType, SliceType>(buf->type))
          return fail(*n.kids[1], "'len' needs an array or slice, found " +
                                      typeName(buf->type));
        Value i = create<LenOp>(l, b_.getIndexType(), buf->value);
        Type usize = types_.usize();
        return TV{create<FromIndexOp>(l, usize, i), usize};
      }
      // `depth t` and `size t` of a recursive value (ADR 0047, section
      // 3): spec-only `int`s, for `decreases` and other contracts.
      if (fn.text == "depth" || fn.text == "size") {
        if (argc != 1)
          return fail(n, "'" + fn.text + "' takes one argument");
        R v = genExpr(*n.kids[1], Type());
        if (!v) return v;
        unconsume(*n.kids[1]);
        auto rec = mlir::dyn_cast<RecType>(v->type);
        if (!rec)
          return fail(*n.kids[1], "'" + fn.text + "' needs a value of a "
                                  "recursive type, found " +
                                      typeName(v->type));
        if (!contract_ && !ghost_)
          return fail(n, "'" + fn.text + "' is spec-only: use it in "
                         "contracts, such as 'decreases " + fn.text +
                         " t'");
        Type t = UnboundedIntType::get(&ctx_);
        return TV{create<RecMeasureOp>(l, t, b_.getStringAttr(fn.text),
                                       v->value),
                  t};
      }
      if (fn.text == "old") {
        // A lemma's arguments are spec too: `occurrences_swapped (old xs)
        // xs i j` relates the state on entry to this one.
        if (!contract_ && !ghost_)
          return fail(n, "'old' is only allowed in contracts and in a "
                         "lemma's arguments");
        if (argc != 1) return fail(n, "'old' takes one argument");
        // `old` reads the parameters as they were on entry. A buffer is
        // the same value throughout; the verifier reads its entry memory.
        std::vector<std::pair<BindingPtr, Value>> saved;
        for (auto &scope : scopes_)
          for (auto &[name, b] : scope)
            if (b->isParam && b->entry && b->value != b->entry &&
                !mlir::isa<ArrayType, SliceType>(b->type)) {
              saved.push_back({b, b->value});
              b->value = b->entry;
            }
        // A callee's amortised bound at a call (boundAt): its parameters'
        // entry values are the call's operands already, and what it reads
        // of a buffer is read before the call, so the value is the state
        // the call began in. `old` there would read the caller's own entry
        // state instead, which a buffer argument makes differ.
        bool atCall = calleeBound_ && boundCall_ && within(*calleeBound_, &n);
        std::optional<mlir::OpBuilder::InsertionGuard> guard;
        mlir::Operation *first = nullptr;
        if (atCall) {
          guard.emplace(b_);
          first = boundCall_->getPrevNode();
          b_.setInsertionPoint(boundCall_);
        }
        R v = genExpr(*n.kids[1], Type());
        for (auto &[b, value] : saved) b->value = value;
        if (!v) return v;
        if (atCall && holdsBuffer(v->type))
          return fail(n, "this cost bound names a parameter's final value, "
                         "so a caller reads it after the call, when a "
                         "buffer holds its new elements; read what the "
                         "bound needs of the buffer inside 'old', as in "
                         "'old (len xs)'");
        if (atCall) {
          if (!madeBeforeCall(first, boundCall_))
            return fail(n, "this 'old' in a callee's cost bound reads a "
                           "value the bound makes outside it; the caller "
                           "reads 'old' before the call, so name only the "
                           "parameters inside 'old'");
          return v;
        }
        // Read before the call whole, the bound's `old` is its value.
        if (calleeBound_ && within(*calleeBound_, &n))
          return v;
        return TV{create<contract::OldOp>(l, v->type, v->value), v->type};
      }
      // `spent iterations`: what the function has spent so far on a
      // counter its cost clause bounds (ADR 0062).
      if (fn.text == "spent" && argc == 1 &&
          n.kids[1]->kind == NodeKind::Name && isCounter(n.kids[1]->text)) {
        const std::string &c = n.kids[1]->text;
        if (!spentOk_)
          return fail(n, "'spent " + c +
                             "' can be used only in loop "
                             "invariants, 'assert's and lemma calls");
        for (const Counter &k : costs_)
          if (k.name == c)
            return TV{k.spent->value, k.spent->type};
        return fail(n, "'spent " + c + "' needs a cost clause on " + c +
                           ", as in 'costs " + c + " <= ...'");
      }
    }
    return fail(fn, "'" + fn.text + "' is not a function");
  }

  // Lists in `pia.apart` each buffer parameter of `fn` that every call
  // proves apart from the buffers the callee may write
  // (checkDisjointArguments), so codegen may say `noalias`. Only where every
  // call goes through that check and nothing else reaches the buffers during
  // the call: no parameter is a function or a box, which could write a
  // buffer, no record holds two buffers, which could be two views of one,
  // the function is never called through a reference, and its signature
  // relates no two parameters. A record's index is its own;
  // ScalarizeRecords moves the list to its leaves.
  void markApart(mlir::func::FuncOp fn, const sema::FuncSig &sig) {
    if (references_.count(sig.name) ||
        fn.getNumArguments() != sig.params.size())
      return;
    // Codegen erases spec parameters, which would move the indices. A
    // range parameter makes a collective, whose gathered buffers every
    // iteration shares.
    for (const sema::Param &p : sig.params)
      if (p.spec || p.type == types_.rangeType())
        return;
    // A record's buffer must be one the overlap check looks at.
    for (const sema::Param &p : sig.params)
      if (!p.type ||
          (!mlir::isa<ArrayType, SliceType>(p.type) && !isScalar(p.type) &&
           (buffersOfPlainRecord(p.type) > 1 ||
            (buffersOfPlainRecord(p.type) == 1 && !holdsBuffer(p.type)))))
        return;
    // The number of parameters first, so that codegen can tell the
    // indices still mean what they meant here.
    llvm::SmallVector<int64_t> marked{int64_t(sig.params.size())};
    for (size_t i = 0; i < sig.params.size(); ++i) {
      // A buffer of scalars: one of slices holds addresses of storage
      // that its own `noalias` would not cover (ADR 0048). Or a record
      // holding one, which the overlap check sees as one buffer.
      Type t = sig.params[i].type, e = elementType(t);
      bool buffer = mlir::isa<SliceType, ArrayType>(t) && e && isScalar(e);
      if (!buffer && buffersOfPlainRecord(t) != 1)
        continue;
      bool alone = true;
      for (size_t j = 0; j < sig.params.size(); ++j)
        alone &= j == i || !(lent(sig.params[i], sig.params[j]) ||
                             shareRegion(sig.params[i], sig.params[j]));
      if (alone)
        marked.push_back(int64_t(i));
    }
    if (marked.size() > 1) {
      fn->setAttr("pia.apart", b_.getDenseI64ArrayAttr(marked));
      // The name the overlap goals at its calls give it (pia.apart_of).
      fn->setAttr("pia.apart_name", b_.getStringAttr(sig.name));
    }
  }

  bool isScalar(Type t) {
    return mlir::isa<IntType, mlir::FloatType>(t) || isBool(t);
  }

  // How many buffers a record of scalars and slices of scalars holds, or
  // 2 for anything else: a spec field, which codegen erases, would move
  // the indices of the leaves after it, and an array field or a buffer of
  // records lowers to buffers the overlap check does not tell apart.
  unsigned buffersOfPlainRecord(Type t) {
    auto r = mlir::dyn_cast<RecordType>(t);
    if (!r)
      return 2;
    unsigned n = 0;
    for (auto [i, f] : llvm::enumerate(r.getFieldTypes())) {
      if (r.isSpecField(i))
        return 2;
      if (isScalar(f))
        continue;
      if (mlir::isa<RecordType>(f))
        n += buffersOfPlainRecord(f);
      else if (Type e = elementType(f);
               mlir::isa<SliceType>(f) && e && isScalar(e))
        ++n;
      else
        return 2;
    }
    return std::min(n, 2u);
  }

  // Whether the callee may write through parameter `p`: `out`, `inout` or
  // `mutable`.
  static bool mayWriteThrough(const sema::Param &p) {
    return writes(p) || sema::hasModifier(p.modifiers, "mutable");
  }

  // Whether a value of type `t` is, or holds, a buffer that a call
  // passes by reference.
  // A spec field is not one: codegen erases it, so a ghost `[u16]` in a
  // record holds no storage a call could write (#1238).
  bool holdsBuffer(Type t) {
    return t && (mlir::isa<ArrayType, SliceType>(t) ||
                 mayBorrow(t, 0, /*inCode=*/true));
  }

  // The local or parameter an argument names, through fields and
  // indexing; null for anything else.
  BindingPtr rootOf(const Node &a) {
    const Node *r = &a;
    while ((r->kind == NodeKind::Field || r->kind == NodeKind::Index) &&
           !r->kids.empty())
      r = r->kids[0].get();
    if (r->kind == NodeKind::Name && r->flags.empty())
      return lookup(r->text);
    return nullptr;
  }

  // The locals and parameters whose storage a value holds without
  // borrowing it: the name it reads, and what that local holds, or what
  // a record it builds holds (#677).
  std::vector<BindingPtr> heldBy(const Node &a) {
    if (auto it = held_.find(&a); it != held_.end())
      return it->second;
    std::vector<BindingPtr> out;
    // A field of a record a match took apart holds storage of its own.
    if (a.kind == NodeKind::Field && a.kids[0]->kind == NodeKind::Name &&
        a.kids[0]->flags.empty())
      if (BindingPtr b = lookup(a.kids[0]->text); b && b->taken)
        return out;
    if (BindingPtr b = rootOf(a)) {
      addLenders(out, {b});
      addLenders(out, b->holds);
    }
    return out;
  }

  // The locals and parameters an argument's storage may belong to: its
  // root name, through fields and indexing, what any part of it borrows
  // from, and what it holds. Empty for a fresh value.
  std::vector<BindingPtr> storageOf(const Node &a) {
    std::vector<BindingPtr> out = lendersOf(a);
    addLenders(out, heldBy(a));
    const Node *r = &a;
    while ((r->kind == NodeKind::Field || r->kind == NodeKind::Index) &&
           !r->kids.empty()) {
      r = r->kids[0].get();
      addLenders(out, lendersOf(*r));
    }
    if (r->kind == NodeKind::Name && r->flags.empty())
      if (BindingPtr b = lookup(r->text)) {
        addLenders(out, {b});
        addLenders(out, b->lenders);
      }
    return out;
  }

  // A buffer argument as elements [lo, hi) of a buffer that is not itself
  // a slice of one, in `usize`: `zs.[2 .. 6].[1 .. 3]` is [3, 5) of `zs`.
  struct Span {
    Value buffer, lo, hi;
  };
  // The buffer a buffer value is a view of, through any number of
  // slices; null for a value that is not a buffer.
  static Value bufferOf(Value v) {
    if (!mlir::isa<ArrayType, SliceType>(v.getType()))
      return {};
    while (auto s = v.getDefiningOp<SliceOp>())
      v = s.getBuffer();
    return v;
  }

  // The slice a `cast` view was made from (genCast marks it `pia.within`:
  // it covers its source's bytes and no others); null for any other value.
  static Value castSource(Value v) {
    auto view = v.getDefiningOp<ViewOp>();
    if (!view || !view->hasAttr("pia.within"))
      return {};
    auto from = view.getAddress().getDefiningOp<FromIndexOp>();
    auto at = from ? from.getInput().getDefiningOp<AddressOp>() : AddressOp();
    return at ? at.getSlice() : Value();
  }

  // The buffer whose storage a buffer value lies in, through slices and
  // casts. Only the overlap checks use it: a cast view holds elements of
  // another type, so a write through it is not a write of its source's
  // elements as such (forgetBuffers looks at bufferOf).
  static Value storageBuffer(Value v) {
    Value b = bufferOf(v);
    while (b)
      if (Value src = castSource(b))
        b = bufferOf(src);
      else
        break;
    return b;
  }

  // The span of storageBuffer that a buffer value covers. A cast view
  // covers its source's span; a slice of one covers no more, counted in
  // the view's elements, so it is given the whole view's span.
  Span spanOf(Location l, Value v) {
    auto usize = [&](Value i) {
      return create<FromIndexOp>(l, types_.usize(), i).getResult();
    };
    if (Value src = castSource(v))
      return spanOf(l, src);
    auto s = v.getDefiningOp<SliceOp>();
    if (s && castSource(bufferOf(s.getBuffer())))
      return spanOf(l, s.getBuffer());
    if (!s) {
      Value len = create<LenOp>(l, b_.getIndexType(), v);
      Value zero = create<mlir::arith::ConstantIndexOp>(l, 0);
      return Span{v, usize(zero), usize(len)};
    }
    Span outer = spanOf(l, s.getBuffer());
    // The slice's bounds goals make these sums exact.
    auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
    Value lo = exactWrap(
        create<AddOp>(l, types_.usize(), outer.lo, usize(s.getLo()), wrap));
    Value hi = exactWrap(
        create<AddOp>(l, types_.usize(), outer.lo, usize(s.getHi()), wrap));
    return Span{outer.buffer, lo, hi};
  }

  // Whether two buffer values are one: the same value, or the same field
  // of one record, as two reads of `a.mem` are.
  static bool sameStorage(Value a, Value b) {
    if (a == b)
      return true;
    auto fa = a.getDefiningOp<FieldOp>(), fb = b.getDefiningOp<FieldOp>();
    return fa && fb && fa.getField() == fb.getField() &&
           sameStorage(fa->getOperand(0), fb->getOperand(0));
  }

  // Where a buffer value's storage is: a value no field read or slice
  // made, and the fields read from it, outermost first. Reads through
  // records rebuilt from their fields, as a call that writes `m.a` rebuilds
  // `m`, follow the field each was built from, so `m.b.s` read before and
  // after the call name one storage.
  using StorageKey = std::pair<Value, std::vector<llvm::StringRef>>;
  static StorageKey storageKey(Value v) {
    if (auto s = v.getDefiningOp<SliceOp>())
      return storageKey(s.getBuffer());
    auto f = v.getDefiningOp<FieldOp>();
    if (!f)
      return {v, {}};
    StorageKey base = storageKey(f->getOperand(0));
    if (base.second.empty())
      if (auto rec = base.first.getDefiningOp<RecordOp>()) {
        auto rt = mlir::cast<RecordType>(rec.getType());
        if (std::optional<unsigned> i = rt.fieldIndex(f.getField()))
          return storageKey(rec->getOperand(*i));
      }
    base.second.push_back(f.getField());
    return base;
  }

  // A field read through records rebuilt from their fields, as `p.r <- v`
  // rebuilds `p`: the value the field was built from, or the read itself.
  static Value fieldSource(Value v) {
    while (auto f = v.getDefiningOp<FieldOp>()) {
      auto rec = f->getOperand(0).getDefiningOp<RecordOp>();
      if (!rec)
        break;
      auto rt = mlir::cast<RecordType>(rec.getType());
      std::optional<unsigned> i = rt.fieldIndex(f.getField());
      if (!i)
        break;
      v = rec->getOperand(*i);
    }
    return v;
  }

  // Whether two buffers are different borrowed buffer fields of one
  // record. Those are apart: a record literal, and an assignment to one of
  // its fields, prove each borrowed buffer it holds apart from the others
  // (checkApartFields), so a hash table may pass its keys, values and tags
  // to one kernel.
  static bool distinctFields(Value a, Value b) {
    auto fa = a.getDefiningOp<FieldOp>();
    auto fb = b.getDefiningOp<FieldOp>();
    return fa && fb && fa.getField() != fb.getField() &&
           mlir::isa<SliceType>(fa.getType()) &&
           mlir::isa<SliceType>(fb.getType()) &&
           sameStorage(fieldSource(fa->getOperand(0)),
                       fieldSource(fb->getOperand(0)));
  }

  // Whether two buffers, or records holding buffers, are read through
  // paths of fields from one value that part at fields owning their
  // slices, as `m.kp.seps.slot` and `m.up.kids.slot` part at `kp` and
  // `up`, or `m.t.keys.slot` and the slab `m.t.sb.sp` at `keys` and `sb`.
  // Each owner holds its slices alone, as a lease does its block, so the
  // two are apart.
  bool apartOwned(Value a, Value b) {
    auto path = [](Value v, std::vector<FieldOp> &out) {
      while (auto f = v.getDefiningOp<FieldOp>()) {
        out.push_back(f);
        v = f->getOperand(0);
      }
      std::reverse(out.begin(), out.end());
      return v;
    };
    std::vector<FieldOp> pa, pb;
    if (path(a, pa) != path(b, pb))
      return false;
    for (size_t i = 0; i < pa.size() && i < pb.size(); ++i) {
      if (pa[i].getField() == pb[i].getField())
        continue;
      return ownsSlicesWithin(pa[i].getType()) &&
             ownsSlicesWithin(pb[i].getType());
    }
    return false;
  }

  // A record's borrowed buffer fields must share no storage, so that a
  // call may pass two of them, one to be written (distinctFields): each
  // pair of `fields` (the field's name, the node of its value, and the
  // value), when one is new. Two lent by one region are apart, as two
  // arguments are (checkDisjointArguments); two views of one buffer, or a
  // buffer and a field of the record, are an error.
  bool checkApartFields(
      const RecordType &rt,
      const std::vector<std::tuple<std::string, const Node *, Value>> &fields,
      size_t firstNew) {
    for (size_t i = 0; i < fields.size(); ++i)
      for (size_t j = std::max(i + 1, firstNew); j < fields.size(); ++j) {
        auto &[ni, ai, vi] = fields[i];
        auto &[nj, aj, vj] = fields[j];
        if (!mlir::isa<SliceType>(vi.getType()) ||
            !mlir::isa<SliceType>(vj.getType()))
          continue;
        Value bx = bufferOf(vi), by = bufferOf(vj);
        Value sx = storageBuffer(vi), sy = storageBuffer(vj);
        // Two views of one buffer, as a heap carved from one mapping holds
        // (#1018): apart when their spans do not overlap. One buffer
        // given whole to both stays an error.
        bool whole = sx && sy &&
                     sameStorage(fieldSource(vi), fieldSource(sx)) &&
                     sameStorage(fieldSource(vj), fieldSource(sy));
        if (!whole && sx && sy &&
            sameStorage(fieldSource(sx), fieldSource(sy)) &&
            !(bx && by && distinctFields(bx, by))) {
          const Node *at = aj ? aj : ai;
          Location l = at ? loc(*at) : vj.getLoc();
          apartGoal(l, spanOf(l, vi), spanOf(l, vj),
                    "the fields '" + ni + "' and '" + nj + "' of " +
                        typeName(rt) + " do not overlap",
                    "");
          continue;
        }
        bool shared = bx && by &&
                      sameStorage(fieldSource(bx), fieldSource(by)) &&
                      !distinctFields(bx, by);
        if (!shared && ai && aj) {
          std::vector<BindingPtr> a = storageOf(*ai), b = storageOf(*aj);
          shared = llvm::any_of(a, [&](const BindingPtr &x) {
            return !x->region && llvm::is_contained(b, x);
          });
        }
        if (shared) {
          fail(aj ? *aj : *ai,
               "the fields '" + ni + "' and '" + nj + "' of " + typeName(rt) +
                   " may share storage: a record's borrowed buffers must be "
                   "apart, so that a call may write one while it reads "
                   "another");
          return false;
        }
      }
    return true;
  }

  // Whether the callee's signature says one of two parameters is borrowed
  // from the other (`borrowed(m)`), so that its proof already allows for
  // them to share storage.
  static bool lent(const sema::Param &p, const sema::Param &q) {
    return p.lender == q.name || q.lender == p.name;
  }

  // Whether two parameters' types name a region in common (ADR 0042). That
  // is an allocator in common: an allocator and what it lent share
  // storage, which the callee's types allow for, but two buffers it lent
  // are apart, and two views of one buffer still need the goal (#677).
  static bool shareRegion(const sema::Param &p, const sema::Param &q) {
    return llvm::any_of(p.regions, [&](const std::string &r) {
      return llvm::is_contained(q.regions, r);
    });
  }

  // The callee is proved with each parameter its own buffer, and code
  // passes buffers by reference, so an argument it may write must share
  // no storage with any other buffer argument: otherwise a write through
  // one changes what the other reads, and the proof says nothing about
  // the result. Arguments whose storage belongs to different locals and
  // parameters are apart; two views of one buffer get a goal that they
  // overlap in no element. This is also what lets codegen tell LLVM that
  // the parameters do not alias.
  bool checkDisjointArguments(const Node &n, const sema::FuncSig &sig,
                              const std::vector<const Node *> &args,
                              llvm::ArrayRef<Value> operands) {
    if (args.size() != sig.params.size() || operands.size() != args.size())
      return true;
    std::vector<std::optional<std::vector<BindingPtr>>> storage(args.size());
    auto storageAt = [&](size_t i) -> const std::vector<BindingPtr> & {
      if (!storage[i])
        storage[i] = storageOf(*args[i]);
      return *storage[i];
    };
    for (size_t i = 0; i < args.size(); ++i) {
      if (!mayWriteThrough(sig.params[i]) ||
          !holdsBuffer(operands[i].getType()))
        continue;
      for (size_t j = 0; j < args.size(); ++j) {
        if (j == i || !holdsBuffer(operands[j].getType()) ||
            lent(sig.params[i], sig.params[j]))
          continue;
        // Codegen erases a spec parameter and its argument (ADR 0058), so
        // spec state shares no storage with a buffer code passes; a spec
        // snapshot of a buffer is a value, not a view of it (#976).
        if (sig.params[i].spec != sig.params[j].spec)
          continue;
        // Each pair once, when both may be written.
        if (j < i && mayWriteThrough(sig.params[j]))
          continue;
        std::string what = "the arguments for '" + sig.params[i].name +
                           "' and '" + sig.params[j].name + "' of '" +
                           sig.name + "'";
        Value bx = bufferOf(operands[i]), by = bufferOf(operands[j]);
        if (bx && by && (distinctFields(bx, by) || apartOwned(bx, by)))
          continue;
        // A record of buffers, such as a slab, kept in one owner, and a
        // buffer kept in another.
        if (apartOwned(operands[i], operands[j]))
          continue;
        bool one = bx && by && sameStorage(bx, by);
        if (!one) {
          // Two cast views of one buffer, or one and a slice of it.
          Value sx = storageBuffer(operands[i]),
                sy = storageBuffer(operands[j]);
          one = sx && sy && sameStorage(sx, sy);
        }
        if (!one) {
          const std::vector<BindingPtr> &a = storageAt(i), &b = storageAt(j);
          // A region in common is an allocator in common, not storage:
          // two buffers from one arena are apart.
          if (llvm::none_of(a, [&](const BindingPtr &x) {
                return !x->region && llvm::is_contained(b, x);
              }))
            continue;
          // One lives in the storage of the other, as a vector does in its
          // allocator's, which the callee's types allow for; but not one
          // object passed twice, nor two that borrow one buffer.
          if (shareRegion(sig.params[i], sig.params[j])) {
            BindingPtr x = rootOf(*args[i]), y = rootOf(*args[j]);
            if (x && y && x != y &&
                (llvm::is_contained(b, x) || llvm::is_contained(a, y)))
              continue;
          }
          fail(*args[j], what + " may share storage, and '" +
                             sig.params[i].name +
                             "' may be written: pass views of one buffer "
                             "that do not overlap, as in 'xs.[0 .. k]' and "
                             "'xs.[k .. n]'");
          return false;
        }
        Location l = loc(*args[j]);
        // The callee's `noalias` rests on this goal (ADR 0098).
        apartGoal(l, spanOf(l, operands[i]), spanOf(l, operands[j]),
                  what + " do not overlap", sig.name);
      }
    }
    return true;
  }

  // A goal that two spans of one buffer share no element: they are
  // apart, or one is empty. `of` names the callee whose `noalias` rests
  // on it, if any.
  void apartGoal(Location l, const Span &x, const Span &y,
                 const std::string &claim, const std::string &of) {
    Value apart =
        create<mlir::arith::OrIOp>(l, cmp(l, CmpPredicate::le, x.hi, y.lo),
                                   cmp(l, CmpPredicate::le, y.hi, x.lo));
    Value empty =
        create<mlir::arith::OrIOp>(l, cmp(l, CmpPredicate::eq, x.lo, x.hi),
                                   cmp(l, CmpPredicate::eq, y.lo, y.hi));
    auto o = create<contract::ObligationOp>(
        l, contract::ObligationKind::requires_,
        create<mlir::arith::OrIOp>(l, apart, empty));
    o->setAttr("pia.claim", b_.getStringAttr(claim));
    if (!of.empty())
      o->setAttr("pia.apart_of", b_.getStringAttr(of));
  }

  R genCall(const Node &n, const sema::FuncSig &sig,
            const std::vector<const Node *> &written,
            const std::vector<std::optional<TV>> *early = nullptr) {
    // A callee that reaches statics' instances takes their buffers after
    // its written parameters; the caller passes its own, by the same names
    // (ADR 0120, section 2).
    ensureStaticParams(sig);
    std::vector<const Node *> withStatics;
    if (written.size() < sig.params.size() &&
        sig.params[written.size()].isStatic) {
      withStatics = written;
      for (size_t i = written.size(); i < sig.params.size(); ++i)
        withStatics.push_back(
            keep(syntax::makeNode(NodeKind::Name, n.loc, sig.params[i].name)));
    }
    const std::vector<const Node *> &args =
        withStatics.empty() ? written : withStatics;
    // A requirement a box over a concept cannot forward (ADR 0046).
    if (sig.item)
      if (std::string why = boxUncallable(*sig.item); !why.empty())
        return fail(n, why);
    if (args.size() == sig.params.size() &&
        !(sig.item && hasFlag(*sig.item, "lemma")) &&
        !checkFootprintCall(n, sig, args))
      return std::nullopt;
    if (args.size() != sig.params.size())
      return fail(n, "'" + sig.name + "' takes " +
                         plural(sig.params.size(), "argument") + ", given " +
                         std::to_string(args.size()) +
                         "; partial application is not supported yet");
    // `: u8 -> u8`: the closure the body makes, inferred first.
    if (!sig.result && sig.arrowResult)
      if (auto it = sigs_.find(sig.name); it != sigs_.end() && &it->second == &sig)
        inferResult(it->second, *sig.item);
    if (!sig.result)
      return fail(n, "'" + sig.name + "' is used before its return type is "
                     "known; annotate it, as in 'let " + sig.name +
                     " ... : T = ...'");
    if (sig.item && hasFlag(*sig.item, "spec") && !contract_ && !ghost_ &&
        !isTargetValue(sig))
      return fail(n, "'" + sig.name + "' is a spec function, so it can be "
                     "used only in contracts, spec functions and lemmas");
    if (effectful_.count(sig.name) && (contract_ || ghost_))
      return fail(n, "this lambda writes a captured variable, so it cannot "
                     "be called in a contract (ADR 0044, section 6)");
    if (sig.item && hasFlag(*sig.item, "lemma") && contract_)
      return fail(n, "'" + sig.name + "' is a lemma: call it as a statement, "
                     "and its postcondition holds after the call");
    {
      std::string symbol;
      bool foreign = sig.item && sig.item->kids.size() > 3 &&
                     externSymbol(*sig.item->kids[3], symbol);
      bool contracted = false;
      if (foreign)
        for (const syntax::NodePtr &c : sig.item->kids[2]->kids)
          contracted |= c->kind == NodeKind::Requires ||
                        c->kind == NodeKind::Ensures;
      bool isUnsafe = unsafeAt_ == &n;
      if (foreign && !contracted && !isUnsafe)
        return fail(n, "'" + sig.name + "' is a foreign function without a "
                       "contract, so only 'unsafe " + sig.name + " ...' can "
                       "call it; or give its declaration a 'requires' or "
                       "'ensures', even 'ensures true'");
      if (isUnsafe && !(foreign && !contracted))
        return fail(n, "'unsafe' marks a call of a foreign function without "
                       "a contract, and '" + sig.name + "' is not one; "
                       "call it without 'unsafe'");
    }
    // A lemma's call is erased from code, so its arguments are
    // specification, which may use spec functions, `int` and `real`.
    bool savedGhost = ghost_;
    if (sig.item && hasFlag(*sig.item, "lemma")) ghost_ = true;
    struct Restore {
      bool &flag, value;
      ~Restore() { flag = value; }
    } restoreGhost{ghost_, savedGhost}, restoreSpent{spentOk_, spentOk_};
    if (sig.item && hasFlag(*sig.item, "lemma"))
      spentOk_ = true;
    llvm::SmallVector<Value> operands;
    size_t writesBefore = borrowedWrites_.size();
    for (size_t i = 0; i < args.size(); ++i) {
      // A spec parameter's argument is specification (ADR 0058). One the
      // callee may write must be spec state itself, since codegen erases
      // the write: a code buffer would not change at run time.
      bool specArg = sig.params[i].spec && !contract_ && !ghost_;
      if (specArg && writes(sig.params[i])) {
        BindingPtr sb =
            args[i]->kind == NodeKind::Name && args[i]->flags.empty()
                ? lookup(args[i]->text)
                : nullptr;
        if (!sb || !sb->spec)
          return fail(*args[i], "'" + sig.params[i].name + "' of '" + sig.name +
                                    "' is a spec parameter that "
                                    "it may write, so pass a spec local or "
                                    "spec parameter by name (ADR 0058)");
      }
      if (specArg)
        contract_ = true;
      // A static's buffer, after the written arguments, was not made
      // early: `early` has one entry per written argument.
      R a = early && i < early->size() && (*early)[i] ? (*early)[i]
            : types_.borrowedArrow(sig.params[i].type)
                ? genBorrowedArgument(*args[i], sig, i)
                : genExpr(*args[i], sig.params[i].type);
      if (specArg)
        contract_ = false;
      if (!a) return a;
      R c = coerce(*a, sig.params[i].type, *args[i]);
      if (!c) return c;
      if (writes(sig.params[i]) && isConstantData(c->value))
        return fail(*args[i], "constant data cannot be passed to '" +
                                  sig.params[i].name + "', which is 'out' or "
                                  "'inout'");
      if (!sema::hasModifier(sig.params[i].modifiers, "moved"))
        unconsume(*args[i]);
      else if (!moveArgument(*args[i], c->type, sig, sig.params[i]))
        return std::nullopt;
      if (!emptyBox(*args[i], c->type, sig, sig.params[i]) ||
          !fullForGeneric(*args[i], *c, sig, i))
        return std::nullopt;
      // A write ends the lender's loans (ADR 0103): `out` makes it anew,
      // and `inout` may replace the buffers its loans view, unless the
      // parameter is `@keeps`, which the callee proves it does not.
      const sema::Param &param = sig.params[i];
      bool isOut = sema::hasModifier(param.modifiers, "out");
      bool isInout = !isOut && sema::hasModifier(param.modifiers, "inout");
      if ((isOut || (isInout && !param.keeps)) && !param.spec &&
          args[i]->kind == NodeKind::Name && args[i]->flags.empty())
        if (BindingPtr b = lookup(args[i]->text))
          if (!notLent(
                  b, *args[i],
                  isOut ? "passed to '" + param.name + "', which makes it anew,"
                        : "passed to '" + sig.name + "', whose '" + param.name +
                              "' is not '@keeps' and so "
                              "may move what it lent,"))
            return std::nullopt;
      if ((isOut || (isInout && !param.keeps)) && !param.spec &&
          !keepsStorage(*args[i], c->type,
                        "it cannot be passed to '" + sig.name + "', whose '" +
                            param.name + "' is not '@keeps'"))
        return std::nullopt;
      operands.push_back(c->value);
    }
    Lenders lenders;
    // A result that mentions a region borrows what the arguments for that
    // region's parameters borrow, not the arguments themselves: so `alloc
    // v.alloc n` does not lend `v` to the buffer it stores in `v`.
    if (!sig.resultRegions.empty() && !contract_ && !ghost_) {
      if (sig.lentType) lentTypes_.insert(sig.lentType.getAsOpaquePointer());
      addLenders(lenders, regionLenders(sig, sig.resultRegions, args));
    }
    if (!sig.resultLender.empty() && !contract_ && !ghost_) {
      if (sig.lentType) lentTypes_.insert(sig.lentType.getAsOpaquePointer());
      size_t i = 0;
      while (sig.params[i].name != sig.resultLender) ++i;
      const Node &a = *args[i];
      lenders = lendersOf(a);
      BindingPtr b = a.kind == NodeKind::Name && a.flags.empty()
                         ? lookup(a.text)
                         : nullptr;
      if (b)
        addLenders(lenders, {b});
      else if (lenders.empty())
        return fail(a, "the result of '" + sig.name + "' is borrowed from '" +
                           sig.params[i].name + "', so this argument must "
                           "be a named value, whose scope the borrow can "
                           "end in; bind it with 'let' first");
    }
    // Each `out` or `inout` argument gets the callee's new value: a mutable
    // variable, or a field of one, as in `take g.small`, which rebuilds `g`
    // with that field replaced.
    struct Rebind {
      BindingPtr b;
      std::vector<std::string> path;  // fields from `b`, outermost first
    };
    std::vector<Rebind> rebind;
    for (size_t i : threaded(sig)) {
      const Node &a = *args[i];
      std::vector<std::string> path;
      const Node *root = &a;
      while (root->kind == NodeKind::Field && !root->kids.empty()) {
        path.insert(path.begin(), root->text);
        root = root->kids[0].get();
      }
      BindingPtr b = root->kind == NodeKind::Name && root->flags.empty()
                         ? lookup(root->text)
                         : nullptr;
      if (contract_ || ghost_) {
        rebind.push_back({nullptr, {}});
        continue;
      }
      if (b && b->isMutable && !path.empty() &&
          !notLent(b, *root, "given a new field"))
        return std::nullopt;
      if (!b || !b->isMutable)
        return fail(a, "'" + sig.params[i].name + "' of '" + sig.name +
                           "' is '" + (sema::hasModifier(sig.params[i].modifiers,
                                                         "out") ? "out" : "inout") +
                           "', so the call gives it a new value: pass a "
                           "mutable variable, as in 'let x : mutable " +
                           typeName(sig.params[i].type) + " = ...'");
      rebind.push_back({b, std::move(path)});
    }
    // An `out` or `inout` buffer is written in place, not rebound, so its
    // argument must be a buffer the caller may write itself: the same rule
    // as `a.[i] <- v` (#1166). Otherwise a read-only parameter, or a 'cast'
    // view, could be written through the callee.
    if (!contract_ && !ghost_)
      for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i) {
        const sema::Param &p = sig.params[i];
        bool out = sema::hasModifier(p.modifiers, "out");
        if (!(out || sema::hasModifier(p.modifiers, "inout")) || !p.type ||
            !mlir::isa<ArrayType, SliceType>(p.type))
          continue;
        const Node &a = *args[i];
        if (writableArgument(a))
          continue;
        return fail(a, "'" + p.name + "' of '" + sig.name + "' is '" +
                           (out ? "out" : "inout") +
                           "', so the call writes its elements: pass a "
                           "buffer you may write, an 'out' or 'inout' "
                           "parameter or a 'mutable' local");
      }
    if (!contract_ && !ghost_ &&
        !(sig.item &&
          (hasFlag(*sig.item, "spec") || hasFlag(*sig.item, "lemma"))) &&
        !checkDisjointArguments(n, sig, args, operands))
      return std::nullopt;
    // In a definition check, a requirement's precondition is a goal at
    // each call, which its uninterpreted function cannot raise itself
    // (ADR 0044: an arrow with `requires` proved once). One that writes or
    // returns a record is called on its contract, which raises it (#770).
    if (checking_ && !contract_ && !ghost_ && sig.item &&
        sig.item->kind == NodeKind::SigVal && sig.result && !effectful(sig) &&
        std::any_of(promisedSigs_.begin(), promisedSigs_.end(),
                    [&](const sema::FuncSig &r) { return &r == &sig; })) {
      pushScope();
      for (size_t i = 0; i < sig.params.size() && i < operands.size(); ++i)
        bind(sig.params[i].name, operands[i], sig.params[i].type, false);
      // The calls that state the precondition are marked, so that an
      // instance, whose concrete callee checks its own precondition, is
      // still matched call for call against this proof.
      mlir::Block *at = b_.getInsertionBlock();
      mlir::Operation *before = at->empty() ? nullptr : &at->back();
      for (const syntax::NodePtr &c : sig.item->kids[2]->kids) {
        if (c->kind != NodeKind::Requires) continue;
        R p = genPredicate(*c->kids[0]);
        if (!p) {
          popScope();
          return std::nullopt;
        }
        create<contract::AssertOp>(loc(n), p->value);
      }
      for (auto it = before ? std::next(before->getIterator()) : at->begin();
           it != at->end(); ++it)
        it->walk([&](mlir::func::CallOp c) {
          c->setAttr("pia.requirement_pre", b_.getUnitAttr());
        });
      popScope();
    }
    R out = emitCall(n, sig, operands);
    if (out)
      for (size_t k = 0; k < rebind.size(); ++k) {
        BindingPtr b = rebind[k].b;
        if (!b) continue;
        b->value = withField(loc(n), b->value, rebind[k].path, 0,
                             threadedResults_[k]);
        // A closure's referenced captures see what the call wrote.
        if (rebind[k].path.empty())
          if (auto rt = mlir::dyn_cast<RecordType>(b->type))
            for (auto &[field, target] : b->refs)
              if (std::optional<unsigned> i = rt.fieldIndex(field))
                target->value = create<FieldOp>(loc(n), rt.getFieldTypes()[*i],
                                                b->value, field)
                                    .getResult();
      }
    // An `out` or `inout` argument that borrows its buffers wrote its
    // lenders' storage through the call, as `bump c` does when `c` holds a
    // slice lent from `x` (#1209): each lender's buffers take unknown
    // elements, all but those the argument is itself, which the call's
    // write already reached.
    if (out && !contract_ && !ghost_)
      for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i) {
        const sema::Param &p = sig.params[i];
        if (p.spec || !p.type || !holdsSlice(p.type) ||
            !(sema::hasModifier(p.modifiers, "out") ||
              sema::hasModifier(p.modifiers, "inout")))
          continue;
        const Node *root = args[i];
        while (root->kind == NodeKind::Field && !root->kids.empty())
          root = root->kids[0].get();
        BindingPtr rb = root->kind == NodeKind::Name && root->flags.empty()
                            ? lookup(root->text)
                            : nullptr;
        if (!rb || !lendsStorage(rb))
          continue;
        // The call may write only elements of the argument's slices'
        // types, as `a.[i] <- v` writes only `v`'s.
        llvm::SmallVector<Value> self;
        llvm::SmallVector<mlir::Operation *> fieldReads;
        sliceLeaves(loc(n), operands[i], p.type, self, fieldReads);
        llvm::SmallVector<Type> elems;
        for (Value v : self)
          if (Type e = elementType(v.getType()); !llvm::is_contained(elems, e))
            elems.push_back(e);
        bool ok = llvm::all_of(elems, [&](Type elem) {
          return wroteThrough(*args[i], rb, self, elem);
        });
        // The field reads sliceLeaves made only to name the argument's
        // buffers are not code: left in, they would keep the record alive
        // in the proof.
        eraseDeadFields(fieldReads);
        if (!ok)
          return std::nullopt;
      }
    // A `@keeps` call kept the storage its argument's loans view, but may
    // have written its elements: what those loans read is unknown now
    // (ADR 0103, step 2).
    if (out && !contract_ && !ghost_) {
      // A borrower the call itself rebinds, as `push m v x` rebinds `v`,
      // holds the callee's new value, which its postconditions describe.
      std::vector<size_t> through = threaded(sig);
      std::set<Binding *> rebound;
      for (const Rebind &r : rebind)
        if (r.b)
          rebound.insert(r.b.get());
      for (size_t k = 0; k < through.size() && k < rebind.size(); ++k)
        if (rebind[k].b && rebind[k].path.empty() &&
            sig.params[through[k]].keeps)
          forgetLoans(loc(n), rebind[k].b, rebound);
    }
    // A lambda passed for a borrowed reference that writes what it
    // captures stored its closure back: the captured variables are read
    // from it, any value of their types as far as the verifier knows.
    if (out)
      for (size_t k = writesBefore; k < borrowedWrites_.size(); ++k) {
        const BorrowedWrite &w = borrowedWrites_[k];
        auto rt = mlir::cast<RecordType>(w.closureType);
        R c = emitCall(n, sigs_.at(w.unpack), {w.env});
        if (!c)
          return c;
        for (auto &[field, target] : w.refs)
          if (std::optional<unsigned> i = rt.fieldIndex(field))
            target->value =
                create<FieldOp>(loc(n), rt.getFieldTypes()[*i], c->value, field)
                    .getResult();
      }
    borrowedWrites_.resize(writesBefore);
    // `(v : borrowed(m) inout mutable vec)`: the new value may hold a loan
    // from the argument passed as `m`, as `push m v x` stores a buffer from
    // `m` in `v`.
    if (out && !contract_ && !ghost_) {
      std::vector<size_t> through = threaded(sig);
      for (size_t k = 0; k < through.size(); ++k) {
        const sema::Param &p = sig.params[through[k]];
        // Not the record itself: its own field, written back into it, is
        // lent from it only through that field's regions (#972).
        if (!p.regions.empty() && rebind[k].b) {
          Lenders from = regionLenders(sig, p.regions, args);
          llvm::erase_if(from,
                         [&](const BindingPtr &x) { return x == rebind[k].b; });
          addLenders(rebind[k].b->lenders, from);
        }
        if (p.lender.empty() || !rebind[k].b) continue;
        size_t i = 0;
        while (sig.params[i].name != p.lender) ++i;
        Lenders from = lendersOf(*args[i]);
        if (args[i]->kind == NodeKind::Name && args[i]->flags.empty())
          if (BindingPtr x = lookup(args[i]->text)) addLenders(from, {x});
        if (from.empty())
          return fail(*args[i], "'" + p.name + "' of '" + sig.name +
                                    "' may borrow from '" + p.lender +
                                    "', so this argument must be a named "
                                    "value; bind it with 'let' first");
        addLenders(rebind[k].b->lenders, from);
      }
    }
    // Recorded even when empty: a call's result borrows only what its
    // result type says.
    if (out) lent_[&n] = std::move(lenders);
    if (out && (!sig.resultLender.empty() || sig.lentFromRegion) &&
        (sema::hasModifier(sig.lentModifiers, "out") ||
         sema::hasModifier(sig.lentModifiers, "inout") ||
         sema::hasModifier(sig.lentModifiers, "mutable")))
      writable_.insert(&n);
    return out;
  }

  // A call of a generic function: the type arguments come from `targs`
  // (`f<u8, t = u16>`), then from the arguments whose written types mention
  // a type parameter, then from the type the call is expected to have. The
  // call goes to the instance for those arguments, `f<u8>`, which is made
  // on first use and generated after the current function.
  R genGenericCall(const Node &n, const sema::FuncSig &generic,
                   const Node *targs, const std::vector<const Node *> &args,
                   Type expected,
                   const std::map<std::string, Type> *preBound = nullptr) {
    const std::vector<std::string> &params = generic.typeParams;
    std::map<std::string, Type> bound;
    std::map<std::string, std::string> named;
    // A lemma's arguments are spec, including those generated early to
    // deduce its type arguments.
    struct GhostScope {
      bool &flag, value;
      ~GhostScope() { flag = value; }
    } ghostScope{ghost_, ghost_};
    if (generic.item && hasFlag(*generic.item, "lemma")) ghost_ = true;
    if (!bindTypeArgs(generic, targs, bound, &named)) return std::nullopt;
    // What a higher-order call deduced from its function arguments.
    if (preBound)
      for (auto &[t, type] : *preBound) bound.emplace(t, type);

    std::vector<const Node *> valueParams = valueParamsOf(generic);
    if (args.size() != valueParams.size())
      return fail(n, "'" + generic.name + "' takes " +
                         plural(valueParams.size(), "argument") + ", given " +
                         std::to_string(args.size()) +
                         "; partial application is not supported yet");

    // Arguments whose types mention a type parameter not yet known are
    // generated first, on their own, and their types bind the parameters.
    std::vector<std::optional<TV>> early(args.size());
    for (size_t i = 0; i < args.size(); ++i) {
      const Node &p = *valueParams[i];
      if (p.kids.empty() || p.kids[0]->kind != NodeKind::Annot)
        return fail(p, "parameter '" + p.text +
                           "' needs a type annotation for now");
      const Node &annot = *p.kids[0];
      if (!mentionsUnbound(*annot.kids[1], params, bound)) continue;
      // A spec parameter's argument is specification (ADR 0058), whether
      // it is made here to deduce a type argument or later by genCall.
      bool savedContract = contract_;
      if (p.flags == "spec")
        contract_ = true;
      early[i] = genExpr(*args[i], Type());
      contract_ = savedContract;
      if (!early[i]) return std::nullopt;
      if (!types_.unify(annot, early[i]->type, params, bound))
        return fail(*args[i], "'" + p.text + "' cannot have type " +
                                  typeName(early[i]->type) + " here: " +
                                  clashMessage(annot, early[i]->type, bound));
    }
    if (const Node *retAnnot = retAnnotOf(generic))
      if (expected && !isUnit(expected))
        types_.unify(*retAnnot, expected, params, bound);
    for (const std::string &t : params)
      if (!bound.count(t))
        return fail(n, "cannot tell what '" + t + "' is in this call of '" +
                           generic.name + "'; give it, as in '" +
                           generic.name + "<" + t + " = u8>'");
    // `widen`, which boxes a value as a concept (ADR 0046, section 3): the
    // box would hide a @linear value's obligation to be released, and
    // could outlive what a borrowing value lends from.
    if (generic.item && hasFlag(*generic.item, "box_widen"))
      if (auto t = bound.find("t"); t != bound.end()) {
        if (isLinear(t->second))
          return fail(n, "a value of the @linear type " + typeName(t->second) +
                             " cannot be boxed as a concept: the box would "
                             "hide the obligation to release it (ADR 0046)");
        if (holdsRegionField(t->second))
          return fail(n, "a value of " + typeName(t->second) + " borrows, "
                             "and cannot be boxed as a concept: the box "
                             "could outlive its lender (ADR 0046)");
      }
    Choice choice;
    std::optional<std::string> why =
        constraintsUnmet(generic, bound, named, &choice);
    if (!why) {
      sema::FuncSig trialSig = generic;
      trialSig.typeArgs = bound;
      trialSig.result = Type();
      if (!substitute(trialSig, why) && !why) return std::nullopt;
    }
    if (options_.explanations && !checking_ &&
        n.loc.line == options_.explainLine) {
      options_.explanations->push_back(
          {n.loc, "the call of the generic '" + generic.name + "' has 1 "
                  "candidate"});
      options_.explanations->push_back(
          {n.loc, "  the generic '" + generic.name + "': " +
                      (why ? "removed: " + *why : "viable, and chosen")});
    }
    if (why) return fail(n, *why);
    sema::FuncSig *inst = genericInstance(generic, bound, choice);
    if (!inst) return std::nullopt;
    return genCall(n, *inst, args, &early);
  }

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
  };
  using Captures = std::vector<Capture>;

  // A function type as written: its parameters, its result, and the
  // contracts on its innermost arrow.
  struct Arrow {
    std::vector<const Node *> domains;  // Domain: modifiers, type, where?
    const Node *result = nullptr;
    const Node *contracts = nullptr;  // Contracts, or null
  };
  static Arrow arrowOf(const Node &type) {
    Arrow a;
    const Node *cur = &type;
    for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get()) {
      a.domains.push_back(cur->kids[0].get());
      if (cur->kids.size() > 2) a.contracts = cur->kids[2].get();
    }
    a.result = cur;
    return a;
  }

  std::string placeOf(const Node &n) const {
    return llvm::sys::path::filename(file_.getValue()).str() + ":" +
           std::to_string(n.loc.line) + ":" + std::to_string(n.loc.column);
  }

  static NodePtr annotOf(const Node &type, syntax::SourceLoc at) {
    if (type.kind == NodeKind::Annot) return syntax::clone(type);
    auto annot = syntax::makeNode(NodeKind::Annot, at);
    annot->add(syntax::makeNode(NodeKind::Modifiers, at));
    annot->add(syntax::clone(type));
    annot->add(syntax::makeNode(NodeKind::None, at));
    return annot;
  }

  static NodePtr retAnnotNode(NodePtr annot, syntax::SourceLoc at) {
    auto ret = syntax::makeNode(NodeKind::RetAnnot, at);
    ret->add(std::move(annot));
    ret->add(syntax::makeNode(NodeKind::Attrs, at));
    return ret;
  }

  static void relocateTree(Node &root, syntax::SourceLoc at) {
    syntax::preorder(root, [&](Node &n) {
      n.loc = at;
      return true;
    });
  }

  // Adds the contracts of `arrow` of kind `kind` to `to`, with the
  // arrow's parameter names renamed. With `at`, they are placed there, so
  // that a failure points at the argument that does not meet them.
  static void arrowContracts(const Arrow &arrow, NodeKind kind,
                             const std::map<std::string, std::string> &rename,
                             Node &to,
                             std::optional<syntax::SourceLoc> at = std::nullopt) {
    if (!arrow.contracts) return;
    for (const NodePtr &c : arrow.contracts->kids) {
      if (c->kind != kind) continue;
      NodePtr copy = syntax::clone(*c);
      if (at) relocateTree(*copy, *at);
      renameNames(*copy, rename, nullptr);
      if (copy->kids[0]->kind == NodeKind::Name)
        if (auto it = rename.find(copy->kids[0]->text); it != rename.end())
          copy->kids[0]->text = it->second;
      to.add(std::move(copy));
    }
  }

  // Makes the function a lambda stands for, once per lambda, and returns
  // its symbol. `arrow` is the type it is passed as, or null when a `let`
  // binds it. Its precondition is the arrow's, its own `requires` are
  // asserted at the start of its body, so they must follow from the
  // arrow's, and its postconditions are its own and the arrow's.
  std::optional<std::string> liftLambda(const Node &lam, const Arrow *arrow,
                                        const std::vector<std::string> &typeParams,
                                        const std::string &what,
                                        const Captures *caps = nullptr,
                                        const std::map<std::string, Type> *bound = nullptr) {
    static const std::map<std::string, Type> none;
    if (!bound) bound = &none;
    std::string symbol = "lambda@" + placeOf(lam);
    // A lambda that captures is the `apply` of its closure type, whose
    // first parameter holds the captures (ADR 0044, section 6).
    std::string closureType = closureName_.empty() ? symbol : closureName_;
    if (caps) symbol = "apply[" + closureType + "]";
    if (sigs_.count(symbol)) return symbol;
    syntax::SourceLoc at = lam.loc;
    std::vector<const Node *> lparams;
    const Node *ret = nullptr, *contracts = nullptr;
    for (size_t i = 0; i + 1 < lam.kids.size(); ++i) {
      const Node &k = *lam.kids[i];
      if (k.kind == NodeKind::LParam) lparams.push_back(&k);
      else if (k.kind == NodeKind::RetAnnot) ret = &k;
      else if (k.kind == NodeKind::Contracts) contracts = &k;
    }
    if (arrow && lparams.size() != arrow->domains.size()) {
      fail(lam, "this lambda takes " + plural(lparams.size(), "parameter") +
                    ", but " + what + " takes " +
                    plural(arrow->domains.size(), "argument") +
                    "; partial application comes later (ADR 0044, step 7)");
      return std::nullopt;
    }
    auto item = syntax::makeNode(NodeKind::LetItem, at, caps ? "apply" : symbol);
    Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
    if (caps) {
      Node *self = params->add(syntax::makeNode(NodeKind::Param, at, kSelf));
      self->add(annotOf(*syntax::makeNode(NodeKind::TypeName, at, closureType),
                        at));
      // A referenced capture is written through the closure, which the
      // call threads back to the caller.
      if (effectful(*caps)) {
        self->kids[0]->kids[0]->text = "inout mutable";
        effectful_.insert(symbol);
      }
    }
    std::map<std::string, std::string> rename;
    // A lambda bound by `let` with untyped parameters is generic: each
    // untyped parameter has an implicit type parameter (ADR 0044, section
    // 2). Explicit ones, `(t : type where Ord t)`, are kept as written.
    std::vector<std::string> generics;
    for (size_t i = 0; i < lparams.size(); ++i) {
      const Node &lp = *lparams[i];
      const Node &pat = *lp.kids[0];
      bool typed = lp.kids.size() > 1 && lp.kids[1]->kind == NodeKind::Annot;
      if (pat.kind != NodeKind::PVar) {
        fail(lp, "a lambda's parameter must be a name for now, as in "
                 "'let (x : u8) => x > 3'");
        return std::nullopt;
      }
      Node *p = params->add(syntax::makeNode(NodeKind::Param, lp.loc, pat.text));
      if (typed && lp.kids[1]->kids[1]->kind == NodeKind::TypeKind) {
        if (arrow || caps) {
          fail(lp, "a lambda with type parameters can only be bound by "
                   "'let' for now");
          return std::nullopt;
        }
        p->add(syntax::clone(*lp.kids[1]));
        generics.push_back(pat.text);
        continue;
      }
      if (typed) {
        p->add(syntax::clone(*lp.kids[1]));
      } else if (arrow) {
        // Its type comes from the parameter's type, with the type
        // parameters the other arguments bound.
        const Node &dom = *arrow->domains[i];
        if (mentionsUnbound(*dom.kids[1], typeParams, *bound)) {
          fail(lp, "cannot tell the type of '" + pat.text + "' from " + what +
                       "; give it, as in '(" + pat.text + " : u8)'");
          return std::nullopt;
        }
        Type t = resolveUnder(*dom.kids[1], *bound);
        if (!t) return std::nullopt;
        p->add(annotOf(*syntax::makeNode(
                           NodeKind::TypeName, lp.loc,
                           typeAlias(t, symbol + "#" + pat.text)),
                       lp.loc));
      } else if (caps) {
        fail(lp, "a lambda that captures needs its parameters' types for "
                 "now, as in 'let (x : u8) => x < lim'");
        return std::nullopt;
      } else {
        // An implicit type parameter, `x#type`.
        std::string t = pat.text + "#type";
        Node *tp = params->kids.insert(
                           params->kids.end() - 1,
                           syntax::makeNode(NodeKind::Param, lp.loc, t))
                       ->get();
        auto annot = syntax::makeNode(NodeKind::Annot, lp.loc);
        annot->add(syntax::makeNode(NodeKind::Modifiers, lp.loc));
        annot->add(syntax::makeNode(NodeKind::TypeKind, lp.loc));
        annot->add(syntax::makeNode(NodeKind::None, lp.loc));
        tp->add(std::move(annot));
        p = params->kids.back().get();
        p->add(annotOf(*syntax::makeNode(NodeKind::TypeName, lp.loc, t),
                       lp.loc));
        generics.push_back(t);
      }
      if (arrow && !arrow->domains[i]->text.empty())
        rename[arrow->domains[i]->text] = pat.text;
    }
    if (ret) {
      item->add(syntax::clone(*ret));
    } else if (arrow && !mentionsUnbound(*arrow->result, typeParams, *bound)) {
      Type t = resolveUnder(*arrow->result, *bound);
      if (!t) return std::nullopt;
      item->add(retAnnotNode(
          annotOf(*syntax::makeNode(NodeKind::TypeName, at,
                                    typeAlias(t, symbol + "#result")),
                  at),
          at));
    } else {
      // Inferred from the body, which is generated on its own first.
      item->add(syntax::makeNode(NodeKind::None, at));
    }
    Node *cs = item->add(syntax::makeNode(NodeKind::Contracts, at));
    if (arrow) arrowContracts(*arrow, NodeKind::Requires, rename, *cs);
    std::vector<const Node *> asserted;
    if (contracts)
      for (const NodePtr &c : contracts->kids) {
        if (c->kind == NodeKind::Requires) {
          asserted.push_back(c->kids[0].get());
        } else if (c->kind == NodeKind::Ensures) {
          cs->add(syntax::clone(*c));
        } else {
          fail(*c, "a lambda takes only 'requires' and 'ensures'; a "
                   "recursive helper is a named 'let rec'");
          return std::nullopt;
        }
      }
    if (arrow) arrowContracts(*arrow, NodeKind::Ensures, rename, *cs, at);
    // The lambda's own preconditions hold wherever the arrow's do.
    NodePtr body = syntax::clone(*lam.kids.back());
    for (auto r = asserted.rbegin(); r != asserted.rend(); ++r) {
      auto check = syntax::makeNode(NodeKind::Assert, (*r)->loc);
      check->add(syntax::clone(**r));
      auto seq = syntax::makeNode(NodeKind::Sequence, (*r)->loc);
      seq->add(std::move(check));
      seq->add(std::move(body));
      body = std::move(seq);
    }
    item->add(std::move(body));
    // A capture is a field of the closure.
    if (caps)
      for (size_t k = 2; k < item->kids.size(); ++k)
        throughSelf(item->kids[k], *caps);
    sema::FuncSig sig;
    sig.name = symbol;
    sig.item = item.get();
    sig.typeParams = generics;
    synthesized_.push_back(std::move(item));
    if (!generics.empty()) {
      // Instantiated at each use. A constrained one is proved once, over
      // its type parameters (ADR 0043).
      bool constrained = false;
      for (const NodePtr &q : sig.item->kids[0]->kids)
        constrained |= sema::isTypeParam(*q) &&
                       q->kids[0]->kids[2]->kind != NodeKind::None;
      sigs_.emplace(symbol, std::move(sig));
      overloads_[symbol].push_back(symbol);
      if (constrained) pendingInstances_.push_back(kDefinition + symbol);
      return symbol;
    }
    if (!sema::resolveSignature(sig, types_, diags_)) return std::nullopt;
    if (!sig.result && !inferResult(sig, lam)) return std::nullopt;
    sigs_.emplace(symbol, std::move(sig));
    overloads_[caps ? "apply" : symbol].push_back(symbol);
    pendingInstances_.push_back(symbol);
    return symbol;
  }

  // A pending entry that checks a generic's definition, not an instance.
  static constexpr const char *kDefinition = "#definition ";

  // A written type with type parameters bound.
  Type resolveUnder(const Node &type, const std::map<std::string, Type> &bound) {
    if (!bound.empty()) types_.pushTypeScope(bound);
    Type t = type.kind == NodeKind::Annot ? types_.resolveAnnot(type)
                                          : types_.resolve(type);
    if (!bound.empty()) types_.popTypeScope();
    return t;
  }

  // How a synthesized item writes the type `t` of a function object: its
  // name, or for a type parameter's stand-in in a definition check, an
  // alias of it (ADR 0044, step 6). Empty when there is neither.
  std::string writtenName(Type t) {
    std::string name = typeName(t);
    if (types_.named(name) == t) return name;
    if (standIns_.contains(t)) return typeAlias(t, "standin#" + name);
    return "";
  }

  // A name for a type, so a synthesized item can write it.
  std::string typeAlias(Type t, const std::string &name) {
    std::string alias = "type#" + name;
    types_.define(alias, t);
    return alias;
  }

  // The result type of a lambda's function that does not write one: its
  // body is generated once on its own, in a function thrown away after,
  // and its type is the result. Errors there come again when the function
  // is generated, so they are dropped.
  bool inferResult(sema::FuncSig &sig, const Node &at) {
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToEnd(module_.getBody());
    llvm::SmallVector<Type> argTypes;
    for (const sema::Param &p : sig.params) argTypes.push_back(p.type);
    auto tmp = create<mlir::func::FuncOp>(loc(at), "#infer",
                                          b_.getFunctionType(argTypes, {}));
    Block *entry = tmp.addEntryBlock();
    b_.setInsertionPointToStart(entry);
    auto savedScopes = std::move(scopes_);
    scopes_.clear();
    auto savedFrames = std::move(frames_);
    frames_.clear();
    frames_.emplace_back();
    auto savedMoved = std::move(moved_);
    moved_.clear();
    unsigned savedDepth = loopDepth_;
    loopDepth_ = 0;
    bool savedContract = contract_, savedGhost = ghost_;
    contract_ = false;
    ghost_ = false;
    // The lambda's calls are its own, not the enclosing function's.
    std::vector<Counter> savedCosts = std::move(costs_);
    costs_.clear();
    std::vector<std::map<std::string, Type>> savedTypes =
        types_.replaceTypeScopes({});
    if (!sig.typeArgs.empty()) types_.pushTypeScope(sig.typeArgs);
    pushScope();
    for (size_t i = 0; i < sig.params.size(); ++i)
      bind(sig.params[i].name, entry->getArgument(i), sig.params[i].type, false);
    size_t errors = diags_.count();
    R r = genExpr(*sig.item->kids[3], Type());
    diags_.truncate(errors);
    types_.replaceTypeScopes(std::move(savedTypes));
    scopes_ = std::move(savedScopes);
    frames_ = std::move(savedFrames);
    moved_ = std::move(savedMoved);
    loopDepth_ = savedDepth;
    contract_ = savedContract;
    ghost_ = savedGhost;
    costs_ = std::move(savedCosts);
    tmp.erase();
    if (!r || isUnit(r->type)) {
      fail(at, "cannot tell what this lambda returns; give its result "
               "type, as in 'let (x : i32) : i32 => x * x'");
      return false;
    }
    sig.result = r->type;
    return true;
  }

  // --- captures (ADR 0044, section 6) ---------------------------------

  static constexpr const char *kSelf = "closure#";

  // Each captured name rewritten as a field of the closure parameter.
  static void throughSelf(NodePtr &n, const Captures &caps) {
    if (n->kind == NodeKind::Name && n->flags.empty())
      for (const Capture &c : caps)
        if (c.name == n->text) {
          auto f = syntax::makeNode(NodeKind::Field, n->loc, c.name);
          f->add(syntax::makeNode(NodeKind::Name, n->loc, kSelf));
          n = std::move(f);
          return;
        }
    for (NodePtr &k : n->kids) throughSelf(k, caps);
  }

  // What a lambda captures: the list it writes after `let`, each name
  // copied, borrowed or referenced (ADR 0044, section 6). Every local the
  // body uses must be listed, once, and every listed name used. A copied
  // or borrowed capture cannot be assigned; a referenced one can.
  std::optional<Captures> capturesOf(const Node &lam) {
    std::set<std::string> params;
    const Node *list = nullptr;
    for (const NodePtr &k : lam.kids) {
      if (k->kind == NodeKind::LParam && !k->kids.empty() &&
          k->kids[0]->kind == NodeKind::PVar)
        params.insert(k->kids[0]->text);
      if (k->kind == NodeKind::Captures) list = k.get();
    }
    Captures caps;
    std::set<std::string> rejected;  // listed, and already reported
    bool ok = true;
    auto error = [&](const Node &at, std::string m) {
      fail(at, std::move(m));
      ok = false;
    };
    if (list)
      for (const NodePtr &c : list->kids) {
        rejected.insert(c->text);
        BindingPtr b = lookup(c->text);
        // A function parameter of a higher-order function, renamed to a
        // top-level function in its specialisation: nothing to capture.
        if (!b && !overloadSet(c->text).empty()) continue;
        if (!b) {
          error(*c, "'" + c->text + "' is not a local, so there is nothing "
                    "to capture; top-level functions and constructors are "
                    "used without capturing them");
          continue;
        }
        if (std::any_of(caps.begin(), caps.end(),
                        [&](const Capture &k) { return k.name == c->text; })) {
          error(*c, "'" + c->text + "' is captured twice; list it once");
          continue;
        }
        if (mlir::isa<AtomicType>(b->type)) {
          error(*c, "a lambda cannot capture the atomic cell '" + c->text +
                        "' yet (ADR 0052); pass it as a borrowed parameter");
          continue;
        }
        if ((isLinear(b->type) || hasDrop(b->type)) && c->flags != "moved") {
          error(*c, "'" + c->text + "' has the type " + typeName(b->type) +
                    ", which is linear or has a 'drop'; move it into the "
                    "lambda, as in '[moved " + c->text + "]', or borrow it");
          continue;
        }
        std::function<bool(Type)> copyable = [&](Type t) {
          if (copied(t)) return true;
          if (auto r = mlir::dyn_cast<RecordType>(t)) {
            for (Type f : r.getFieldTypes())
              if (!copyable(f)) return false;
            return true;
          }
          return false;
        };
        if (c->flags.empty() && !copyable(b->type) && !isLinear(b->type) &&
            !hasDrop(b->type)) {
          error(*c, "'" + c->text + "' is a " + typeName(b->type) +
                    ", which cannot be copied into a lambda; borrow it, "
                    "as in '[borrowed " + c->text + "]'");
          continue;
        }
        if (c->flags == "inout" && !b->isMutable) {
          error(*c, "'" + c->text + "' is not mutable, so a lambda cannot "
                    "write it; capture it as '[" + c->text + "]' (copied) "
                    "or '[borrowed " + c->text + "]'");
          continue;
        }
        caps.push_back({c->text, b, c->flags});
      }
    auto modeOf = [&](const std::string &name) -> const Capture * {
      for (const Capture &k : caps)
        if (k.name == name) return &k;
      return nullptr;
    };
    std::set<std::string> used, reported;
    std::function<void(const Node &)> walk = [&](const Node &k) {
      if (k.kind == NodeKind::LParam || k.kind == NodeKind::Captures) return;
      if (k.kind == NodeKind::Assign && !k.kids.empty()) {
        const Node *root = k.kids[0].get();
        while ((root->kind == NodeKind::Field || root->kind == NodeKind::Index) &&
               !root->kids.empty())
          root = root->kids[0].get();
        if (root->kind == NodeKind::Name && !params.count(root->text))
          if (const Capture *c = modeOf(root->text); c && c->mode != "inout")
            error(k, "'" + root->text + "' is " +
                         (c->mode.empty()       ? "copied into"
                          : c->mode == "moved" ? "moved into"
                                               : "borrowed by") +
                         " this lambda, so it cannot assign it; capture it "
                         "as '[inout " + root->text + "]' to write it");
      }
      if (k.kind == NodeKind::Name && k.flags.empty() && !params.count(k.text)) {
        if (modeOf(k.text)) {
          used.insert(k.text);
        } else if (lookup(k.text) && !rejected.count(k.text) &&
                   reported.insert(k.text).second) {
          const std::string &x = k.text;
          error(k, "'" + x + "' is used but not captured: add it to the "
                   "capture list as [" + x + "] (copied), [borrowed " + x +
                   "] or [inout " + x + "]");
        }
      }
      for (const NodePtr &c : k.kids) walk(*c);
    };
    for (const NodePtr &k : lam.kids) walk(*k);
    if (list)
      for (const NodePtr &c : list->kids)
        if (modeOf(c->text) && !used.count(c->text) && lookup(c->text))
          error(*c, "'" + c->text + "' is captured but never used; remove it "
                    "from the list");
    if (!ok) return std::nullopt;
    return caps;
  }

  static bool effectful(const Captures &caps) {
    return std::any_of(caps.begin(), caps.end(),
                       [](const Capture &c) { return c.mode == "inout"; });
  }

  // Whether a function type says it may have an effect: `inout` before
  // the arrow, `(f : inout t -> unit)` (ADR 0044, section 6).
  static bool effectfulArrow(const Arrow &a) {
    return !a.domains.empty() && !a.domains[0]->kids.empty() &&
           sema::hasModifier(a.domains[0]->kids[0]->text, "inout");
  }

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
  };
  std::optional<Closure> closureOf(const Node &lam, const Arrow *arrow,
                                   const std::vector<std::string> &typeParams,
                                   const std::string &what, const Captures &caps,
                                   const std::map<std::string, Type> *bound = nullptr) {
    std::string name = "lambda@" + placeOf(lam);
    Closure c;
    llvm::SmallVector<mlir::StringAttr> names;
    llvm::SmallVector<Type> fields;
    for (const Capture &k : caps) {
      names.push_back(b_.getStringAttr(k.name));
      fields.push_back(k.binding->type);
    }
    // One lambda in the source may capture different things in different
    // copies of its body, such as a higher-order function's proof and its
    // specialisations: each gets its own closure type.
    for (unsigned k = 2;; ++k) {
      c.type = types_.named(name);
      auto rt = mlir::dyn_cast_or_null<RecordType>(c.type);
      if (!c.type) {
        c.type = RecordType::get(&ctx_, name, names, fields);
        types_.define(name, c.type);
        break;
      }
      if (rt && rt.getFieldTypes() == llvm::ArrayRef<Type>(fields) &&
          rt.getFieldNames() == llvm::ArrayRef<mlir::StringAttr>(names))
        break;
      name = "lambda@" + placeOf(lam) + "#" + std::to_string(k);
    }
    struct Restore {
      std::string &s, saved;
      ~Restore() { s = saved; }
    } restoreName{closureName_, closureName_};
    closureName_ = name;
    std::optional<std::string> symbol =
        liftLambda(lam, arrow, typeParams, what, &caps, bound);
    if (!symbol) return std::nullopt;
    c.apply = *symbol;
    // A closure that owns a value with a `drop` drops it when it is
    // dropped itself, like a record holding it (ADR 0044, step 7).
    bool owns = false;
    for (const Capture &k : caps)
      owns |= k.mode == "moved" && hasDrop(k.binding->type);
    if (owns && !sigs_.count("drop[" + name + "]")) {
      syntax::SourceLoc at = lam.loc;
      auto item = syntax::makeNode(NodeKind::LetItem, at, "drop");
      Node *ps = item->add(syntax::makeNode(NodeKind::Params, at));
      Node *p = ps->add(syntax::makeNode(NodeKind::Param, at, kSelf));
      p->add(annotOf(*syntax::makeNode(NodeKind::TypeName, at, name), at));
      p->kids[0]->kids[0]->text = "moved";
      item->add(retAnnotNode(
          annotOf(*syntax::makeNode(NodeKind::TypeName, at, "unit"), at), at));
      item->add(syntax::makeNode(NodeKind::Contracts, at));
      // `match closure# with | { buf } -> ()`: each field is a local of
      // the arm, dropped at its end.
      auto m = syntax::makeNode(NodeKind::Match, at);
      m->add(syntax::makeNode(NodeKind::Name, at, kSelf));
      Node *arm = m->add(syntax::makeNode(NodeKind::Arm, at));
      Node *rec = arm->add(syntax::makeNode(NodeKind::PRecord, at));
      for (const Capture &k : caps) {
        Node *f = rec->add(syntax::makeNode(NodeKind::PField, at, k.name));
        f->add(syntax::makeNode(NodeKind::PVar, at, k.name));
      }
      arm->add(syntax::makeNode(NodeKind::Unit, at));
      item->add(std::move(m));
      sema::FuncSig sig;
      sig.name = "drop[" + name + "]";
      sig.item = item.get();
      synthesized_.push_back(std::move(item));
      if (!sema::resolveSignature(sig, types_, diags_)) return std::nullopt;
      std::string dsym = sig.name;
      sigs_.emplace(dsym, std::move(sig));
      overloads_["drop"].push_back(dsym);
      pendingInstances_.push_back(dsym);
    }
    auto lit = syntax::makeNode(NodeKind::RecordLit, lam.loc);
    for (const Capture &k : caps) {
      Node *f = lit->add(syntax::makeNode(NodeKind::FieldInit, lam.loc, k.name));
      f->add(syntax::makeNode(NodeKind::Name, lam.loc, k.name));
      // A loan, shared or exclusive, ends at the closure's last use; a
      // copy borrows nothing of the variable.
      if (!k.mode.empty() && k.mode != "moved")
        addLenders(c.lenders, {k.binding});
      addLenders(c.lenders, k.binding->lenders);
      if (k.mode == "inout") c.refs.push_back({k.name, k.binding});
    }
    c.value = keep(std::move(lit));
    return c;
  }

  // The symbol a top-level function passed as `arrow` is called by: its
  // own, or, when the arrow has a contract, a wrapper's that has it, so
  // the function's contract is checked against the arrow's.
  std::optional<std::string> functionArgument(const Node &name,
                                              const Arrow &arrow,
                                              const std::string &what,
                                              bool reference = false) {
    std::vector<sema::FuncSig *> set = overloadSet(name.text);
    if (set.size() != 1) {
      fail(name, "'" + name.text + "' is overloaded, and passing an overload "
                 "set as a function comes later (ADR 0044, step 2)");
      return std::nullopt;
    }
    const sema::FuncSig &f = *set[0];
    if (f.isGeneric()) {
      fail(name, "'" + name.text + "' is generic, and passing a generic "
                 "function comes later (ADR 0044, step 4); pass a lambda "
                 "that calls it");
      return std::nullopt;
    }
    if (f.params.size() != arrow.domains.size()) {
      fail(name, "'" + name.text + "' takes " +
                     plural(f.params.size(), "argument") + ", but " + what +
                     " takes " + plural(arrow.domains.size(), "argument"));
      return std::nullopt;
    }
    if (!reference && (!arrow.contracts || arrow.contracts->kids.empty()))
      return f.name;
    std::string symbol = f.name + "@" + placeOf(name);
    if (sigs_.count(symbol)) return symbol;
    if (reference)
      references_.insert(symbol);
    const Node *fRet = retAnnotOf(f);
    if (!fRet) {
      fail(name, "'" + name.text + "' needs its return type written to be " +
                     (reference ? "referred to"
                                : "passed as a function with a contract"));
      return std::nullopt;
    }
    syntax::SourceLoc at = name.loc;
    std::vector<const Node *> fParams = valueParamsOf(f);
    auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
    Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
    auto call = syntax::makeNode(NodeKind::Apply, at);
    call->add(syntax::makeNode(NodeKind::Name, at, f.source()));
    for (size_t i = 0; i < arrow.domains.size(); ++i) {
      std::string pname = arrow.domains[i]->text.empty()
                              ? f.params[i].name
                              : arrow.domains[i]->text;
      Node *p = params->add(syntax::makeNode(NodeKind::Param, at, pname));
      p->add(syntax::clone(*fParams[i]->kids[0]));
      call->add(syntax::makeNode(NodeKind::Name, at, pname));
    }
    item->add(retAnnotNode(syntax::clone(*fRet), at));
    Node *cs = item->add(syntax::makeNode(NodeKind::Contracts, at));
    arrowContracts(arrow, NodeKind::Requires, {}, *cs);
    arrowContracts(arrow, NodeKind::Ensures, {}, *cs, at);
    item->add(std::move(call));
    sema::FuncSig sig;
    sig.name = symbol;
    sig.item = item.get();
    synthesized_.push_back(std::move(item));
    if (!sema::resolveSignature(sig, types_, diags_)) return std::nullopt;
    sigs_.emplace(symbol, std::move(sig));
    overloads_[symbol].push_back(symbol);
    pendingInstances_.push_back(symbol);
    return symbol;
  }

  // The `apply` that makes a value of type `t` a function object of
  // `arity` arguments (ADR 0044, section 4): a function in scope whose
  // first parameter has type `t`. Any record or variant with one qualifies.
  const sema::FuncSig *applyFor(Type t, size_t arity) {
    if (!mlir::isa<RecordType>(t)) return nullptr;
    const sema::FuncSig *found = nullptr;
    for (const sema::FuncSig *s : overloadSet("apply")) {
      if (s->isGeneric() || s->params.size() != arity + 1 ||
          s->params[0].type != t)
        continue;
      if (found) return nullptr;
      found = s;
    }
    return found;
  }

  // What a function object passed as `arrow` is applied through: `apply`,
  // or, when the arrow has a contract, a wrapper with it whose first
  // parameter is the object, so `apply`'s contract is checked against it.
  std::optional<std::string> objectApply(const Node &at_, const sema::FuncSig &ap,
                                         const Arrow &arrow) {
    if (!arrow.contracts || arrow.contracts->kids.empty()) return "apply";
    std::string symbol = "apply@" + placeOf(at_);
    if (sigs_.count(symbol)) return symbol;
    const Node *ret = retAnnotOf(ap);
    if (!ret) {
      fail(at_, "'apply' needs its return type written for its object to be "
                "passed as a function with a contract");
      return std::nullopt;
    }
    syntax::SourceLoc at = at_.loc;
    std::vector<const Node *> apParams = valueParamsOf(ap);
    auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
    Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
    auto call = syntax::makeNode(NodeKind::Apply, at);
    call->add(syntax::makeNode(NodeKind::Name, at, "apply"));
    for (size_t i = 0; i < apParams.size(); ++i) {
      std::string pname = i == 0 ? ap.params[0].name
                          : arrow.domains[i - 1]->text.empty()
                              ? ap.params[i].name
                              : arrow.domains[i - 1]->text;
      Node *p = params->add(syntax::makeNode(NodeKind::Param, at, pname));
      p->add(syntax::clone(*apParams[i]->kids[0]));
      call->add(syntax::makeNode(NodeKind::Name, at, pname));
    }
    item->add(retAnnotNode(syntax::clone(*ret), at));
    Node *cs = item->add(syntax::makeNode(NodeKind::Contracts, at));
    arrowContracts(arrow, NodeKind::Requires, {}, *cs);
    arrowContracts(arrow, NodeKind::Ensures, {}, *cs, at);
    item->add(std::move(call));
    sema::FuncSig sig;
    sig.name = symbol;
    sig.item = item.get();
    synthesized_.push_back(std::move(item));
    if (!sema::resolveSignature(sig, types_, diags_)) return std::nullopt;
    sigs_.emplace(symbol, std::move(sig));
    overloads_[symbol].push_back(symbol);
    pendingInstances_.push_back(symbol);
    return symbol;
  }

  // Makes each application `p x` in `n` call `via p x`.
  // `spent p` in a specialisation reads the counter of what `p` is given.
  static void renameSpent(Node &root,
                          const std::map<std::string, std::string> &to) {
    syntax::preorder(root, [&](Node &n) {
      if (n.kind == NodeKind::Apply && n.kids.size() == 2 &&
          n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == "spent" &&
          n.kids[1]->kind == NodeKind::Name)
        if (auto it = to.find(n.kids[1]->text); it != to.end())
          n.kids[1]->text = it->second;
      return true;
    });
  }

  static void applyThrough(Node &root, const std::string &p,
                           const std::string &via) {
    syntax::preorder(root, [&](Node &n) {
      if (n.kind == NodeKind::Apply && !n.kids.empty() &&
          n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == p &&
          n.kids[0]->flags.empty())
        n.kids.insert(n.kids.begin(),
                      syntax::makeNode(NodeKind::Name, n.kids[0]->loc, via));
      return true;
    });
  }

  // The higher-order functions, each after those its body names, and
  // otherwise in the order they are written. A name is matched by its last
  // component too, since a body from an interface names its module's
  // functions unqualified; matching too much only reorders.
  std::vector<sema::FuncSig *> hofsCalleesFirst() {
    std::vector<sema::FuncSig *> all;
    for (auto &[name, list] : hofs_)
      for (sema::FuncSig &h : list) all.push_back(&h);
    std::stable_sort(all.begin(), all.end(),
                     [](const sema::FuncSig *a, const sema::FuncSig *b) {
                       return a->item->loc.offset < b->item->loc.offset;
                     });
    auto last = [](llvm::StringRef n) { return n.rsplit('.').second.empty() ? n : n.rsplit('.').second; };
    std::map<std::string, std::vector<sema::FuncSig *>> byLast;
    for (sema::FuncSig *h : all) byLast[last(h->name).str()].push_back(h);
    std::vector<sema::FuncSig *> out;
    std::set<sema::FuncSig *> done, active;
    std::function<void(sema::FuncSig *)> visit = [&](sema::FuncSig *h) {
      if (done.count(h) || active.count(h)) return;
      active.insert(h);
      syntax::preorder(*h->item, [&](const Node &n) {
        if (n.kind == NodeKind::Name)
          if (auto c = byLast.find(last(n.text).str()); c != byLast.end())
            for (sema::FuncSig *callee : c->second)
              if (callee != h)
                visit(callee);
        return true;
      });
      active.erase(h);
      done.insert(h);
      out.push_back(h);
    };
    for (sema::FuncSig *h : all) visit(h);
    return out;
  }

  // Proves a higher-order function once (ADR 0044, step 6, with ADR
  // 0043): each pure function parameter `p` becomes a parameter of a type
  // `p#type` that meets a concept made for it, whose one requirement is
  // `apply` with the arrow's types and `ensures`. The copy is checked and
  // proved like any generic, with `apply` uninterpreted, and each
  // specialisation is then an instance of that proof: its argument was
  // checked against the arrow's contract where it was passed. An
  // effectful arrow, or one with a `requires`, is left to the
  // specialisations, since the generic proof cannot assume it yet.
  void proveOnce(const sema::FuncSig &hof) {
    // A spec function has no goals of its own to share.
    if (hasFlag(*hof.item, "spec") || hasFlag(*hof.item, "import")) return;
    syntax::SourceLoc at = hof.item->loc;
    std::vector<NodePtr> concepts;
    NodePtr proof = syntax::clone(*hof.item);
    std::string symbol = hof.name + "#proof";
    proof->text = symbol;
    std::vector<NodePtr> params;
    for (NodePtr &q : proof->kids[0]->kids) {
      if (!sema::isFunctionParam(*q)) {
        params.push_back(std::move(q));
        continue;
      }
      Arrow arrow = arrowOf(*q->kids[0]->kids[1]);
      if (effectfulArrow(arrow)) return;
      if (arrow.contracts)
        for (const NodePtr &c : arrow.contracts->kids)
          if (c->kind != NodeKind::Ensures && c->kind != NodeKind::Requires)
            return;
      // Named after the function too: two proofs must not share the
      // instances made at their stand-ins.
      std::string tp = hof.name + "#" + q->text + "#type";
      std::string cname = hof.name + "#" + q->text;
      // `let meta find#p (f : type) (t : type) : concept = sig
      //    let apply : (g : f) -> (x : t) -> bool ensures ... end`
      auto concept = syntax::makeNode(NodeKind::LetItem, at, cname);
      concept->flags = "meta";
      Node *cps = concept->add(syntax::makeNode(NodeKind::Params, at));
      auto typeParam = [&](Node &into, const std::string &name) {
        Node *p = into.add(syntax::makeNode(NodeKind::Param, at, name));
        Node *a = p->add(syntax::makeNode(NodeKind::Annot, at));
        a->add(syntax::makeNode(NodeKind::Modifiers, at));
        a->add(syntax::makeNode(NodeKind::TypeKind, at));
        a->add(syntax::makeNode(NodeKind::None, at));
        return a;
      };
      // The concept's parameter has the copy's name for it, so the
      // requirement's contract reads the same in both.
      typeParam(*cps, tp);
      for (const std::string &t : hof.typeParams) typeParam(*cps, t);
      concept->add(retAnnotNode(
          annotOf(*syntax::makeNode(NodeKind::TypeName, at, "concept"), at), at));
      concept->add(syntax::makeNode(NodeKind::Contracts, at));
      Node *sig = concept->add(syntax::makeNode(NodeKind::Sig, at));
      Node *req = sig->add(syntax::makeNode(NodeKind::SigVal, at, "apply"));
      NodePtr type = syntax::clone(*q->kids[0]->kids[1]);
      Node *inner = type.get();
      while (inner->kids[1]->kind == NodeKind::ArrowType) inner = inner->kids[1].get();
      NodePtr contracts = inner->kids.size() > 2
                              ? std::move(inner->kids[2])
                              : syntax::makeNode(NodeKind::Contracts, at);
      if (inner->kids.size() > 2) inner->kids.pop_back();
      unsigned k = 0;
      for (Node *d = type.get(); d->kind == NodeKind::ArrowType;
           d = d->kids[1].get())
        if (d->kids[0]->text.empty())
          d->kids[0]->text = "x#" + std::to_string(++k);
      auto self = syntax::makeNode(NodeKind::ArrowType, at);
      Node *dom = self->add(syntax::makeNode(NodeKind::Domain, at, "g"));
      dom->add(syntax::makeNode(NodeKind::Modifiers, at));
      dom->add(syntax::makeNode(NodeKind::TypeName, at, tp));
      dom->add(syntax::makeNode(NodeKind::None, at));
      self->add(std::move(type));
      req->add(annotOf(*self, at));
      req->add(syntax::makeNode(NodeKind::Attrs, at));
      req->add(std::move(contracts));
      // `(p#type : type where find#p p#type t)` and `(p : p#type)`.
      auto tparam = syntax::makeNode(NodeKind::Param, q->loc, tp);
      Node *ta = tparam->add(syntax::makeNode(NodeKind::Annot, q->loc));
      ta->add(syntax::makeNode(NodeKind::Modifiers, q->loc));
      ta->add(syntax::makeNode(NodeKind::TypeKind, q->loc));
      auto where = syntax::makeNode(NodeKind::Apply, q->loc);
      where->add(syntax::makeNode(NodeKind::Name, q->loc, cname));
      where->add(syntax::makeNode(NodeKind::Name, q->loc, tp));
      for (const std::string &t : hof.typeParams)
        where->add(syntax::makeNode(NodeKind::Name, q->loc, t));
      ta->add(std::move(where));
      params.push_back(std::move(tparam));
      q->kids[0] = annotOf(*syntax::makeNode(NodeKind::TypeName, q->loc, tp), q->loc);
      params.push_back(std::move(q));
      concepts.push_back(std::move(concept));
    }
    proof->kids[0]->kids = std::move(params);
    for (NodePtr &c : concepts) {
      if (concepts_.count(c->text)) return;
      concepts_[c->text] = c.get();
      synthesized_.push_back(std::move(c));
    }
    sema::FuncSig sig;
    sig.name = symbol;
    sig.item = proof.get();
    for (const NodePtr &q : proof->kids[0]->kids)
      if (sema::isTypeParam(*q)) sig.typeParams.push_back(q->text);
    synthesized_.push_back(std::move(proof));
    sigs_.emplace(symbol, std::move(sig));
    // A check that fails only means the specialisations are proved each.
    size_t errors = diags_.count(), notes = notParametric_.size();
    checkDefinition(symbol);
    bool kept = diags_.count() == errors && notParametric_.size() == notes &&
                module_.lookupSymbol<mlir::func::FuncOp>("definition of " + symbol);
    // Why, as a note: a module with no specialisation of its own would
    // otherwise pass without proving the function at all.
    std::optional<NotParametric> why;
    if (diags_.count() > errors) {
      const syntax::Diagnostic &d = diags_.errors()[errors];
      why = NotParametric{file_.str() + ":" + std::to_string(d.loc.line) +
                              ":" + std::to_string(d.loc.column),
                          hof.name,
                          "its check over any function argument failed here: " +
                              d.message};
    } else if (notParametric_.size() > notes) {
      why = notParametric_[notes];
      why->generic = hof.name;
    }
    diags_.truncate(errors);
    notParametric_.resize(notes);
    if (why) notParametric_.push_back(std::move(*why));
    if (kept) hofProof_[hof.name] = symbol;
  }

  // Whether parameter `p` is written as a record type, or an instance of
  // a generic one such as `flat_hash_map k v ...`, and `t` is another.
  // Deduction (`unify`) lets that pass for coercion to judge, but it rules
  // out a higher-order overload.
  bool headClash(const Node &p, Type t, const std::vector<std::string> &tps) {
    if (p.kids.empty() || p.kids[0]->kind != NodeKind::Annot ||
        p.kids[0]->kids.size() < 2)
      return false;
    const Node &w = *p.kids[0]->kids[1];
    auto last = [](llvm::StringRef s) {
      return s.contains('.') ? s.rsplit('.').second : s;
    };
    if (const sema::Instance *inst = types_.instanceOf(t))
      return w.kind == NodeKind::TypeApp && !w.kids.empty() &&
             last(w.kids[0]->text) != last(inst->generic);
    auto rt = mlir::dyn_cast<RecordType>(t);
    if (!rt || w.kind != NodeKind::TypeName || llvm::is_contained(tps, w.text))
      return false;
    return last(w.text) != last(rt.getName());
  }

  // A call of a name with higher-order overloads (ADR 0044, section 4): a
  // parameter of function type takes only a lambda, a named function or a
  // function object, and a value parameter never takes a lambda or a named
  // function, so `find xs 3` and `find xs (let (x : u8) => x > 3)` each
  // have one candidate.
  R genMixedCall(const Node &n, const std::string &name,
                 std::vector<sema::FuncSig> &hofs, const Node *targs,
                 const std::vector<const Node *> &args, Type expected) {
    // A lone higher-order function explains a wrong argument itself.
    if (hofs.size() == 1 && overloadSet(name).empty())
      return genHigherOrderCall(n, hofs[0], targs, args, expected);
    auto isFunction = [&](const Node &a) {
      if (a.kind == NodeKind::Lambda || partialOf(a)) return true;
      if (a.kind != NodeKind::Name || !a.flags.empty() || lookup(a.text))
        return false;
      return !overloadSet(a.text).empty() || hofs_.count(a.text) > 0;
    };
    auto known = [&](const Node &a) -> Type {
      if (a.kind == NodeKind::Name && a.flags.empty())
        if (BindingPtr b = lookup(a.text)) return b->type;
      return Type();
    };
    std::vector<std::pair<std::string, bool>> notes;  // label, chosen
    std::vector<std::string> rejected;
    std::vector<sema::FuncSig *> viableHofs;
    for (sema::FuncSig &h : hofs) {
      std::string label = "the higher-order '" + name + "' at line " +
                          std::to_string(h.item->loc.line);
      std::vector<const Node *> vps = valueParamsOf(h);
      if (vps.size() != args.size()) {
        rejected.push_back(label + " takes " + plural(vps.size(), "argument"));
        continue;
      }
      std::string why;
      for (size_t i = 0; i < args.size() && why.empty(); ++i) {
        const Node &p = *vps[i];
        if (sema::isFunctionParam(p)) {
          size_t arity = arrowOf(*p.kids[0]->kids[1]).domains.size();
          Type t = known(*args[i]);
          if (!isFunction(*args[i]) && !(t && applyFor(t, arity)))
            why = "'" + p.text + "' takes a function, and argument " +
                  std::to_string(i + 1) + " is not one";
        } else if (isFunction(*args[i])) {
          why = "'" + p.text + "' takes a value, and argument " +
                std::to_string(i + 1) + " is a function";
        } else if (Type t = known(*args[i]);
                   t && headClash(p, t, h.typeParams)) {
          // A map's `retain m f` and a set's `retain s f` differ only in
          // the container's type.
          why = "argument " + std::to_string(i + 1) + " has type " +
                typeName(t) + ", which does not fit '" + p.text + "'";
        }
      }
      if (!why.empty()) {
        rejected.push_back(label + ": " + why);
        continue;
      }
      viableHofs.push_back(&h);
      notes.push_back({label, false});
    }
    // The other overloads take values only. A candidate whose parameter
    // types clash with the types of the named arguments does not fit.
    std::vector<sema::FuncSig *> values;
    for (sema::FuncSig *sig : overloadSet(name)) {
      std::string label = sig->isGeneric()
                              ? "the generic '" + name + "' at line " +
                                    std::to_string(sig->item->loc.line)
                              : "'" + sig->name + "'";
      // A concept's requirement, `Assignable<c, v>.assign`, is declared by
      // a signature, not a definition with parameter nodes: its parameters
      // are those of the signature.
      std::vector<const Node *> vps;
      if (sig->isGeneric())
        vps = valueParamsOf(*sig);
      size_t arity = sig->isGeneric() ? vps.size() : sig->params.size();
      auto paramName = [&](size_t i) {
        return sig->isGeneric() ? vps[i]->text : sig->params[i].name;
      };
      std::string why;
      if (arity != args.size())
        why = "takes " + plural(arity, "argument");
      std::map<std::string, Type> bound;
      for (size_t i = 0; i < args.size() && why.empty(); ++i) {
        if (isFunction(*args[i])) {
          why = "'" + paramName(i) + "' takes a value, and argument " +
                std::to_string(i + 1) + " is a function";
          break;
        }
        Type t = known(*args[i]);
        if (!t) continue;
        if (sig->isGeneric()) {
          const Node &q = *vps[i];
          if (!q.kids.empty() && q.kids[0]->kind == NodeKind::Annot &&
              !types_.unify(*q.kids[0], t, sig->typeParams, bound))
            why = "argument " + std::to_string(i + 1) + " has type " +
                  typeName(t) + ", which does not fit '" + q.text + "'";
        } else if (t != sig->params[i].type &&
                   !converts(t, sig->params[i].type)) {
          why = "argument " + std::to_string(i + 1) + " has type " +
                typeName(t);
        }
      }
      if (!why.empty()) {
        rejected.push_back(label + ": " + why);
        continue;
      }
      values.push_back(sig);
      notes.push_back({label, false});
    }
    size_t viable = viableHofs.size() + values.size();
    std::string outcome;
    if (viable == 1)
      notes.back().second = true;
    else
      outcome = viable ? "it is ambiguous" : "no candidate is left";
    if (options_.explanations && !checking_ &&
        n.loc.line == options_.explainLine) {
      auto note = [&](std::string m) {
        options_.explanations->push_back({n.loc, std::move(m)});
      };
      note("the call of '" + name + "' has " +
           plural(viable + rejected.size(), "candidate"));
      for (auto &[label, chosen] : notes)
        note("  " + label + (chosen ? ": viable, and chosen" : ": viable"));
      for (const std::string &r : rejected) note("  removed: " + r);
      if (!outcome.empty()) note("  " + outcome);
    }
    if (viable == 0) {
      std::string list;
      for (const std::string &r : rejected) list += "\n  " + r;
      return fail(n, "no '" + name + "' takes these arguments:" + list);
    }
    if (viable > 1) {
      std::string list;
      for (auto &[label, chosen] : notes) list += "\n  " + label;
      return fail(n, "the call of '" + name + "' is ambiguous; these all "
                     "fit:" + list);
    }
    if (!viableHofs.empty())
      return genHigherOrderCall(n, *viableHofs[0], targs, args, expected);
    sema::FuncSig &sig = *values[0];
    if (sig.isGeneric()) return genGenericCall(n, sig, targs, args, expected);
    if (targs)
      return fail(*targs, "'" + name + "' is not generic, so it takes no "
                          "type arguments");
    return genCall(n, sig, args);
  }

  // The type parameters of a generic higher-order function that its
  // arguments fix before any lambda is made: from named values, and from
  // the written types of typed lambdas, function objects and named
  // functions (ADR 0044, section 2). An untyped lambda then takes its
  // parameter types from these.
  std::map<std::string, Type> deduceFromArguments(
      const sema::FuncSig &hof, const std::vector<const Node *> &valueParams,
      const std::vector<const Node *> &args) {
    std::map<std::string, Type> bound;
    if (hof.typeParams.empty()) return bound;
    const std::vector<std::string> &tps = hof.typeParams;
    for (size_t i = 0; i < args.size() && i < valueParams.size(); ++i) {
      const Node &p = *valueParams[i];
      const Node &a = *args[i];
      if (p.kids.empty() || p.kids[0]->kind != NodeKind::Annot) continue;
      BindingPtr local = a.kind == NodeKind::Name && a.flags.empty()
                             ? lookup(a.text)
                             : nullptr;
      if (!sema::isFunctionParam(p)) {
        if (local) (void)types_.unify(*p.kids[0], local->type, tps, bound);
        continue;
      }
      Arrow arrow = arrowOf(*p.kids[0]->kids[1]);
      std::vector<Type> doms;
      Type result;
      if (a.kind == NodeKind::Lambda) {
        for (const NodePtr &k : a.kids) {
          if (k->kind == NodeKind::LParam)
            doms.push_back(k->kids.size() > 1 &&
                                   k->kids[1]->kind == NodeKind::Annot &&
                                   k->kids[1]->kids[1]->kind != NodeKind::TypeKind
                               ? quietResolve(*k->kids[1])
                               : Type());
          if (k->kind == NodeKind::RetAnnot && !k->kids.empty() &&
              k->kids[0]->kind == NodeKind::Annot)
            result = quietResolve(*k->kids[0]);
        }
      } else if (local) {
        if (const sema::FuncSig *ap = applyFor(local->type, arrow.domains.size())) {
          for (size_t j = 1; j < ap->params.size(); ++j)
            doms.push_back(ap->params[j].type);
          result = ap->result;
        }
      } else if (a.kind == NodeKind::Name && a.flags.empty()) {
        std::vector<sema::FuncSig *> set = overloadSet(a.text);
        if (set.size() == 1 && !set[0]->isGeneric()) {
          for (const sema::Param &q : set[0]->params) doms.push_back(q.type);
          result = set[0]->result;
        }
      }
      for (size_t j = 0; j < doms.size() && j < arrow.domains.size(); ++j)
        if (doms[j]) (void)types_.unify(*arrow.domains[j]->kids[1], doms[j], tps, bound);
      if (result) (void)types_.unify(*arrow.result, result, tps, bound);
    }
    return bound;
  }

  // A written type resolved without reporting errors: a deduction that
  // does not work out is reported where the type is used.
  Type quietResolve(const Node &annot) {
    size_t errors = diags_.count();
    Type t = types_.resolveAnnot(annot);
    diags_.truncate(errors);
    return t;
  }

  // The function a partial application `f a` applies: a lone top-level
  // function of more parameters than the arguments given (ADR 0044, step
  // 7).
  const sema::FuncSig *partialOf(const Node &n) {
    if (n.kind != NodeKind::Apply || n.kids.size() < 2 ||
        n.kids[0]->kind != NodeKind::Name || !n.kids[0]->flags.empty() ||
        lookup(n.kids[0]->text))
      return nullptr;
    std::vector<sema::FuncSig *> set = overloadSet(n.kids[0]->text);
    if (set.size() != 1 || set[0]->isGeneric() || set[0]->isHigherOrder())
      return nullptr;
    ensureStaticParams(*set[0]);
    return writtenParams(*set[0]) > n.kids.size() - 1 ? set[0] : nullptr;
  }

  // The parameters a call writes arguments for: all but the buffers of
  // statics' instances, which the caller passes for it (ADR 0120).
  static size_t writtenParams(const sema::FuncSig &sig) {
    return static_cast<size_t>(llvm::count_if(
        sig.params, [](const sema::Param &p) { return !p.isStatic; }));
  }

  // `f a` with parameters left is `let [a] (x : t) => f a x`: a local
  // argument is captured (copied, or borrowed when it cannot be), a
  // literal is written in, and anything else must be bound first.
  const Node *partialLambda(const Node &n, const sema::FuncSig &f) {
    syntax::SourceLoc at = n.loc;
    auto lam = syntax::makeNode(NodeKind::Lambda, at);
    auto caps = syntax::makeNode(NodeKind::Captures, at);
    auto body = syntax::makeNode(NodeKind::Apply, at);
    body->add(syntax::makeNode(NodeKind::Name, at, f.source()));
    for (size_t i = 1; i < n.kids.size(); ++i) {
      const Node &a = *n.kids[i];
      if (a.kind == NodeKind::Name && a.flags.empty()) {
        if (BindingPtr b = lookup(a.text)) {
          Node *c = caps->add(syntax::makeNode(NodeKind::Capture, a.loc, a.text));
          if (!copied(b->type)) c->flags = "borrowed";
        }
      } else if (!isLiteral(a) && a.kind != NodeKind::Unit) {
        fail(a, "a partial application captures its arguments: bind this "
                "one with 'let' first, as in 'let k = ... in " + f.source() +
                    " k'");
        return nullptr;
      }
      body->add(syntax::clone(a));
    }
    if (!caps->kids.empty()) lam->add(std::move(caps));
    std::vector<const Node *> fps = valueParamsOf(f);
    for (size_t j = n.kids.size() - 1; j < fps.size(); ++j) {
      std::string name = "arg#" + std::to_string(j);
      Node *lp = lam->add(syntax::makeNode(NodeKind::LParam, at));
      lp->add(syntax::makeNode(NodeKind::PVar, at, name));
      lp->add(syntax::clone(*fps[j]->kids[0]));
      body->add(syntax::makeNode(NodeKind::Name, at, name));
    }
    if (const Node *ret = retAnnotOf(f))
      lam->add(retAnnotNode(syntax::clone(*ret), at));
    lam->add(std::move(body));
    return keep(std::move(lam));
  }

  // A call of a higher-order function: to its specialisation at these
  // function arguments, `find[lambda@f.pia:12:9]`, made on first use, with
  // the other arguments.
  R genHigherOrderCall(const Node &n, const sema::FuncSig &hof,
                       const Node *targs, const std::vector<const Node *> &args,
                       Type expected) {
    // A spec function over function values, such as a law, is what
    // contracts call (ADR 0044, section 5).
    // A lemma over function values is ghost code too, called as a step
    // of a proof, as `map_split` is in Pia.Exec's join theorem (ADR 0106).
    if ((contract_ || ghost_) && !hasFlag(*hof.item, "spec") &&
        !hasFlag(*hof.item, "lemma"))
      return fail(n, "only a spec function or a lemma that takes a "
                     "function can be called in a contract (ADR 0044)");
    std::vector<const Node *> valueParams = valueParamsOf(hof);
    if (args.size() != valueParams.size())
      return fail(n, "'" + hof.source() + "' takes " +
                         plural(valueParams.size(), "argument") + ", given " +
                         std::to_string(args.size()) +
                         "; partial application is not supported yet");
    std::map<std::string, Type> bound = deduceFromArguments(hof, valueParams, args);
    std::vector<std::string> symbols;
    std::map<std::string, std::string> rename;
    // A cost clause on a function parameter counts the calls of what it
    // is given: the lambda, or the named function, through the wrapper
    // with the arrow's contract too, and for an object or a closure its
    // `apply`, which counts every `apply` and so never undercounts (ADR
    // 0062, section 2).
    std::map<std::string, std::string> counted;
    // The parameters given a lambda without captures, which nothing else
    // can call: the proof over any function argument counts its calls.
    std::set<std::string> lambdaGiven;
    // Function objects: each parameter's type, and what its applications
    // call, `apply` or a wrapper with the arrow's contract.
    std::map<std::string, std::pair<Type, std::string>> objects;
    // The function parameters given closures that write a capture: the
    // specialisation takes them `inout`, and each call writes back.
    std::set<std::string> writing;
    struct ScopeGuard {
      Gen &g;
      bool pushed = false;
      ~ScopeGuard() {
        if (pushed) g.popScope();
      }
    } hidden{*this};
    std::vector<const Node *> rest;
    for (size_t i = 0; i < args.size(); ++i) {
      const Node &p = *valueParams[i];
      if (!sema::isFunctionParam(p)) {
        rest.push_back(args[i]);
        continue;
      }
      Arrow arrow = arrowOf(*p.kids[0]->kids[1]);
      std::string what = "'" + p.text + "' of '" + hof.source() + "'";
      // `lt 3`, a partial application, is a lambda of what is left.
      const Node *argNode = args[i];
      if (const sema::FuncSig *f = partialOf(*argNode)) {
        argNode = partialLambda(*argNode, *f);
        if (!argNode) return std::nullopt;
      }
      const Node &a = *argNode;
      std::optional<std::string> symbol;
      BindingPtr g = a.kind == NodeKind::Name && a.flags.empty()
                         ? lookup(a.text)
                         : nullptr;
      if (g && mlir::isa<RecordType>(g->type)) {
        const sema::FuncSig *ap = applyFor(g->type, arrow.domains.size());
        if (!ap)
          return fail(a, what + " is a function, and '" + a.text + "' has "
                         "type " + typeName(g->type) + ", which has no "
                         "'apply' taking " +
                         plural(arrow.domains.size(), "argument") +
                         " after it, so it is not a function object");
        std::string tname = writtenName(g->type);
        if (tname.empty())
          return fail(a, "a function object of the generic type " +
                             typeName(g->type) + " cannot be passed yet");
        if (!g->refs.empty()) {
          if (!effectfulArrow(arrow))
            return fail(a, "'" + a.text + "' writes a captured variable, "
                           "and " + what + " is not a function type that "
                           "may: write it as '(" + p.text + " : inout t -> "
                           "unit)' (ADR 0044, section 6)");
          writing.insert(p.text);
        }
        std::optional<std::string> via = objectApply(a, *ap, arrow);
        if (!via) return std::nullopt;
        objects[p.text] = {g->type, *via};
        counted[p.text] = "apply";
        // A stand-in's `apply` is the parameter of the function proved
        // over any argument: the body here cannot name it, and what it
        // calls is that function's cost, not this one's.
        if (standIns_.contains(g->type))
          lambdaGiven.insert(p.text);
        symbols.push_back(tname);
        rest.push_back(args[i]);
        continue;
      }
      if (a.kind == NodeKind::Lambda) {
        std::optional<Captures> caps = capturesOf(a);
        if (!caps) return std::nullopt;
        if (!caps->empty()) {
          // A lambda that captures is passed as its closure, a function
          // object whose fields are the captures.
          std::optional<Closure> c =
              closureOf(a, &arrow, hof.typeParams, what, *caps, &bound);
          if (!c) return std::nullopt;
          std::optional<std::string> via =
              objectApply(a, sigs_.at(c->apply), arrow);
          if (!via) return std::nullopt;
          objects[p.text] = {c->type, *via};
          counted[p.text] = "apply";
          lambdaGiven.insert(p.text);
          symbols.push_back("lambda@" + placeOf(a));
          if (effectful(*caps)) {
            if (!effectfulArrow(arrow))
              return fail(a, "this lambda writes a captured variable, and " +
                                 what + " is not a function type that may: "
                                 "write it as '(" + p.text + " : inout t -> "
                                 "unit)' (ADR 0044, section 6)");
            // Made here, in a hidden mutable local the call threads, so
            // its writes reach the captured variables after the call.
            R v = genExpr(*c->value, c->type);
            if (!v) return std::nullopt;
            if (!hidden.pushed) {
              pushScope();
              hidden.pushed = true;
            }
            std::string name = std::string(kSelf) + placeOf(a);
            BindingPtr hb = bind(name, v->value, c->type, true);
            hb->refs = c->refs;
            hb->lenders = c->lenders;
            writing.insert(p.text);
            rest.push_back(keep(syntax::makeNode(NodeKind::Name, a.loc, name)));
            continue;
          }
          rest.push_back(c->value);
          continue;
        }
        symbol = liftLambda(a, &arrow, hof.typeParams, what, nullptr, &bound);
        lambdaGiven.insert(p.text);
      } else if (a.kind == NodeKind::Name && a.flags.empty() &&
                 !overloadSet(a.text).empty()) {
        symbol = functionArgument(a, arrow, what);
        // A lambda passed on by the specialisation it was given to: only
        // the parameter reaches it, as when it was given.
        if (symbol && llvm::StringRef(*symbol).starts_with("lambda@"))
          lambdaGiven.insert(p.text);
      } else if (a.kind == NodeKind::Name && a.flags.empty() &&
                 hofs_.count(a.text)) {
        return fail(a, "'" + a.text + "' is a higher-order function, and "
                       "passing one comes later (ADR 0044)");
      } else {
        return fail(a, what + " is a function: pass a lambda, as in "
                       "'(let (x : u8) => x > 3)', or the name of a "
                       "top-level function; other function values come "
                       "later (ADR 0044)");
      }
      if (!symbol) return std::nullopt;
      symbols.push_back(*symbol);
      rename[p.text] = *symbol;
      counted[p.text] = *symbol;
      if (a.kind == NodeKind::Name)
        if (std::vector<sema::FuncSig *> set = overloadSet(a.text);
            set.size() == 1)
          counted[p.text] = set[0]->source();
    }
    std::string key = hof.name + "[" + llvm::join(symbols, ", ") + "]";
    auto it = sigs_.find(key);
    if (it == sigs_.end()) {
      NodePtr item = syntax::clone(*hof.item);
      item->text = key;
      std::vector<NodePtr> &ps = item->kids[0]->kids;
      // A function object stays a parameter, of its own type, and each
      // application of it calls its `apply`.
      for (NodePtr &q : ps)
        if (auto o = objects.find(q->text);
            sema::isFunctionParam(*q) && o != objects.end())
        {
          q->kids[0]->kids[1] = syntax::makeNode(
              NodeKind::TypeName, q->loc, writtenName(o->second.first));
          if (writing.count(q->text)) q->kids[0]->kids[0]->text = "inout mutable";
        }
      for (auto &[name, object] : objects)
        applyThrough(*item, name, object.second);
      ps.erase(std::remove_if(ps.begin(), ps.end(),
                              [](const NodePtr &q) {
                                return sema::isFunctionParam(*q);
                              }),
               ps.end());
      renameSpent(*item, counted);
      renameNames(*item, rename, nullptr);
      if (item->kids.size() > 2 && item->kids[2]->kind == NodeKind::Contracts)
        for (NodePtr &c : item->kids[2]->kids)
          if (auto to = counted.find(c->text);
              c->kind == NodeKind::Costs && to != counted.end())
            c->text = to->second;
      sema::FuncSig sig;
      sig.name = key;
      sig.item = item.get();
      sig.typeParams = hof.typeParams;
      synthesized_.push_back(std::move(item));
      if (!sig.isGeneric()) {
        if (!sema::resolveSignature(sig, types_, diags_)) return std::nullopt;
        pendingInstances_.push_back(key);
      }
      it = sigs_.emplace(key, std::move(sig)).first;
      overloads_[key].push_back(key);
      // Discharged by the higher-order function's proof, unless a closure
      // writes through it, which the proof does not cover, or a cost
      // clause counts a function the body may call besides through the
      // parameter, or that calls itself: the proof counts applications.
      // A lambda, a closure or a stand-in is reached only through the
      // parameter, since the body cannot name it, and it cannot call
      // itself; a named function or another object's `apply` may do
      // either.
      bool countsMore = false;
      if (hof.item->kids.size() > 2 &&
          hof.item->kids[2]->kind == NodeKind::Contracts)
        for (const NodePtr &c : hof.item->kids[2]->kids)
          countsMore |= c->kind == NodeKind::Costs && counted.count(c->text) &&
                        !lambdaGiven.count(c->text);
      if (auto p = hofProof_.find(hof.name);
          p != hofProof_.end() && writing.empty() && !countsMore)
        provedBy_[key] = p->second;
    }
    sema::FuncSig &spec = it->second;
    if (spec.isGeneric())
      return genGenericCall(n, spec, targs, rest, expected, &bound);
    if (targs)
      return fail(*targs, "'" + hof.source() + "' is not generic, so it takes "
                          "no type arguments");
    return genCall(n, spec, rest);
  }

  // The functions a written name may call: one, or an overload set.
  // The higher-order functions named `name`: in code from another module,
  // that module's by their own names too.
  std::map<std::string, std::vector<sema::FuncSig>>::iterator findHof(
      const std::string &name) {
    // A name that module defines is its own, never the importer's (#870).
    if (!adlModule_.empty() && name.find('.') == std::string::npos)
      if (auto own = hofs_.find(adlModule_ + "." + name); own != hofs_.end())
        return own;
    auto h = hofs_.find(name);
    if (h == hofs_.end() && !adlModule_.empty() &&
        name.find('.') == std::string::npos)
      h = hofs_.find(adlModule_ + "." + name);
    return h;
  }

  // The values a name may be when it names more than one, as each
  // monoid's `empty` (ADR 0106): an argument of an overloaded call is
  // then made at its parameter's type, which picks one. Empty otherwise.
  std::vector<sema::FuncSig *> valuesOf(const Node &a) {
    if (a.kind != NodeKind::Name || !a.flags.empty() || lookup(a.text))
      return {};
    std::vector<sema::FuncSig *> set = overloadSet(a.text);
    if (set.size() < 2 || !llvm::all_of(set, [](const sema::FuncSig *s) {
          return !s->isGeneric() && s->params.empty() && s->item &&
                 s->item->kids[0]->kids.empty();
        }))
      return {};
    return set;
  }

  std::vector<sema::FuncSig *> overloadSet(const std::string &name) {
    std::vector<sema::FuncSig *> out;
    // An instance made through an adapter calls the adapter's functions,
    // in place of any with the same parameter types.
    if (auto a = adapted_.find(name); a != adapted_.end())
      for (const std::string &symbol : a->second)
        if (auto s = sigs_.find(symbol); s != sigs_.end())
          out.push_back(&s->second);
    auto replaced = [&](const sema::FuncSig &f) {
      for (const sema::FuncSig *o : out) {
        if (o->params.size() != f.params.size() || f.isGeneric()) continue;
        bool same = true;
        for (size_t i = 0; same && i < f.params.size(); ++i)
          same = o->params[i].type == f.params[i].type;
        if (same) return true;
      }
      return false;
    };
    size_t adapters = out.size();
    // In code from another module, a name that module defines means its
    // own functions, as it did where it was written and proved: a
    // function of the importer's with the same name is no candidate
    // (#870), or it could capture the call. A name some concept requires
    // is the exception, since a type meets the concept through a function
    // of the importer's, such as `before` at u16 (tests/modules/generics).
    const std::vector<std::string> *own = nullptr;
    if (!adlModule_.empty() && name.find('.') == std::string::npos &&
        !isRequirementName(name))
      if (auto m = overloads_.find(adlModule_ + "." + name);
          m != overloads_.end())
        own = &m->second;
    auto it = overloads_.find(name);
    if (it != overloads_.end())
      for (const std::string &symbol : it->second)
        if (!own || llvm::is_contained(*own, symbol))
          if (auto s = sigs_.find(symbol); s != sigs_.end())
            if (!adapters || !replaced(s->second))
              out.push_back(&s->second);
    // In a generic body, the requirements its constraints promise.
    if (auto r = promisedFns_.find(name); r != promisedFns_.end())
      for (sema::FuncSig *sig : r->second) out.push_back(sig);
    // In code from another module, that module's functions by their own
    // names (ADR 0039, section 6).
    if (!adlModule_.empty() && name.find('.') == std::string::npos)
      if (auto m = overloads_.find(adlModule_ + "." + name);
          m != overloads_.end())
        for (const std::string &symbol : m->second)
          if (auto s = sigs_.find(symbol); s != sigs_.end())
            if (!llvm::is_contained(out, &s->second)) out.push_back(&s->second);
    // While a concept is checked at a record of another module, that
    // module's functions by their own names too: Pia.Mem.HashMap's
    // flat_hash_map meets Pia.Mem.Map's Map in an importer with
    // Pia.Mem.HashMap.valid, as argument-dependent lookup finds them in C++.
    if (name.find('.') == std::string::npos)
      for (const std::string &module : argModules_)
        if (auto m = overloads_.find(module + "." + name);
            m != overloads_.end())
          for (const std::string &symbol : m->second)
            if (auto s = sigs_.find(symbol); s != sigs_.end())
              if (!llvm::is_contained(out, &s->second))
                out.push_back(&s->second);
    // A concept's function, called by its own name in a generic over an
    // imported concept, is also found in the concept's module: a generic of
    // Pia.Core.Algo.Search calls `same`, which Pia.Core.Order defines for
    // u8 as Pia.Core.Order.same (ADR 0039, section 6). The arguments'
    // types choose among them and this module's own (genOverloadedCall),
    // as when Pia.Core.Option's generic `same` over options calls Eq's
    // `same` on its elements; one with the parameter types of a function
    // already found is left out, so it never makes a call ambiguous.
    auto shadowed = [&](const sema::FuncSig &f) {
      for (const sema::FuncSig *o : out) {
        if (o->isGeneric() || f.isGeneric() ||
            o->params.size() != f.params.size())
          continue;
        bool same = true;
        for (size_t i = 0; same && i < f.params.size(); ++i)
          same = o->params[i].type == f.params[i].type;
        if (same) return true;
      }
      return false;
    };
    if (name.find('.') == std::string::npos)
      for (auto &[cname, item] : concepts_) {
        llvm::StringRef module = llvm::StringRef(cname).rsplit('.').first;
        if (module == cname) continue;
        bool requires = false;
        for (const syntax::NodePtr &r : item->kids[3]->kids)
          requires |= r->kind == NodeKind::SigVal && r->text == name;
        if (!requires) continue;
        if (auto m = overloads_.find(module.str() + "." + name); m != overloads_.end())
          for (const std::string &symbol : m->second)
            if (auto s = sigs_.find(symbol); s != sigs_.end())
              if (!llvm::is_contained(out, &s->second) && !shadowed(s->second))
                out.push_back(&s->second);
      }
    return out;
  }

  // The module an imported item came from: its `from:M` flag.
  static std::string fromModule(const Node &item) {
    llvm::SmallVector<llvm::StringRef> words;
    llvm::StringRef(item.flags).split(words, ' ', -1, false);
    for (llvm::StringRef w : words)
      if (w.consume_front("from:")) return w.str();
    return "";
  }

  // The modules of the records among `types`, by their qualified names:
  // `Pia.Mem.HashMap` for `Pia.Mem.HashMap.flat_hash_map<u16, ...>`.
  static std::vector<std::string> recordModules(llvm::ArrayRef<Type> types) {
    std::vector<std::string> out;
    for (Type t : types)
      if (auto rec = mlir::dyn_cast<RecordType>(t)) {
        llvm::StringRef name = llvm::StringRef(rec.getName()).split('<').first;
        auto [module, rest] = name.rsplit('.');
        if (!rest.empty() && !llvm::is_contained(out, module.str()))
          out.push_back(module.str());
      }
    return out;
  }

  // Sets the module whose functions code may call by their own names,
  // while it is generated, and restores the one before. An empty module
  // keeps the one already set.
  struct AdlScope {
    std::string &slot;
    std::string saved;
    AdlScope(std::string &s, std::string module) : slot(s), saved(s) {
      if (!module.empty()) slot = std::move(module);
    }
    ~AdlScope() { slot = std::move(saved); }
  };

  // A call of an overloaded name (ADR 0034). Each argument that is not an
  // integer literal is generated once, at its own type. A candidate is
  // viable if it takes that many arguments, its type parameters can be
  // deduced, and each argument converts to its parameter. A candidate beats
  // another if it is as good for every argument and better for one (an
  // exact type over a conversion), or equal on all of them and not
  // generic while the other is. The unique candidate that beats every
  // other viable one is called.
  R genOverloadedCall(const Node &n, const std::string &name,
                      const std::vector<sema::FuncSig *> &set,
                      const Node *targs, const std::vector<const Node *> &args,
                      Type expected) {
    // A lemma's arguments are spec, `spent c` included, when every
    // candidate is a lemma, as they are once one is chosen.
    bool lemmas = llvm::all_of(set, [](const sema::FuncSig *s) {
      return s->item && hasFlag(*s->item, "lemma");
    });
    struct Restore {
      bool &flag, value;
      ~Restore() { flag = value; }
    } restoreGhost{ghost_, ghost_}, restoreSpent{spentOk_, spentOk_};
    if (lemmas) {
      ghost_ = true;
      spentOk_ = true;
    }
    std::vector<std::optional<TV>> early(args.size());
    // A function's name or a lambda where some candidate takes a borrowed
    // reference is matched by its parameter and result types, and made
    // only for the candidate that wins (ADR 0071, section 4).
    std::vector<std::optional<Callable>> callable(args.size());
    for (size_t i = 0; i < args.size(); ++i) {
      bool borrowedHere = false;
      for (const sema::FuncSig *cand : set)
        borrowedHere |= !cand->isGeneric() && i < cand->params.size() &&
                        types_.borrowedArrow(cand->params[i].type);
      if (borrowedHere)
        callable[i] = callableOf(*args[i]);
      if (callable[i])
        continue;
      if (!isLiteral(*args[i]) && !untypedRecord(*args[i]) &&
          valuesOf(*args[i]).empty()) {
        // Where every candidate takes a spec-only scalar here, such as
        // Heap.make's `id : int`, the argument is spec, as it is once a
        // candidate is chosen (ADR 0041).
        Type spec;
        bool allSpec = !set.empty();
        for (const sema::FuncSig *cand : set) {
          Type t = !cand->isGeneric() && i < cand->params.size()
                       ? cand->params[i].type
                       : Type();
          allSpec &= t && isSpecScalar(t) && (!spec || spec == t);
          spec = t;
        }
        early[i] = genExpr(*args[i], allSpec ? spec : Type());
        if (!early[i]) return std::nullopt;
        // Made before a candidate is chosen, a linear name reads as
        // consumed, so a later argument could not borrow it (`has c c.n`,
        // #951). Where no candidate moves it, it is only borrowed; where
        // one does, the winner's call moves it again (moveArgument). A
        // generic candidate has no parameters of its own until an instance
        // is made, so its modifiers are read from its parameter nodes
        // (`begin a a 0` over an imported set, #1063). A candidate that
        // takes another number of arguments cannot be chosen.
        bool movedHere = llvm::any_of(set, [&](const sema::FuncSig *cand) {
          if (!cand->isGeneric())
            return i >= cand->params.size() ||
                   sema::hasModifier(cand->params[i].modifiers, "moved");
          std::vector<const Node *> vps = valueParamsOf(*cand);
          if (vps.size() != args.size())
            return false;
          const Node &p = *vps[i];
          if (p.kids.empty() || p.kids[0]->kind != NodeKind::Annot ||
              p.kids[0]->kids.empty())
            return true;
          return sema::hasModifier(p.kids[0]->kids[0]->text, "moved");
        });
        if (!movedHere)
          unconsume(*args[i]);
      }
    }
    if (lemmas) {
      ghost_ = restoreGhost.value;
      spentOk_ = restoreSpent.value;
    }
    // A borrowed parameter's argument is made by genBorrowedArgument.
    auto unmade = [&](const sema::FuncSig &callee) {
      for (size_t i = 0; i < args.size() && i < callee.params.size(); ++i)
        if (types_.borrowedArrow(callee.params[i].type))
          early[i].reset();
    };
    struct Candidate {
      sema::FuncSig *sig;  // the candidate, or a generic's instance
      bool generic = false;
      std::map<std::string, Type> bound;
      std::vector<int> score;  // per argument: 2 exact, 1 conversion
      const sema::FuncSig *origin = nullptr;  // the overload itself
      Choice choice;                          // its adapters
      std::string label;
    };
    // The signatures of generic instances that are only being considered:
    // an instance is made, and so generated and proved, only if it wins.
    std::deque<sema::FuncSig> trial;
    size_t generics = 0;
    for (sema::FuncSig *cand : set) generics += cand->isGeneric();
    std::vector<Candidate> viable;
    std::vector<std::string> rejected;
    auto argTypes = [&] {
      std::string out = "(";
      for (size_t i = 0; i < args.size(); ++i)
        out += (i ? ", " : "") + (early[i] ? typeName(early[i]->type)
                                  : untypedRecord(*args[i])
                                      ? "a record literal"
                                      : "an integer literal");
      return out + ")";
    };
    for (sema::FuncSig *cand : set) {
      std::string label =
          !cand->isGeneric() ? "'" + cand->name + "'"
          : generics == 1    ? "the generic '" + name + "'"
                             : "the generic '" + name + "' at line " +
                                std::to_string(cand->item->loc.line);
      sema::FuncSig *sig = cand;
      std::map<std::string, Type> bound;
      // The adapters the call names, and those this candidate uses.
      std::map<std::string, std::string> named;
      Choice choice;
      if (cand->isGeneric()) {
        std::vector<const Node *> vps = valueParamsOf(*cand);
        if (vps.size() != args.size()) {
          rejected.push_back(label + " takes " +
                             plural(vps.size(), "argument"));
          continue;
        }
        if (!bindTypeArgs(*cand, targs, bound, &named)) return std::nullopt;
        bool clash = false;
        for (size_t i = 0; i < args.size() && !clash; ++i) {
          const Node &p = *vps[i];
          if (!early[i] || p.kids.empty() ||
              p.kids[0]->kind != NodeKind::Annot)
            continue;
          clash = !types_.unify(*p.kids[0], early[i]->type, cand->typeParams,
                                bound);
        }
        if (const Node *ra = retAnnotOf(*cand))
          if (expected && !isUnit(expected))
            types_.unify(*ra, expected, cand->typeParams, bound);
        std::string unknown;
        for (const std::string &t : cand->typeParams)
          if (!bound.count(t)) unknown = t;
        if (clash || !unknown.empty()) {
          rejected.push_back(label + (clash ? " does not fit these types"
                                            : ": '" + unknown +
                                                  "' cannot be deduced"));
          continue;
        }
        // A type that does not meet a constraint removes the candidate.
        if (std::optional<std::string> why =
                constraintsUnmet(*cand, bound, named, &choice)) {
          rejected.push_back(label + ": " + *why);
          continue;
        }
        trial.push_back(*cand);
        sig = &trial.back();
        sig->typeArgs = bound;
        sig->result = Type();
        // A signature that cannot be formed for these types removes the
        // candidate (ADR 0035, "What may fail softly").
        std::optional<std::string> soft;
        bool formed = substitute(*sig, soft);
        if (!formed && soft) {
          rejected.push_back(label + ": " + *soft);
          continue;
        }
        if (!formed) return std::nullopt;
      } else if (targs) {
        rejected.push_back(label + " is not generic");
        continue;
      } else if (sig->params.size() != args.size()) {
        rejected.push_back(label + " takes " +
                           plural(sig->params.size(), "argument"));
        continue;
      }
      Candidate c{sig, cand->isGeneric(), bound, {}, cand, choice, label};
      bool fits = true;
      for (size_t i = 0; i < args.size() && fits; ++i) {
        Type want = sig->params[i].type;
        int score = 0;
        if (types_.borrowedArrow(want))
          score = takesBorrowed(want, callable[i], early[i]) ? 2 : 0;
        else if (callable[i])
          score = 0;
        else if (!early[i] && untypedRecord(*args[i]))
          score = hasExactlyFields(want, *args[i]) ? 2 : 0;
        else if (!early[i] && !valuesOf(*args[i]).empty())
          score = llvm::any_of(
                      valuesOf(*args[i]),
                      [&](const sema::FuncSig *v) { return v->result == want; })
                      ? 2
                      : 0;
        else if (!early[i])
          score = mlir::isa<IntType>(want) ? 2 : 0;
        else if (early[i]->type == want)
          score = 2;
        else if (converts(early[i]->type, want))
          score = 1;
        fits = score > 0;
        c.score.push_back(score);
      }
      if (!fits) {
        rejected.push_back(label + " does not take these types");
        continue;
      }
      viable.push_back(std::move(c));
    }
    // `--explain-overloads`: every candidate, why each one that was
    // removed was, and which one the call chose (ADR 0035).
    auto explain = [&](const Candidate *chosen, const std::string &outcome) {
      if (!options_.explanations || checking_ ||
          n.loc.line != options_.explainLine)
        return;
      auto note = [&](std::string m) {
        options_.explanations->push_back({n.loc, std::move(m)});
      };
      note("the call of '" + name + "' with " + argTypes() + " has " +
           plural(viable.size() + rejected.size(), "candidate"));
      for (const Candidate &c : viable)
        note("  " + c.label + ": " +
             (&c == chosen ? std::string("viable, and chosen")
                           : std::string("viable")));
      for (const std::string &r : rejected) note("  removed: " + r);
      if (!outcome.empty()) note("  " + outcome);
    };
    if (viable.empty()) explain(nullptr, "no candidate is left");
    if (viable.empty() && checking_) {
      std::vector<Type> abstract;
      for (const std::optional<TV> &e : early)
        if (e && archetypes_.count(e->type)) abstract.push_back(e->type);
      if (!abstract.empty()) return fail(n, notPromised(name, abstract));
    }
    if (viable.empty()) {
      std::string why = "no overload of '" + name + "' takes " + argTypes();
      for (const std::string &r : rejected) why += "; " + r;
      return fail(n, why);
    }
    // A call with no arguments, as of the constant a concept requires
    // (a monoid's `empty`), is told apart by the type its context expects
    // (ADR 0106, section 4).
    // With no type expected, a generic body means its own requirement,
    // whose type is one of its type parameters.
    if (args.empty() && viable.size() > 1) {
      auto fits = [&](const Candidate &c) {
        return expected ? c.sig->result == expected
                        : checking_ && archetypes_.count(c.sig->result) > 0;
      };
      if (llvm::any_of(viable, fits))
        llvm::erase_if(viable, [&](const Candidate &c) { return !fits(c); });
    }
    auto beats = [&](const Candidate &a, const Candidate &b) {
      bool better = false;
      for (size_t i = 0; i < a.score.size(); ++i) {
        if (a.score[i] < b.score[i]) return false;
        better = better || a.score[i] > b.score[i];
      }
      if (better || (!a.generic && b.generic)) return true;
      // Between generics, the more specific parameter patterns, then the
      // stronger constraints.
      return a.generic && b.generic &&
             moreSpecific(*a.origin, *b.origin) > 0;
    };
    const Candidate *best = nullptr;
    for (const Candidate &c : viable) {
      bool all = true;
      for (const Candidate &o : viable)
        if (&o != &c && !beats(c, o)) all = false;
      if (all) best = &c;
    }
    if (!best) {
      // Candidates no other beats, all with the same parameter types:
      // overloads told apart by their preconditions (ADR 0034). The call
      // goes to the least specific; the verifier may choose a more
      // specific one whose precondition it proves at the call.
      std::vector<const Candidate *> top;
      for (const Candidate &c : viable) {
        bool beaten = false;
        for (const Candidate &o : viable)
          if (&o != &c && beats(o, c)) beaten = true;
        if (!beaten) top.push_back(&c);
      }
      auto twins = top.empty() ? preconditionOrder_.end()
                               : preconditionOrder_.find(top[0]->sig->name);
      bool tied = top.size() > 1 && twins != preconditionOrder_.end();
      for (const Candidate *c : top)
        tied = tied && !c->generic &&
               llvm::is_contained(twins->second, c->sig->name);
      if (tied) {
        std::vector<std::string> order;
        for (const std::string &sym : twins->second)
          for (const Candidate *c : top)
            if (c->sig->name == sym) order.push_back(sym);
        sema::FuncSig &general = sigs_.at(order.back());
        // A contract means the same in every build: it uses the general
        // overload.
        if (!contract_) {
          llvm::SmallVector<mlir::Attribute> refs;
          for (const std::string &sym : order)
            refs.push_back(mlir::FlatSymbolRefAttr::get(&ctx_, sym));
          openCandidates_ = b_.getArrayAttr(refs);
          openFor_ = order.back();
        }
        explain(nullptr, "the verifier chooses among them by precondition, "
                         "most specific first");
        unmade(general);
        return genCall(n, general, args, &early);
      }
      std::string why = "the call of '" + name + "' with " + argTypes() +
                        " is ambiguous between";
      bool generic = false;
      for (size_t i = 0; i < viable.size(); ++i) {
        const std::string &l = viable[i].label;
        bool quoted = !l.empty() && l[0] == '\'';
        why += (i ? (i + 1 == viable.size() ? " and " : ", ") : " ") +
               (quoted ? l : l.substr(4));
        generic = generic || viable[i].generic;
      }
      explain(nullptr, "none of them is the most specific");
      return fail(n, why + (generic ? "; neither is more specific than the "
                                      "other"
                                    : "; give the arguments' types, as in "
                                      "'let x : u8 = ...'"));
    }
    explain(best, "");
    sema::FuncSig *callee = best->sig;
    if (best->generic) {
      callee = genericInstance(*best->origin, best->bound, best->choice);
      if (!callee) return std::nullopt;
    }
    unmade(*callee);
    return genCall(n, *callee, args, &early);
  }

  // What overload resolution knows of a function's name or a lambda passed
  // where a candidate takes a borrowed reference: how many parameters it
  // takes, and its function type when every type is written.
  struct Callable {
    size_t arity = 0;
    mlir::FunctionType type;
  };
  std::optional<Callable> callableOf(const Node &a) {
    const Node *fn = &a;
    if (a.kind == NodeKind::RecordLit && a.kids.size() == 1 &&
        a.kids[0]->kind == NodeKind::FieldInit &&
        llvm::StringRef(a.kids[0]->text).starts_with("raw#") &&
        a.kids[0]->kids.size() == 1)
      fn = a.kids[0]->kids[0].get();
    if (fn->kind == NodeKind::Name && fn->flags.empty() && !lookup(fn->text)) {
      std::vector<sema::FuncSig *> set = overloadSet(fn->text);
      if (set.size() != 1 || set[0]->isGeneric())
        return std::nullopt;
      const sema::FuncSig &f = *set[0];
      llvm::SmallVector<Type> in;
      for (const sema::Param &p : f.params)
        in.push_back(p.type);
      llvm::SmallVector<Type> out;
      if (f.result && !isUnit(f.result))
        out.push_back(f.result);
      return Callable{in.size(), mlir::FunctionType::get(&ctx_, in, out)};
    }
    if (fn->kind != NodeKind::Lambda)
      return std::nullopt;
    Callable c;
    llvm::SmallVector<Type> in, out;
    bool typed = true;
    const Node *ret = nullptr;
    for (const NodePtr &k : fn->kids) {
      if (k->kind == NodeKind::RetAnnot)
        ret = k.get();
      if (k->kind != NodeKind::LParam)
        continue;
      ++c.arity;
      if (k->kids.size() < 2 || k->kids[1]->kind != NodeKind::Annot) {
        typed = false;
        continue;
      }
      Type t = types_.resolveAnnot(*k->kids[1]);
      if (!t)
        return std::nullopt;
      in.push_back(t);
    }
    if (typed && ret && !ret->kids.empty() &&
        ret->kids[0]->kind == NodeKind::Annot) {
      Type r = types_.resolveAnnot(*ret->kids[0]);
      if (!r)
        return std::nullopt;
      if (!isUnit(r))
        out.push_back(r);
      c.type = mlir::FunctionType::get(&ctx_, in, out);
    }
    return c;
  }

  // Whether a borrowed parameter of type `want` takes the argument: one
  // of the same function type, or a lambda of as many parameters whose
  // types are not written; a stored reference of the same function type;
  // or a borrowed reference of the same arrow.
  bool takesBorrowed(Type want, const std::optional<Callable> &c,
                     const std::optional<TV> &e) {
    auto rt = mlir::cast<RecordType>(want);
    auto code = mlir::cast<mlir::FunctionType>(rt.getFieldTypes()[0]);
    auto own = mlir::FunctionType::get(&ctx_, code.getInputs().drop_front(),
                                       code.getResults());
    if (c)
      return c->type ? c->type == own : c->arity == own.getNumInputs();
    if (!e)
      return false;
    if (e->type == want || e->type == own)
      return true;
    if (std::optional<std::string> field = arrowField(e->type))
      return mlir::cast<RecordType>(e->type).getFieldTypes()[0] == own;
    return false;
  }

  // Whether `coerce` accepts a value of type `from` where `to` is wanted.
  static bool converts(Type from, Type to) {
    if (mlir::isa<IntType>(from) && mlir::isa<IntType>(to)) return true;
    if (auto a = mlir::dyn_cast<ArrayType>(from))
      if (auto sl = mlir::dyn_cast<SliceType>(to))
        return a.getElementType() == sl.getElementType();
    return false;
  }

  // The value parameters of a function as written: not `()` and not the
  // type parameters.
  static std::vector<const Node *> valueParamsOf(const sema::FuncSig &sig) {
    std::vector<const Node *> out;
    for (const syntax::NodePtr &p : sig.item->kids[0]->kids)
      if (p->kind != NodeKind::ParamUnit && !sema::isTypeParam(*p))
        out.push_back(p.get());
    return out;
  }

  static const Node *retAnnotOf(const sema::FuncSig &sig) {
    const Node &ret = *sig.item->kids[1];
    return ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
                   ret.kids[0]->kind == NodeKind::Annot
               ? ret.kids[0].get()
               : nullptr;
  }

  // --- concepts (ADR 0034) -------------------------------------------

  // Adapters by name: the concept and arguments each adapts, `Same<u8>`,
  // and its functions by name.
  struct AdapterInfo {
    std::string name;
    std::string key;      // `Same<u8>`
    std::string spelled;  // `Same u8`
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

  // Resolves a candidate's signature for its type arguments. A type that a
  // metaprogram cannot form leaves its reason in `soft` instead of an
  // error, so the caller can remove the candidate (ADR 0035).
  bool substitute(sema::FuncSig &sig, std::optional<std::string> &soft) {
    std::optional<std::string> *saved = softFailure_;
    softFailure_ = &soft;
    bool ok = sema::resolveSignature(sig, types_, diags_);
    softFailure_ = saved;
    return ok;
  }

  // Makes every type-level metaprogram callable from types and `where`
  // predicates.
  void collectTypeFunctions(const Node &program) {
    for (const syntax::NodePtr &item : program.kids) {
      if (!syntax::isTypeLevelMetaItem(*item)) continue;
      const Node &ret = *item->kids[1]->kids[0]->kids[1];
      // One that makes a type or a type's value argument is called from
      // types; one that decides is called from constraints.
      bool value = ret.kind == NodeKind::TypeName && ret.text == "usize";
      auto &table =
          ret.kind == NodeKind::TypeKind || value ? typeFns_ : typePredicates_;
      if (typeFns_.count(item->text) || typePredicates_.count(item->text)) {
        diags_.error(item->loc, "'" + item->text + "' is already defined");
        continue;
      }
      table[item->text] = item.get();
      interp_.define(*item);
    }
    checkTotality();
    meta::TypeHost host;
    host.named = [this](const std::string &name) -> std::optional<std::string> {
      Type t = types_.builtin(name);
      if (!t) t = types_.named(name);
      if (!t) return std::nullopt;
      return typeValue(t)->s;
    };
    host.info = [this](const std::string &spelling) {
      return typeInfo(typeValues_.at(spelling));
    };
    // `target_value "vector_bits"`, for the target being compiled for
    // (ADR 0087).
    host.target = [this](const std::string &name) {
      return targetModelValue(options_.triple, name);
    };
    interp_.setTypeHost(std::move(host));
    types_.setTypeFunctions(
        [this](const std::string &name) { return typeFns_.count(name) != 0; },
        [this](const std::string &name, llvm::ArrayRef<Type> args,
               syntax::SourceLoc at) {
          return callTypeFunction(name, args, at);
        });
    types_.setTypePredicates(
        [this](const std::string &name) {
          return typePredicates_.count(name) != 0;
        },
        [this](const Node &q, const std::map<std::string, Type> &bound,
               const std::set<std::string> &valueNames)
            -> std::optional<std::string> {
          // A stand-in stands for every argument, so an instance formed to
          // rank overloads meets every constraint.
          for (auto &[name, t] : bound)
            if (standIns_.contains(t) || valueStandIns_.contains(t))
              return std::nullopt;
          return predicateUnmet(q, bound, valueNames);
        });
    types_.setOnStandIn([this](Type t) {
      if (standIns_.contains(t) || valueStandIns_.contains(t)) {
        if (checking_)
          opaqueStandIn_ = true;
        return true;
      }
      return false;
    });
    types_.setOnTypeTheory([this](const sema::Generic &g,
                                  llvm::ArrayRef<Type> args,
                                  syntax::SourceLoc at) {
      if (!discoveredTypeTheories_)
        return;
      for (Type a : args)
        if (standIns_.contains(a) || valueStandIns_.contains(a))
          return;
      TypeTheoryReq req;
      req.generic = g.name;
      req.at = at;
      for (size_t i = 0; i < args.size(); ++i) {
        const Node *vt = i < g.valueTypes.size() ? g.valueTypes[i] : nullptr;
        if (vt) {
          auto single = mlir::dyn_cast<IntType>(args[i]);
          if (!single || single.getLo() != single.getHi())
            return;
          req.args.push_back(llvm::toString(single.getLo(), 10, true));
          req.isValue.push_back(true);
        } else {
          req.args.push_back(sema::typeName(args[i]));
          req.isValue.push_back(false);
        }
      }
      discoveredTypeTheories_->push_back(std::move(req));
    });
  }

  // `lanes_theory<t, k>.lane` or `M.lanes_theory<f32, 4>.lane`: resolves a
  // member of a generated theory instance (ADR 0088, section 3), or nullopt
  // when `field` is an ordinary record field access.
  std::optional<std::string> resolveTheoryInstanceMember(const Node &field) {
    if (field.kind != NodeKind::Field || field.kids.size() != 1 ||
        field.kids[0]->kind != NodeKind::Instantiate ||
        field.kids[0]->kids.size() < 2)
      return std::nullopt;
    const Node &inst = *field.kids[0];
    std::function<std::string(const Node &)> dotted =
        [&](const Node &e) -> std::string {
      if (e.kind == NodeKind::Name)
        return e.text;
      if (e.kind == NodeKind::Field && e.kids.size() == 1) {
        std::string b = dotted(*e.kids[0]);
        return b.empty() ? "" : b + "." + e.text;
      }
      return "";
    };
    std::string gen = dotted(*inst.kids[0]);
    if (gen.empty())
      return std::nullopt;
    std::string args;
    for (size_t i = 1; i < inst.kids.size(); ++i) {
      const Node &a = *inst.kids[i];
      std::string piece;
      if (a.kind == NodeKind::IntLit || a.kind == NodeKind::FloatLit ||
          a.kind == NodeKind::BoolLit || a.kind == NodeKind::StringLit) {
        piece = a.text;
      } else if (a.kind == NodeKind::Name || a.kind == NodeKind::TypeName) {
        if (const sema::TypeResolver::ValueArg *vp =
                types_.valueParam(a.text)) {
          piece = llvm::toString(vp->value, 10, true);
        } else if (Type tp = types_.typeParam(a.text)) {
          if (standIns_.contains(tp) || valueStandIns_.contains(tp)) {
            if (checking_)
              opaqueStandIn_ = true;
            return std::nullopt;
          }
          auto single = mlir::dyn_cast<IntType>(tp);
          piece = (single && single.getLo() == single.getHi())
                      ? llvm::toString(single.getLo(), 10, true)
                      : sema::typeName(tp);
        } else if (Type bt = types_.builtin(a.text)) {
          piece = sema::typeName(bt);
        } else if (Type nt = types_.named(a.text)) {
          piece = sema::typeName(nt);
        } else {
          piece = a.text;
        }
      } else {
        Type rt = types_.resolve(a);
        if (!rt)
          return std::nullopt;
        if (standIns_.contains(rt) || valueStandIns_.contains(rt)) {
          if (checking_)
            opaqueStandIn_ = true;
          return std::nullopt;
        }
        auto single = mlir::dyn_cast<IntType>(rt);
        piece = (single && single.getLo() == single.getHi())
                    ? llvm::toString(single.getLo(), 10, true)
                    : sema::typeName(rt);
      }
      args += (i > 1 ? ", " : "") + piece;
    }
    std::string suffix = "<" + args + ">." + field.text;
    std::string direct = gen + suffix;
    if (sigs_.count(direct) || overloads_.count(direct))
      return direct;
    if (gen.find('.') == std::string::npos && !moduleName_.empty()) {
      std::string qualified = moduleName_ + "." + direct;
      if (sigs_.count(qualified) || overloads_.count(qualified))
        return qualified;
    }
    return std::nullopt;
  }

  // Decides which type-level metaprograms terminate (ADR 0035, "Constraints
  // are total"): each one on its own, then through what it calls. One that
  // does not is only an error where a type or a constraint uses it.
  void checkTotality() {
    auto isMeta = [this](const std::string &n) {
      return typeFns_.count(n) || typePredicates_.count(n);
    };
    std::map<std::string, std::set<std::string>> callees;
    for (auto *table : {&typeFns_, &typePredicates_})
      for (auto &[name, item] : *table) {
        // A name a type-level metaprogram cannot call is caught when it
        // runs; only the metaprograms it can call matter here.
        if (std::optional<std::string> why =
                meta::checkOwnTotality(*item, isMeta, callees[name]))
          notTotal_[name] = *why;
      }
    // Through its callees: a cycle between metaprograms would need one
    // measure that all of them decrease, which is not supported yet.
    std::map<std::string, int> state;  // 1 visiting, 2 done
    std::function<void(const std::string &, std::vector<std::string> &)>
        visit = [&](const std::string &name, std::vector<std::string> &path) {
          state[name] = 1;
          path.push_back(name);
          for (const std::string &c : callees[name]) {
            if (state[c] == 1) {
              std::string cycle;
              auto from = std::find(path.begin(), path.end(), c);
              for (auto it = from; it != path.end(); ++it)
                cycle += "'" + *it + "' calls ";
              cycle += "'" + c + "'";
              for (auto it = from; it != path.end(); ++it)
                if (!notTotal_.count(*it))
                  notTotal_[*it] = "it is mutually recursive (" + cycle +
                                   "), which is not supported yet";
              continue;
            }
            if (state[c] == 0) visit(c, path);
            if (notTotal_.count(c) && !notTotal_.count(name))
              notTotal_[name] = "it calls '" + c + "', which may not "
                                "terminate: " + notTotal_.at(c);
          }
          path.pop_back();
          state[name] = 2;
        };
    for (auto &[name, cs] : callees) {
      std::vector<std::string> path;
      if (state[name] == 0) visit(name, path);
    }
  }

  // The error for a use of a metaprogram that may not terminate, or
  // nothing. `use` says where it is used: "a type" or "a constraint".
  bool reportNotTotal(const std::string &name, syntax::SourceLoc at,
                      const char *use) {
    auto it = notTotal_.find(name);
    if (it == notTotal_.end()) return false;
    std::string key = name + "@" + std::to_string(at.line) + ":" +
                      std::to_string(at.column);
    if (!reportedNotTotal_.insert(key).second) return true;
    diags_.error(at, "'" + name + "' is used in " + use +
                         ", so it must terminate, but " + it->second);
    return true;
  }

  // The type-level metaprograms that `n` names.
  void metaNamesIn(const Node &root, std::vector<const Node *> &out) const {
    syntax::preorder(root, [&](const Node &n) {
      if (n.kind == NodeKind::Name &&
          (typeFns_.count(n.text) || typePredicates_.count(n.text)))
        out.push_back(&n);
      return true;
    });
  }

  // A metaprogram error, unless it ran out of steps, which no
  // metaprogram that is proved to terminate should, so that is the
  // compiler's fault (ADR 0035).
  static bool isInternal(const meta::MetaError &e) {
    return e.message.rfind("the metaprogram ran out of fuel", 0) == 0;
  }

  std::string metaFailure(const meta::MetaError &e) {
    if (isInternal(e))
      return "internal compiler error: a metaprogram that terminates ran "
             "out of steps (" + e.message + ")";
    return e.message;
  }

  // What a type is made of, for `type_kind`, `element`, `field_types`,
  // `type_args` and `size_of`.
  meta::TypeInfo typeInfo(Type t) {
    meta::TypeInfo info;
    info.size = byteSize(t);
    if (mlir::isa<IntType>(t)) {
      info.kind = "int";
    } else if (mlir::isa<mlir::FloatType>(t)) {
      info.kind = "float";
    } else if (t == types_.boolType()) {
      info.kind = "bool";
    } else if (types_.isUnit(t)) {
      info.kind = "unit";
    } else if (auto a = mlir::dyn_cast<ArrayType>(t)) {
      info.kind = "array";
      info.element = typeValue(a.getElementType())->s;
      info.length = static_cast<int64_t>(a.getLength());
    } else if (auto sl = mlir::dyn_cast<SliceType>(t)) {
      info.kind = "slice";
      info.element = typeValue(sl.getElementType())->s;
    } else if (types_.isVariant(t)) {
      info.kind = "variant";
      for (const sema::Ctor *c : types_.ctorsOf(t))
        if (c->payload) info.fields.push_back(typeValue(c->payload)->s);
    } else if (auto r = mlir::dyn_cast<RecordType>(t)) {
      info.kind = standIns_.contains(t) ? "unknown" : "record";
      for (Type f : r.getFieldTypes())
        info.fields.push_back(typeValue(f)->s);
    } else {
      info.kind = "unknown";
    }
    if (const sema::Instance *inst = types_.instanceOf(t)) {
      info.generic = inst->generic;
      for (Type a : inst->args) info.args.push_back(typeValue(a)->s);
    }
    return info;
  }

  // A type as a metaprogram's value.
  meta::ValuePtr typeValue(Type t) {
    std::string spelling = sema::typeName(t);
    typeValues_[spelling] = t;
    return meta::Interpreter::typeValue(std::move(spelling));
  }

  // `size_of t`: the bytes a value takes. An integer takes the smallest of
  // 1, 2, 4 or 8 bytes that holds its range, a bool 1, an array its
  // elements', and a record the sum of its fields' (before layout packs
  // them, ADR 0030). A slice and a stand-in have no fixed size.
  std::optional<int64_t> byteSize(Type t) {
    if (standIns_.contains(t)) return std::nullopt;
    if (auto i = mlir::dyn_cast<IntType>(t)) {
      llvm::APInt lo = i.getLo(), hi = i.getHi();
      unsigned bits = lo.isNegative()
                          ? std::max(lo.getSignificantBits(),
                                     hi.getSignificantBits())
                          : hi.getActiveBits();
      for (unsigned w : {8u, 16u, 32u, 64u})
        if (bits <= w) return w / 8;
      return std::nullopt;
    }
    if (t == types_.boolType()) return 1;
    if (types_.isUnit(t)) return 0;
    if (auto f = mlir::dyn_cast<mlir::FloatType>(t))
      return f.getWidth() / 8;
    if (auto a = mlir::dyn_cast<ArrayType>(t)) {
      std::optional<int64_t> e = byteSize(a.getElementType());
      if (!e) return std::nullopt;
      return *e * static_cast<int64_t>(a.getLength());
    }
    if (auto r = mlir::dyn_cast<RecordType>(t)) {
      int64_t total = 0;
      for (Type f : r.getFieldTypes()) {
        std::optional<int64_t> n = byteSize(f);
        if (!n) return std::nullopt;
        total += *n;
      }
      return total;
    }
    return std::nullopt;
  }

  // `widen u8` in a type: runs the metaprogram `widen` on u8. Its failure
  // is an error at the type for now; ADR 0035 step 3 makes it remove an
  // overload candidate instead.
  Type callTypeFunction(const std::string &name, llvm::ArrayRef<Type> args,
                        syntax::SourceLoc at) {
    std::string spelled = name;
    for (Type a : args) {
      std::string t = sema::typeName(a);
      spelled += t.find(' ') == std::string::npos ? " " + t : " (" + t + ")";
    }
    if (reportNotTotal(name, at, "a type")) return {};
    size_t arity = interp_.arity(name);
    if (args.size() != arity) {
      diags_.error(at, "'" + name + "' takes " + std::to_string(arity) +
                           " type argument" + (arity == 1 ? "" : "s") +
                           ", found " + std::to_string(args.size()));
      return {};
    }
    // A stand-in stands for every type, and so does what a metaprogram
    // makes of it: `widen t` is known only for each instance.
    for (Type a : args)
      if (standIns_.contains(a)) {
        Type r = RecordType::get(&ctx_, spelled, {}, {});
        standIns_.insert(r);
        if (checking_) opaqueStandIn_ = true;
        return r;
      }
    // A `usize` parameter takes a value argument, int{4..4}, as the
    // integer 4 (ADR 0087).
    const Node *item =
        typeFns_.count(name) ? typeFns_.at(name) : typePredicates_.at(name);
    std::vector<meta::ValuePtr> values;
    for (size_t i = 0; i < args.size(); ++i) {
      const Node &pt = *item->kids[0]->kids[i]->kids[0]->kids[1];
      if (pt.kind == NodeKind::TypeKind) {
        values.push_back(typeValue(args[i]));
        continue;
      }
      auto single = mlir::dyn_cast<IntType>(args[i]);
      if (!single || single.getLo() != single.getHi()) {
        diags_.error(at, "'" + name + "' takes a value for '" +
                             item->kids[0]->kids[i]->text + "', not " +
                             sema::typeName(args[i]));
        return {};
      }
      meta::Value n;
      n.kind = meta::Value::Kind::Int;
      n.i = single.getLo().getSExtValue();
      values.push_back(std::make_shared<const meta::Value>(std::move(n)));
    }
    interp_.setSite(at);
    try {
      meta::ValuePtr v = interp_.call(name, std::move(values));
      const Node &ret = *item->kids[1]->kids[0]->kids[1];
      // A value argument comes back as the type int{v..v}, which is how
      // a type's value arguments are spelled.
      if (ret.kind == NodeKind::TypeName && ret.text == "usize") {
        if (v->kind != meta::Value::Kind::Int || v->i < 0) {
          diags_.error(at, "'" + name +
                               "' must return a usize, but "
                               "returned " +
                               (v->kind == meta::Value::Kind::Int
                                    ? std::string("a negative integer")
                                    : meta::Interpreter::kindName(v->kind)));
          return {};
        }
        llvm::APInt n(kWidth, static_cast<uint64_t>(v->i));
        return IntType::get(&ctx_, n, n);
      }
      if (v->kind != meta::Value::Kind::Type) {
        diags_.error(at, "'" + name + "' must return a type, but returned " +
                             meta::Interpreter::kindName(v->kind));
        return {};
      }
      return typeValues_.at(v->s);
    } catch (const meta::MetaError &e) {
      std::string why = "the type '" + spelled + "' cannot be formed: " +
                        metaFailure(e);
      // A failure removes the candidate being substituted; running out of
      // steps never does.
      if (softFailure_ && !isInternal(e)) {
        if (!*softFailure_) *softFailure_ = why;
      } else {
        diags_.error(at, why);
      }
    } catch (const meta::Deferred &d) {
      diags_.error(at, "the type '" + spelled + "' cannot be formed: it "
                       "needs the type '" + d.type + "'");
    }
    return {};
  }

  // A `where` predicate as written: `size_of t <= 8`. Only an argument of
  // a call is parenthesised.
  static std::string predicateText(const Node &n, bool nested = false) {
    static const std::map<std::string, std::string> infix = {
        {"eq", "="},  {"ne", "<>"}, {"lt", "<"},       {"gt", ">"},
        {"le", "<="}, {"ge", ">="}, {"add", "+"},      {"sub", "-"},
        {"mul", "*"}, {"div", "/"}, {"rem", "%"},      {"and", "&&"},
        {"or", "||"}, {"implies", "==>"},              {"iff", "<==>"},
    };
    switch (n.kind) {
      case NodeKind::Name: case NodeKind::IntLit: case NodeKind::BoolLit:
      case NodeKind::TypeName:
        return n.text;
      case NodeKind::StringLit:
        return "\"" + n.text + "\"";
      case NodeKind::Apply: {
        std::string out;
        auto op = n.kids[0]->kind == NodeKind::Name
                      ? infix.find(n.kids[0]->text)
                      : infix.end();
        if (op != infix.end() && n.kids.size() == 3)
          out = predicateText(*n.kids[1]) + " " + op->second + " " +
                predicateText(*n.kids[2]);
        else
          for (size_t i = 0; i < n.kids.size(); ++i)
            out += (i ? " " : "") + predicateText(*n.kids[i], true);
        return nested ? "(" + out + ")" : out;
      }
      default:
        return "...";
    }
  }

  // Why the predicate `q` of a `where` is false for the type arguments
  // `bound`, or nothing when it holds. With a stand-in among them, it holds
  // only when the generic being defined promises the same predicate.
  std::optional<std::string>
  predicateUnmet(const Node &q, const std::map<std::string, Type> &bound,
                 const std::set<std::string> &valueNames = {}) {
    std::string text = predicateText(q);
    std::vector<const Node *> metas;
    metaNamesIn(q, metas);
    for (const Node *m : metas)
      if (reportNotTotal(m->text, m->loc, "a constraint"))
        return "its constraint '" + text + "' may not terminate";
    bool abstract = false;
    std::map<std::string, std::string> rename;
    for (auto &[name, t] : bound)
      if (archetypes_.count(t)) {
        abstract = true;
        rename[name] = archetypes_.at(t).name;
      }
    if (abstract) {
      auto dumped = [](const Node &n) {
        std::ostringstream os;
        syntax::dump(os, n);
        return os.str();
      };
      NodePtr copy = syntax::clone(q);
      renameNames(*copy, rename, nullptr);
      std::string want = dumped(*copy);
      for (auto &[t, a] : archetypes_)
        for (const Node *p : a.predicates)
          if (dumped(*p) == want) return std::nullopt;
      return "the constraint '" + text + "' is not promised by the "
             "constraints of the function being defined";
    }
    std::vector<std::pair<std::string, meta::ValuePtr>> env;
    std::string forTypes;
    for (auto &[name, t] : bound) {
      // A type's value parameter, `k`, is its integer (ADR 0087).
      auto single = mlir::dyn_cast<IntType>(t);
      if (valueNames.count(name) && single) {
        meta::Value n;
        n.kind = meta::Value::Kind::Int;
        n.i = single.getLo().getSExtValue();
        env.emplace_back(name,
                         std::make_shared<const meta::Value>(std::move(n)));
        forTypes += (forTypes.empty() ? "" : ", ") + name + " = " +
                    llvm::toString(single.getLo(), 10, true);
        continue;
      }
      env.emplace_back(name, typeValue(t));
      forTypes += (forTypes.empty() ? "" : ", ") + name + " = " +
                  sema::typeName(t);
    }
    interp_.setSite(q.loc);
    try {
      meta::ValuePtr v = interp_.evalWith(q, env);
      if (v->kind != meta::Value::Kind::Bool) {
        diags_.error(q.loc, "the constraint '" + text + "' must be a bool, "
                            "but it is " +
                            meta::Interpreter::kindName(v->kind));
        return "its constraint '" + text + "' is not a bool";
      }
      if (v->b) return std::nullopt;
      return "the constraint '" + text + "' is false for " + forTypes;
    } catch (const meta::MetaError &e) {
      // The metaprograms a constraint uses terminate, so a failure removes
      // the candidate, with the reason (ADR 0035). Running out of steps
      // anyway is the compiler's fault.
      std::string why = "the constraint '" + text + "' cannot be checked "
                        "for " + forTypes + ": " + metaFailure(e);
      if (isInternal(e)) diags_.error(q.loc, why);
      return why;
    } catch (const meta::Deferred &d) {
      diags_.error(q.loc, "the constraint '" + text + "' needs the type '" +
                              d.type + "'");
    }
    return "its constraint '" + text + "' cannot be checked";
  }

  // Records every concept and checks its form, then checks that each
  // generic function's constraints name concepts with the right number of
  // type arguments.
  void collectConcepts(const Node &program) {
    // Reported in source order once everything is checked.
    std::vector<std::pair<syntax::SourceLoc, std::string>> errors;
    auto error = [&](syntax::SourceLoc at, std::string message) {
      errors.emplace_back(at, std::move(message));
    };
    std::vector<const syntax::NodePtr *> items;
    if (functionConcept_)
      for (const syntax::NodePtr &item : functionConcept_->kids)
        items.push_back(&item);
    for (const syntax::NodePtr &item : program.kids) items.push_back(&item);
    for (const syntax::NodePtr *itemPtr : items) {
      const syntax::NodePtr &item = *itemPtr;
      if (!syntax::isConceptItem(*item)) continue;
      const std::string &name = item->text;
      if (overloads_.count(name) || types_.named(name) ||
          types_.generic(name) || concepts_.count(name)) {
        error(item->loc, "'" + name + "' is already defined");
        continue;
      }
      bool ok = true;
      for (const syntax::NodePtr &p : item->kids[0]->kids)
        if (!sema::isTypeParam(*p)) {
          error(p->loc, "a concept's parameters are types, as in "
                               "'(t : type)'");
          ok = false;
        }
      const Node &body = *item->kids[3];
      if (body.kind != NodeKind::Sig) {
        error(body.loc, "a concept's body must be a 'sig ... end' "
                               "for now");
        continue;
      }
      for (const syntax::NodePtr &r : body.kids) {
        if (r->kind == NodeKind::SigVal) {
          const Node &annot = *r->kids[0];
          // A requirement that is not an arrow is a constant, as a
          // monoid's `let empty : t`: met by a top-level `let` of that
          // type, a function of no parameters (ADR 0106, section 4).
          if (annot.kids[1]->kind != NodeKind::ArrowType) {
          } else if (!r->kids[2]->kids.empty()) {
            for (const Node *d = annot.kids[1].get();
                 d->kind == NodeKind::ArrowType; d = d->kids[1].get())
              if (d->kids[0]->text.empty()) {
                error(r->loc, "the requirement '" + r->text +
                                         "' has a contract, so it must name "
                                         "its parameters, as in '(a : t) -> "
                                         "bool'");
                ok = false;
                break;
              }
          }
        } else if (r->kind == NodeKind::SigInclude) {
          // Checked once every concept is known.
        } else if (r->kind == NodeKind::SigLemma) {
        } else {
          error(r->loc, "a concept may hold functions, laws and "
                               "'include' for now; type requirements are not "
                               "supported yet");
          ok = false;
        }
      }
      if (ok) concepts_[name] = item.get();
    }
    for (auto &[name, item] : concepts_)
      for (const syntax::NodePtr &r : item->kids[3]->kids)
        if (r->kind == NodeKind::SigInclude)
          checkConceptUse(r->text, r->kids.size(), r->loc, errors);
    // Adapters: `let adapter name : C u8 = struct ... end`.
    for (const syntax::NodePtr &item : program.kids) {
      if (item->kind != NodeKind::Adapter) continue;
      const std::string &name = item->text;
      const Node &target = *item->kids[0];
      std::string cname;
      std::vector<const Node *> argNodes;
      if (target.kind == NodeKind::TypeApp) {
        cname = target.kids[0]->text;
        for (size_t i = 1; i < target.kids.size(); ++i)
          argNodes.push_back(target.kids[i].get());
      } else if (target.kind == NodeKind::TypeName) {
        cname = target.text;
      }
      if (overloads_.count(name) || concepts_.count(name) ||
          adapters_.count(name) || types_.named(name)) {
        error(item->loc, "'" + name + "' is already defined");
        continue;
      }
      size_t before = errors.size();
      checkConceptUse(cname, argNodes.size(), target.loc, errors);
      if (errors.size() != before) continue;
      AdapterInfo a;
      a.name = name;
      std::vector<Type> args;
      bool ok = true;
      for (const Node *n : argNodes) {
        Type t = types_.resolve(*n);
        ok = ok && t;
        args.push_back(t);
      }
      if (!ok) continue;
      a.key = cname + "<" + spellTypes(args) + ">";
      a.spelled = cname;
      for (Type t : args) a.spelled += " " + typeName(t);
      for (auto &[symbol, sig] : sigs_) {
        if (sig.adapter != name) continue;
        if (sig.isGeneric()) {
          error(sig.item->loc, "an adapter's functions are not generic for "
                               "now");
          ok = false;
        }
        a.fns[sig.source()].push_back(symbol);
      }
      if (ok) adapters_[name] = std::move(a);
    }
    for (auto &[symbol, sig] : sigs_) {
      if (!sig.isGeneric()) continue;
      for (const syntax::NodePtr &p : sig.item->kids[0]->kids) {
        const Node *pred = wherePredicate(*p);
        if (!pred) continue;
        std::vector<const Node *> cs, preds;
        if (!constraintsOf(*pred, cs, &preds)) {
          error(pred->loc, "a 'where' on a type parameter names "
                                  "concepts, as in 'where Ord t' or "
                                  "'where Eq t && Hash t', or states a "
                                  "predicate, as in 'where size_of t <= 8'");
          continue;
        }
        // A metaprogram a constraint uses must terminate (ADR 0035).
        for (const Node *q : preds) {
          std::vector<const Node *> metas;
          metaNamesIn(*q, metas);
          for (const Node *m : metas)
            reportNotTotal(m->text, m->loc, "a constraint");
        }
        // A concept is met or not, and only '&&' joins it to the rest.
        for (const Node *q : preds)
          if (const Node *c = conceptIn(*q))
            error(c->loc, "the concept '" + c->text + "' can only be "
                                 "joined to other constraints by '&&'");
        for (const Node *c : cs) {
          checkConceptUse(c->kids[0]->text, c->kids.size() - 1, c->loc, errors);
          for (size_t i = 1; i < c->kids.size(); ++i)
            if (c->kids[i]->kind != NodeKind::Name)
              error(c->kids[i]->loc,
                           "a concept's argument must be a type's name for "
                           "now");
        }
      }
    }
    std::stable_sort(errors.begin(), errors.end(), [](auto &a, auto &b) {
      return std::make_pair(a.first.line, a.first.column) <
             std::make_pair(b.first.line, b.first.column);
    });
    for (auto &[at, message] : errors) diags_.error(at, message);
  }

  void checkConceptUse(
      const std::string &name, size_t given, syntax::SourceLoc at,
      std::vector<std::pair<syntax::SourceLoc, std::string>> &errors) {
    auto error = [&](syntax::SourceLoc l, std::string message) {
      errors.emplace_back(l, std::move(message));
    };
    auto it = concepts_.find(name);
    if (it == concepts_.end()) {
      error(at, "'" + name + "' is not a concept");
      return;
    }
    size_t want = 0;
    for (const syntax::NodePtr &p : it->second->kids[0]->kids)
      if (sema::isTypeParam(*p)) ++want;
    if (want != given)
      error(at, "'" + name + "' takes " +
                           plural(want, "type argument") + ", given " +
                           std::to_string(given));
  }

  // The `where` of a type parameter, `(t : type where Ord t)`, or null.
  static const Node *wherePredicate(const Node &param) {
    if (!sema::isTypeParam(param)) return nullptr;
    const Node &annot = *param.kids[0];
    return annot.kids.size() > 2 && annot.kids[2]->kind != NodeKind::None
               ? annot.kids[2].get()
               : nullptr;
  }

  // The constraints of a `where`, joined by `&&` (which expands to
  // `and`): concepts, `C t`, go to `out`, and predicates over types, such
  // as `size_of t <= 8` (ADR 0035), to `preds`. False for anything else.
  bool constraintsOf(const Node &pred, std::vector<const Node *> &out,
                     std::vector<const Node *> *preds = nullptr) {
    if (isPredicate(pred)) {
      if (preds) preds->push_back(&pred);
      return true;
    }
    if (pred.kind != NodeKind::Apply || pred.kids.empty() ||
        pred.kids[0]->kind != NodeKind::Name)
      return false;
    if (pred.kids[0]->text == "and" && pred.kids.size() == 3)
      return constraintsOf(*pred.kids[1], out, preds) &&
             constraintsOf(*pred.kids[2], out, preds);
    out.push_back(&pred);
    return true;
  }

  // A name of a concept inside `n`, or null.
  const Node *conceptIn(const Node &root) const {
    return firstNode(root, [&](const Node &n) {
      return n.kind == NodeKind::Name && concepts_.count(n.text);
    });
  }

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

  // Whether a conjunct of a `where` is a predicate over types rather than
  // a concept: a comparison or a connective other than `&&`, a bool, or a
  // call of a type-level metaprogram that returns a bool.
  bool isPredicate(const Node &n) const {
    if (n.kind == NodeKind::BoolLit) return true;
    if (n.kind != NodeKind::Apply || n.kids.empty() ||
        n.kids[0]->kind != NodeKind::Name)
      return false;
    static const std::set<std::string> ops = {
        "eq", "ne", "lt", "gt", "le", "ge", "or", "implies", "iff",
    };
    const std::string &head = n.kids[0]->text;
    return ops.count(head) || typePredicates_.count(head);
  }

  static std::string spellTypes(const std::vector<Type> &ts) {
    std::string out;
    for (size_t i = 0; i < ts.size(); ++i)
      out += (i ? ", " : "") + sema::typeName(ts[i]);
    return out;
  }

  // Why the type arguments `bound` do not meet the constraints of
  // `generic`, or nothing when they do (the use check).
  std::optional<std::string> constraintsUnmet(
      const sema::FuncSig &generic, const std::map<std::string, Type> &bound,
      const std::map<std::string, std::string> &named = {},
      Choice *choice = nullptr) {
    for (auto &[cname, adapter] : named) {
      bool constrains = false;
      for (const syntax::NodePtr &p : generic.item->kids[0]->kids)
        if (const Node *pred = wherePredicate(*p)) {
          std::vector<const Node *> cs;
          constraintsOf(*pred, cs);
          for (const Node *c : cs) constrains |= c->kids[0]->text == cname;
        }
      if (!constrains)
        return "'" + generic.name + "' has no constraint '" + cname +
               "' for '" + adapter + "' to adapt";
    }
    for (const syntax::NodePtr &p : generic.item->kids[0]->kids) {
      const Node *pred = wherePredicate(*p);
      if (!pred) continue;
      std::vector<const Node *> cs, preds;
      constraintsOf(*pred, cs, &preds);
      for (const Node *q : preds)
        if (std::optional<std::string> why = predicateUnmet(*q, bound))
          return why;
      for (const Node *c : cs) {
        std::vector<Type> args;
        for (size_t i = 1; i < c->kids.size(); ++i) {
          auto t = bound.find(c->kids[i]->text);
          Type ty;
          if (t != bound.end()) {
            ty = t->second;
          } else {
            Node asType;
            asType.kind = NodeKind::TypeName;
            asType.text = c->kids[i]->text;
            asType.loc = c->kids[i]->loc;
            ty = types_.resolve(asType);
          }
          if (!ty) return "a type in its constraints cannot be formed";
          args.push_back(ty);
        }
        const std::string &cname = c->kids[0]->text;
        if (std::optional<std::string> why =
                meetOrAdapt(generic, cname, args, named, choice))
          return why;
      }
    }
    return std::nullopt;
  }

  // Meets `cname` for `args` directly, or through an adapter: the one the
  // call names, the one the function being generated chose, or else the
  // only adapter for them in scope (ADR 0034, "Adapters"). Records the
  // adapter in `choice`. The reason when neither works.
  std::optional<std::string> meetOrAdapt(
      const sema::FuncSig &generic, const std::string &cname,
      const std::vector<Type> &args,
      const std::map<std::string, std::string> &named, Choice *choice) {
    std::string key = cname + "<" + spellTypes(args) + ">";
    std::string types = spellTypes(args);
    std::string meet = types + (args.size() > 1 ? " do" : " does") +
                       " not meet " + cname;
    std::string chosen;
    if (auto n = named.find(cname); n != named.end()) {
      auto a = adapters_.find(n->second);
      if (a == adapters_.end()) return "'" + n->second + "' is not an adapter";
      if (a->second.key != key)
        return "'" + n->second + "' adapts " + a->second.spelled + ", not " +
               cname + " " + types;
      chosen = n->second;
    } else if (auto f = adapterFor_.find(key); f != adapterFor_.end()) {
      chosen = f->second;
    } else {
      std::optional<std::string> why = unmet(cname, args);
      if (!why) return std::nullopt;
      std::vector<std::string> found;
      for (auto &[name, a] : adapters_)
        if (a.key == key) found.push_back(name);
      if (found.empty()) return meet + ": " + *why;
      if (found.size() > 1)
        return types + " meets " + cname + " through both '" + found[0] +
               "' and '" + found[1] + "'; name one, as in '" + generic.name +
               "<" + cname + " = " + found[0] + ">'";
      chosen = found[0];
    }
    const AdapterInfo &a = adapters_.at(chosen);
    if (std::optional<std::string> why = unmet(cname, args, &a))
      return meet + " through '" + chosen + "': " + *why;
    if (choice) {
      choice->adapterFor[key] = chosen;
      for (auto &[name, symbols] : a.fns)
        for (const std::string &sym : symbols)
          if (!llvm::is_contained(choice->adapted[name], sym))
            choice->adapted[name].push_back(sym);
    }
    return std::nullopt;
  }

  // Why `args` do not meet the concept `cname`, or nothing when they do. Decided
  // once per concept and arguments; laws and requirement contracts become
  // lemmas, proved for those arguments.
  std::optional<std::string> unmet(const std::string &cname,
                                   const std::vector<Type> &args,
                                   const AdapterInfo *via = nullptr) {
    std::string key = cname + "<" + spellTypes(args) + ">";
    if (via) key += " by " + via->name;
    for (Type t : args)
      if (archetypes_.count(t)) {
        if (promised_.count(key)) return std::nullopt;
        return "it is not promised by " + constraintsText(t);
      }
    // A generic that meets a requirement only if its own arguments already
    // meet the concept would be circular (genericMeeting).
    if (deciding_.count(key) && meetingGeneric_)
      return "it would meet it only through itself";
    if (auto it = met_.find(key); it != met_.end()) return it->second;
    // An `include` that comes back to this concept adds nothing new.
    met_[key] = std::nullopt;
    deciding_.insert(key);
    const Node &item = *concepts_.at(cname);
    // An imported concept's requirements are met by functions of its
    // module too, as `Pia.Core.Order.less` meets Ord's `less` (ADR 0039).
    AdlScope adl(adlModule_, fromModule(item));
    // The modules of the records it is checked at, whose functions meet
    // its requirements by their own names (overloadSet).
    std::vector<std::string> outerModules =
        std::exchange(argModules_, recordModules(args));
    std::map<std::string, Type> scope;
    size_t i = 0;
    for (const syntax::NodePtr &p : item.kids[0]->kids)
      if (sema::isTypeParam(*p) && i < args.size()) scope[p->text] = args[i++];
    std::vector<std::map<std::string, Type>> saved =
        types_.replaceTypeScopes({scope});
    size_t queued = queuedLog_.size(), matched = matchedLog_.size();
    std::string outer = std::exchange(requirer_, "the concept '" + cname + "'");
    std::optional<std::string> why = requirementsUnmet(item, key, scope, via);
    requirer_ = std::move(outer);
    argModules_ = std::move(outerModules);
    types_.replaceTypeScopes(std::move(saved));
    deciding_.erase(key);
    met_[key] = why;
    if (!why && !via) certify(fromModule(item), args, queued, matched);
    // What the use check queued, its laws and requirement contracts at
    // `args`, is what a generic's proof that took them as axioms rests on
    // at these types (trustItems). An included concept's own keep its name.
    if (!why)
      for (size_t i = queued; i < queuedLog_.size(); ++i)
        useChecks_.emplace(queuedLog_[i], key);
    return why;
  }

  // An imported concept met at types of its own module, or built-in ones,
  // by functions of that module alone was checked there: a module proves
  // every such instance its interfaces allow (checkModule). So the laws and
  // requirement contracts queued for it are its module's proofs, which
  // this program does not repeat (ADR 0039, step 6).
  void certify(const std::string &from, const std::vector<Type> &args,
               size_t queued, size_t matched) {
    if (from.empty()) return;
    for (Type t : args) {
      if (mlir::isa<ArrayType, SliceType>(t)) return;
      if (auto rec = mlir::dyn_cast<RecordType>(t))
        if (!llvm::StringRef(rec.getName()).starts_with(from + ".")) return;
    }
    for (size_t i = matched; i < matchedLog_.size(); ++i) {
      const sema::FuncSig &sig = sigs_.at(matchedLog_[i]);
      if (!sig.item || fromModule(*sig.item) != from) return;
    }
    for (size_t i = queued; i < queuedLog_.size(); ++i)
      certified_[queuedLog_[i]] = from;
  }

  // Proves, in a module, each instance of the concepts its interfaces list
  // that its exported functions meet at its own types or built-in ones, so
  // importers can rely on it (certify). A type that does not meet a
  // concept is no error, and leaves nothing to prove.
  void proveExportedConcepts(const std::vector<std::string> &concepts) {
    llvm::SetVector<Type> types;
    auto candidate = [&](Type t) {
      if (!t || mlir::isa<ArrayType, SliceType>(t)) return;
      if (auto rec = mlir::dyn_cast<RecordType>(t)) {
        llvm::StringRef name = rec.getName();
        if (name.contains('<') || name.contains('.')) return;
      }
      types.insert(t);
    };
    for (const auto &[symbol, path] : exports_) {
      const sema::FuncSig &sig = sigs_.at(symbol);
      for (const sema::Param &p : sig.params) candidate(p.type);
      candidate(sig.result);
    }
    for (const std::string &cname : concepts) {
      auto c = concepts_.find(cname);
      if (c == concepts_.end()) continue;
      size_t params = 0;
      for (const syntax::NodePtr &p : c->second->kids[0]->kids)
        params += sema::isTypeParam(*p);
      if (params != 1) continue;
      for (Type t : types) {
        size_t queued = queuedLog_.size();
        std::vector<std::string> before(pendingInstances_.begin(),
                                        pendingInstances_.end());
        if (!unmet(cname, {t})) continue;
        // Unmet: what it queued for the requirements it did meet goes.
        for (size_t i = queued; i < queuedLog_.size(); ++i)
          sigs_.erase(queuedLog_[i]);
        pendingInstances_.assign(before.begin(), before.end());
        queuedLog_.resize(queued);
      }
    }
  }

  std::optional<std::string> requirementsUnmet(
      const Node &item, const std::string &key,
      const std::map<std::string, Type> &scope, const AdapterInfo *via) {
    size_t matched = matchedLog_.size();
    for (const syntax::NodePtr &r : item.kids[3]->kids) {
      if (r->kind == NodeKind::SigInclude) {
        std::vector<Type> args;
        for (const syntax::NodePtr &a : r->kids) {
          Type t = types_.resolve(*a);
          if (!t) return "a type it includes cannot be formed";
          args.push_back(t);
        }
        if (std::optional<std::string> why = unmet(r->text, args, via))
          return *why + " (from 'include " + r->text + "')";
      } else if (r->kind == NodeKind::SigVal) {
        if (std::optional<std::string> why =
                sigValUnmet(*r, key, scope, via, nullptr))
          return why;
      } else if (r->kind == NodeKind::SigLemma) {
        NodePtr contracts = syntax::clone(*r->kids[1]);
        // A law holds of a box over a concept when it is full, as the
        // requirements do (queueContractLemma).
        for (const syntax::NodePtr &p : r->kids[0]->kids) {
          if (p->kids.empty() || p->kids[0]->kind != NodeKind::Annot ||
              p->kids[0]->kids[1]->kind != NodeKind::TypeName)
            continue;
          auto t = scope.find(p->kids[0]->kids[1]->text);
          auto rt = t == scope.end() ? RecordType()
                                     : mlir::dyn_cast<RecordType>(t->second);
          if (!rt || !isConceptBox(rt.getName().str()))
            continue;
          Node *req =
              contracts->add(syntax::makeNode(NodeKind::Requires, r->loc));
          Node *full = req->add(syntax::makeNode(NodeKind::Apply, r->loc));
          full->add(syntax::makeNode(NodeKind::Name, r->loc, "full"));
          full->add(syntax::makeNode(NodeKind::Name, r->loc, p->text));
        }
        // A law that fails is the instance's fault, not the concept's, so
        // it is reported at the first function that met a requirement, in
        // this program, and named, since an imported concept's law has no
        // line here (ADR 0106, section 3).
        syntax::SourceLoc at = r->loc;
        NodePtr params = syntax::clone(*r->kids[0]);
        if (matchedLog_.size() > matched) {
          const sema::FuncSig &by = sigs_.at(matchedLog_[matched]);
          if (by.item && fromModule(*by.item).empty()) {
            at = by.item->loc;
            relocateTree(*params, at);
            relocateTree(*contracts, at);
          }
        }
        std::string symbol = key + "." + r->text;
        lawClaims_[symbol] = "the law '" + r->text + "' of " + key + " holds";
        queueLemma(symbol, std::move(params), std::move(contracts),
                   syntax::makeNode(NodeKind::Unit, at), scope, at, via);
      }
    }
    return std::nullopt;
  }

  // Why no function meets the requirement `r`, a `let name : type`
  // contracts item of a concept or an interface, or nothing when one does:
  // a function with that name, exactly that type and modifiers, and a
  // contract at least as strong, which is queued as a lemma. `matched`, if
  // given, gets the function's symbol.
  std::optional<std::string> sigValUnmet(
      const Node &req, const std::string &key,
      const std::map<std::string, Type> &scope, const AdapterInfo *via,
      std::string *matched, bool strict = false) {
    const Node *r = &req;
    std::vector<std::string> names, mods;
    std::vector<Type> ptypes;
    // `(r : range) -> (xs : [t; r])`, as a definition's parameters
    // (ADR 0086).
    std::set<std::string> ranges;
    for (const Node *a = r->kids[0]->kids[1].get();
         a->kind == NodeKind::ArrowType; a = a->kids[1].get()) {
      const Node &d = *a->kids[0];
      if (d.kids[1]->kind == NodeKind::TypeName && d.kids[1]->text == "range")
        ranges.insert(d.text);
    }
    types_.setRangeParams(ranges);
    struct ClearRanges {
      sema::TypeResolver &types;
      ~ClearRanges() { types.setRangeParams({}); }
    } clearRanges{types_};
    const Node *cur = r->kids[0]->kids[1].get();
    for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get()) {
      const Node &d = *cur->kids[0];
      // `() -> t` takes nothing, as `let f () : t` does: a definition's
      // `()` is no parameter of its signature (#1109).
      if (d.text.empty() && d.kids[1]->kind == NodeKind::UnitType &&
          d.kids[0]->text.empty() &&
          cur->kids[1]->kind != NodeKind::ArrowType && names.empty())
        continue;
      names.push_back(d.text);
      mods.push_back(d.kids[0]->text);
      Type t = types_.resolve(*d.kids[1]);
      if (!t) return "the type of '" + r->text + "' cannot be formed";
      ptypes.push_back(t);
    }
    Type result = types_.resolve(*cur);
    if (!result) return "the type of '" + r->text + "' cannot be formed";
    std::string spelled = r->text + " : ";
    for (Type t : ptypes) spelled += typeName(t) + " -> ";
    spelled += typeName(result);
    const sema::FuncSig *found = nullptr;
    // An adapter's own functions come first.
    std::vector<sema::FuncSig *> cands;
    if (via)
      if (auto f = via->fns.find(r->text); f != via->fns.end())
        for (const std::string &sym : f->second)
          cands.push_back(&sigs_.at(sym));
    for (sema::FuncSig *cand : overloadSet(r->text)) cands.push_back(cand);
    for (sema::FuncSig *cand : cands) {
      if (found) break;
      if (cand->isGeneric() || cand->params.size() != ptypes.size() ||
          cand->result != result)
        continue;
      bool same = true;
      for (size_t i = 0; i < ptypes.size(); ++i)
        same = same && cand->params[i].type == ptypes[i] &&
               cand->params[i].modifiers == mods[i];
      if (same) found = cand;
    }
    // A generic function meets it at the type arguments its parameters
    // deduce, as a generic `alloc` over `bump t` meets `Allocator (bump
    // u16) u16` at t = u16.
    for (sema::FuncSig *cand : cands) {
      if (found)
        break;
      if (!cand->isGeneric())
        continue;
      found = genericMeeting(*cand, ptypes, mods, result);
    }
    if (!found) return "no function '" + spelled + "'";
    if (matched) *matched = found->name;
    matchedLog_.push_back(found->name);
    // An interface is all its importers will see (ADR 0039), so a
    // function's own `requires` must follow from the interface's even when
    // the interface states none.
    bool ownRequires = false;
    for (const syntax::NodePtr &c : found->item->kids[2]->kids)
      ownRequires = ownRequires || c->kind == NodeKind::Requires;
    // A collective that took the interface's contract meets it as stated,
    // and the lemma, a call of it outside a spread, could not be formed
    // (ADR 0086).
    if (found->item->kids[2]->flags == "inherited" &&
        collectiveAttrOf(found->item))
      return std::nullopt;
    if (!r->kids[2]->kids.empty() || (strict && ownRequires))
      queueContractLemma(*r, key, names, *found, scope, via);
    return std::nullopt;
  }

  // The instance of `generic` with exactly the parameter types `ptypes`,
  // modifiers `mods` and result `result`, deduced from them, or null.
  sema::FuncSig *genericMeeting(const sema::FuncSig &generic,
                                const std::vector<Type> &ptypes,
                                const std::vector<std::string> &mods,
                                Type result) {
    std::vector<const Node *> written = valueParamsOf(generic);
    if (written.size() != ptypes.size())
      return nullptr;
    std::map<std::string, Type> bound;
    for (size_t i = 0; i < written.size(); ++i) {
      const Node &p = *written[i];
      if (p.kids.empty() || p.kids[0]->kind != NodeKind::Annot ||
          !types_.unify(*p.kids[0], ptypes[i], generic.typeParams, bound))
        return nullptr;
    }
    if (const Node *ret = retAnnotOf(generic))
      if (!types_.unify(*ret, result, generic.typeParams, bound))
        return nullptr;
    for (const std::string &t : generic.typeParams)
      if (!bound.count(t))
        return nullptr;
    bool outer = std::exchange(meetingGeneric_, true);
    bool unmetHere = constraintsUnmet(generic, bound).has_value();
    meetingGeneric_ = outer;
    if (unmetHere)
      return nullptr;
    sema::FuncSig *inst = genericInstance(generic, bound);
    if (!inst || inst->result != result)
      return nullptr;
    for (size_t i = 0; i < ptypes.size(); ++i)
      if (inst->params[i].type != ptypes[i] ||
          inst->params[i].modifiers != mods[i])
        return nullptr;
    return inst;
  }

  // A requirement's contract is honoured by the function that meets it
  // when the requirement's precondition implies the function's, and the
  // function's postcondition implies the requirement's. Both are proved by
  // a lemma over the function's parameters: it asserts the function's
  // preconditions under the requirement's, and ensures the requirement's
  // postcondition of a call.
  void queueContractLemma(const Node &req, const std::string &key,
                          const std::vector<std::string> &names,
                          const sema::FuncSig &found,
                          const std::map<std::string, Type> &scope,
                          const AdapterInfo *via) {
    // A cost bound is honoured when a call of the function, under the
    // requirement's precondition, spends within it: the call adds the
    // function's own bound, so this is ADR 0062's refinement goal. Only
    // code has a cost, so the proof is a function, not a lemma.
    bool costs = req.kids.size() > 2 &&
                 req.kids[2]->kind == NodeKind::Contracts &&
                 llvm::any_of(req.kids[2]->kids, [](const NodePtr &c) {
                   return c->kind == NodeKind::Costs;
                 });
    if (writesParam(*req.kids[0]->kids[1]) || costs) {
      queueContractCall(req, key, names, found, scope, via);
      return;
    }
    syntax::SourceLoc at = req.loc;
    std::map<std::string, std::string> rename;
    auto params = syntax::makeNode(NodeKind::Params, at);
    auto call = syntax::makeNode(NodeKind::Apply, at);
    call->add(syntax::makeNode(NodeKind::Name, at, req.text));
    const Node *cur = req.kids[0]->kids[1].get();
    for (size_t i = 0; i < names.size(); ++i, cur = cur->kids[1].get()) {
      const std::string &mine = found.params[i].name;
      rename[names[i]] = mine;
      Node *p = params->add(syntax::makeNode(NodeKind::Param, at, mine));
      p->flags = cur->kids[0]->flags;  // its regions (ADR 0042)
      Node *annot = p->add(syntax::makeNode(NodeKind::Annot, at));
      annot->add(syntax::makeNode(NodeKind::Modifiers, at));
      annot->add(syntax::clone(*cur->kids[0]->kids[1]));
      annot->add(syntax::makeNode(NodeKind::None, at));
      call->add(syntax::makeNode(NodeKind::Name, at, mine));
    }
    auto contracts = syntax::makeNode(NodeKind::Contracts, at);
    for (const syntax::NodePtr &c : req.kids[2]->kids) {
      NodePtr copy = syntax::clone(*c);
      renameNames(*copy, rename, c->kind == NodeKind::Ensures ? call.get()
                                                              : nullptr);
      contracts->add(std::move(copy));
    }
    // A box over a concept meets it when full: a call of generic code
    // passes only full boxes (fullForGeneric).
    for (size_t i = 0; i < names.size(); ++i)
      if (auto rt = mlir::dyn_cast<RecordType>(found.params[i].type);
          rt && isConceptBox(rt.getName().str())) {
        Node *r = contracts->add(syntax::makeNode(NodeKind::Requires, at));
        Node *full = r->add(syntax::makeNode(NodeKind::Apply, at));
        full->add(syntax::makeNode(NodeKind::Name, at, "full"));
        full->add(syntax::makeNode(NodeKind::Name, at, found.params[i].name));
      }
    // The body asserts the function's own preconditions, in its own names.
    // A lemma's postcondition names no `result`, so the body ends with a
    // call of it, which assumes what the lemma proved (#305).
    NodePtr body = hasFlag(*found.item, "lemma")
                       ? syntax::clone(*call)
                       : syntax::makeNode(NodeKind::Unit, at);
    const Node &own = *found.item->kids[2];
    for (size_t i = own.kids.size(); i-- > 0;) {
      if (own.kids[i]->kind != NodeKind::Requires) continue;
      auto seq = syntax::makeNode(NodeKind::Sequence, at);
      Node *a = seq->add(syntax::makeNode(NodeKind::Assert, own.kids[i]->loc));
      a->add(syntax::clone(*own.kids[i]->kids[0]));
      seq->add(std::move(body));
      body = std::move(seq);
    }
    // Each overload of a name meets its own requirement, so its lemma is
    // named after the overload's symbol, as `eq(u8, u8)`: a lemma whose
    // symbol is already queued is not queued again.
    std::string what = overloadSet(req.text).size() > 1 ? found.name : req.text;
    std::string symbol = key + "." + what + ".contract";
    // Its assertions say whose precondition they check, and what gives it.
    if (!requirer_.empty())
      assertClaims_.emplace(symbol, requirer_ + " gives the precondition of '" +
                                        req.text + "'");
    queueLemma(symbol, std::move(params), std::move(contracts), std::move(body),
               scope, at, via);
  }

  // A function that writes its parameters honours a requirement's contract
  // when a call of it, under the requirement's precondition, meets the
  // requirement's postcondition, which may name the parameters after the
  // call and, with `old`, before it. A lemma cannot say that, so the proof
  // is a function with the requirement's contract and the parameters'
  // modifiers, whose body is the call. Nothing calls it.
  void queueContractCall(const Node &req, const std::string &key,
                         const std::vector<std::string> &names,
                         const sema::FuncSig &found,
                         const std::map<std::string, Type> &scope,
                         const AdapterInfo *via) {
    syntax::SourceLoc at = req.loc;
    std::string what = overloadSet(req.text).size() > 1 ? found.name : req.text;
    std::string symbol = key + "." + what + ".contract";
    if (sigs_.count(symbol)) return;
    std::map<std::string, std::string> rename;
    auto params = syntax::makeNode(NodeKind::Params, at);
    auto call = syntax::makeNode(NodeKind::Apply, at);
    call->add(syntax::makeNode(NodeKind::Name, at, req.text));
    const Node *cur = req.kids[0]->kids[1].get();
    for (size_t i = 0; i < names.size(); ++i, cur = cur->kids[1].get()) {
      const std::string &mine = found.params[i].name;
      rename[names[i]] = mine;
      Node *p = params->add(syntax::makeNode(NodeKind::Param, at, mine));
      p->flags = cur->kids[0]->flags;  // its regions (ADR 0042)
      Node *annot = p->add(syntax::makeNode(NodeKind::Annot, at));
      annot->add(syntax::clone(*cur->kids[0]->kids[0]));
      annot->add(syntax::clone(*cur->kids[0]->kids[1]));
      annot->add(syntax::makeNode(NodeKind::None, at));
      call->add(syntax::makeNode(NodeKind::Name, at, mine));
    }
    auto contracts = syntax::makeNode(NodeKind::Contracts, at);
    for (const syntax::NodePtr &c : req.kids[2]->kids) {
      NodePtr copy = syntax::clone(*c);
      renameNames(*copy, rename, nullptr);
      contracts->add(std::move(copy));
    }
    auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
    if (!adlModule_.empty()) item->flags = "from:" + adlModule_;
    item->add(std::move(params));
    Node *ret = item->add(syntax::makeNode(NodeKind::RetAnnot, at));
    if (const Node *l = sema::findLender(*cur); l && l->flags == "region")
      ret->flags = "regions:" + l->text;
    // A result whose type mentions a region, as `result (lease u8 r) oom`
    // does, borrows from it as the function's own result does.
    else if (found.item && found.item->kids.size() > 1 &&
             found.item->kids[1]->kind == NodeKind::RetAnnot)
      ret->flags = found.item->kids[1]->flags;
    Node *annot = ret->add(syntax::makeNode(NodeKind::Annot, at));
    annot->add(syntax::makeNode(NodeKind::Modifiers, at));
    annot->add(syntax::clone(*cur));
    annot->add(syntax::makeNode(NodeKind::None, at));
    ret->add(syntax::makeNode(NodeKind::Attrs, at));
    item->add(std::move(contracts));
    item->add(std::move(call));
    sema::FuncSig sig;
    sig.name = symbol;
    sig.item = item.get();
    sig.typeArgs = scope;
    for (auto &[name, type] : scope) sig.typeParams.push_back(name);
    if (via) sig.adapted = via->fns;
    synthesized_.push_back(std::move(item));
    if (!sema::resolveSignature(sig, types_, diags_)) return;
    sigs_.emplace(symbol, std::move(sig));
    pendingInstances_.push_back(symbol);
    queuedLog_.push_back(symbol);
  }

  // Renames free names in a contract; `result` becomes `call` when given.
  static void renameNames(Node &root,
                          const std::map<std::string, std::string> &to,
                          const Node *call) {
    // The copies of `call`, which the walk leaves as they are.
    std::set<const Node *> copies;
    syntax::preorder(root, [&](Node &n) {
      if (copies.count(&n))
        return false;
      for (syntax::NodePtr &k : n.kids) {
        if (k->kind == NodeKind::Name && call && k->text == "result") {
          k = syntax::clone(*call);
          copies.insert(k.get());
          continue;
        }
        // A capture list names locals too, `[f, g]` (ADR 0044).
        if (k->kind == NodeKind::Name || k->kind == NodeKind::Capture)
          if (auto it = to.find(k->text); it != to.end())
            k->text = it->second;
      }
      return true;
    });
  }

  // Makes a lemma for a concept's arguments and queues it to be generated
  // and proved like any other function.
  void queueLemma(const std::string &symbol, NodePtr params, NodePtr contracts,
                  NodePtr body, const std::map<std::string, Type> &scope,
                  syntax::SourceLoc at, const AdapterInfo *via) {
    if (sigs_.count(symbol)) return;
    auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
    item->flags = "lemma";
    if (!adlModule_.empty()) item->flags += " from:" + adlModule_;
    item->add(std::move(params));
    Node *ret = item->add(syntax::makeNode(NodeKind::RetAnnot, at));
    Node *annot = ret->add(syntax::makeNode(NodeKind::Annot, at));
    annot->add(syntax::makeNode(NodeKind::Modifiers, at));
    annot->add(syntax::makeNode(NodeKind::TypeName, at, "unit"));
    annot->add(syntax::makeNode(NodeKind::None, at));
    ret->add(syntax::makeNode(NodeKind::Attrs, at));
    item->add(std::move(contracts));
    item->add(std::move(body));
    sema::FuncSig sig;
    sig.name = symbol;
    sig.item = item.get();
    sig.typeArgs = scope;
    for (auto &[name, type] : scope) sig.typeParams.push_back(name);
    // A law of a concept met through an adapter is about its functions.
    if (via) sig.adapted = via->fns;
    synthesized_.push_back(std::move(item));
    if (!sema::resolveSignature(sig, types_, diags_)) return;
    sigs_.emplace(symbol, std::move(sig));
    pendingInstances_.push_back(symbol);
    queuedLog_.push_back(symbol);
  }

  // --- modules (ADR 0039) ---------------------------------------------

  // Checks the file's module header against the interfaces it claims, and
  // records what the module exports: the functions those interfaces list.
  // Everything else is private. A file with no header exports nothing but
  // its `main`.
  void checkModule(const Node &program) {
    const Node *header = nullptr;
    std::map<std::string, const Node *> interfaces;
    for (const syntax::NodePtr &item : program.kids) {
      if (item->kind == NodeKind::ModuleHeader) header = item.get();
      if (item->kind != NodeKind::Interface) continue;
      if (!interfaces.emplace(item->text, item.get()).second)
        diags_.error(item->loc,
                     "the interface '" + item->text + "' is already defined");
      checkInterfaceAttrs(*item);
    }
    // `main` is the program's entry point, and is never in an interface.
    for (const std::string &symbol : overloads_["main"])
      if (!sigs_.at(symbol).overloaded) {
        exports_[symbol] = header ? header->text : "";
        abiC_.insert(symbol);
      }
    for (const std::string &name : options_.entryPoints)
      for (const std::string &symbol : overloads_[name])
        if (!sigs_.at(symbol).overloaded) {
          exports_[symbol] = "";
          abiC_.insert(symbol);
        }
    if (!header) return;
    // The function that runs the module's init (ADR 0033), which the
    // launch of each program that imports the module calls, and its drop
    // at exit. No interface lists them: every module with an init exports
    // them.
    for (const char *name : {syntax::kModuleInitName, syntax::kModuleDropName})
      for (const std::string &symbol : overloads_[name])
        if (sigs_.at(symbol).item &&
            llvm::StringRef(sigs_.at(symbol).item->flags)
                .starts_with("module_init"))
          exports_[symbol] = header->text;
    for (const syntax::NodePtr &a : header->kids[0]->kids)
      if (a->text != "trusted" || !a->kids.empty())
        diags_.error(a->loc, "unknown module attribute '@" + a->text +
                                 "'; a module header takes only @trusted");
    // The types the module's interfaces list, abstract or not. An exported
    // signature may name only these, so importers can always form it.
    std::set<std::string> shown;
    for (const syntax::NodePtr &path : header->kids[1]->kids)
      if (auto it = interfaces.find(path->text); it != interfaces.end())
        for (const syntax::NodePtr &item : it->second->kids) {
          const Node &r = *item;
          if (r.kind == NodeKind::SigType ||
              (r.kind == NodeKind::SigVal &&
               r.kids[0]->kids[1]->kind == NodeKind::TypeKind))
            shown.insert(r.text);
        }
    std::set<std::string> claimed;
    for (const syntax::NodePtr &path : header->kids[1]->kids) {
      if (!claimed.insert(path->text).second) {
        diags_.error(path->loc, "the module '" + header->text +
                                    "' claims the interface '" + path->text +
                                    "' twice");
        continue;
      }
      auto it = interfaces.find(path->text);
      if (it == interfaces.end()) {
        diags_.error(path->loc,
                     path->text.find('.') != std::string::npos
                         ? "the interface '" + path->text +
                               "' is in another module; a module can claim "
                               "only interfaces declared in its own file "
                               "for now"
                         : "no interface '" + path->text + "' in this file");
        continue;
      }
      checkInterface(*header, *it->second, shown);
    }
    std::vector<std::string> concepts;
    for (const syntax::NodePtr &path : header->kids[1]->kids)
      if (auto it = interfaces.find(path->text); it != interfaces.end())
        for (const syntax::NodePtr &r : it->second->kids)
          if (r->kind == NodeKind::SigVal && r->flags == "meta")
            concepts.push_back(r->text);
    proveExportedConcepts(concepts);
    // An exported function's symbols come from what the interfaces list,
    // never from private overloads (#204): a name exported once is linked
    // and entered by that name, and only a name exported with several
    // overloads carries the parameter types, as `f(u8)`. An interface
    // that lists a generic overload beside it lists the name more than
    // once, and importers see them all, so each listing counts.
    std::map<std::string, unsigned> listed, inInterfaces;
    for (const auto &[symbol, path] : exports_) ++listed[sigs_.at(symbol).source()];
    for (const std::string &path : claimed)
      if (auto it = interfaces.find(path); it != interfaces.end())
        for (const syntax::NodePtr &r : it->second->kids)
          if (r->kind == NodeKind::SigVal && r->flags != "meta")
            ++inInterfaces[r->text];
    for (auto &[name, n] : listed)
      n = std::max(n, inInterfaces[name]);
    for (const auto &[symbol, path] : exports_) {
      const std::string &name = sigs_.at(symbol).source();
      linkNames_[symbol] = listed[name] == 1 ? name : symbol;
    }
  }

  // `@abi(c)` and `@within(Prefix)` are an interface's attributes.
  void checkInterfaceAttrs(const Node &iface) {
    for (const syntax::NodePtr &a : attrsOf(iface).kids) {
      if (a->text == "abi" && a->kids.size() == 1 &&
          a->kids[0]->kind == NodeKind::Name && a->kids[0]->text == "c")
        continue;
      if (a->text == "within" && a->kids.size() == 1) continue;
      diags_.error(a->loc, a->text == "abi"
                               ? "@abi takes one argument, c"
                               : "unknown interface attribute '@" + a->text +
                                     "'; an interface takes @abi(c) and "
                                     "@within(...)");
    }
  }

  // An interface's attributes, which comments do not displace.
  static const Node &attrsOf(const Node &iface) {
    for (const syntax::NodePtr &k : iface.kids)
      if (k->kind == NodeKind::Attrs) return *k;
    return *iface.kids[0];
  }

  static bool hasAbiC(const Node &iface) {
    for (const syntax::NodePtr &a : attrsOf(iface).kids)
      if (a->text == "abi") return true;
    return false;
  }

  // The module meets each item its interface lists: a function or value
  // of exactly that type, with a contract at least as strong (proved, as a
  // concept's requirement is), a type for `let t : type`, and the same
  // definition for `let t = type ...`.
  void checkInterface(const Node &header, const Node &iface,
                      const std::set<std::string> &shown) {
    const std::string key = header.text + "." + iface.text;
    std::string outer =
        std::exchange(requirer_, "the interface '" + iface.text + "'");
    struct Restore {
      std::string &to, from;
      ~Restore() { to = std::move(from); }
    } restore{requirer_, std::move(outer)};
    std::string unmet =
        "the module '" + header.text + "' does not meet '" + iface.text + "': ";
    for (const syntax::NodePtr &item : iface.kids) {
      const Node &r = *item;
      if (r.kind == NodeKind::Hole) {
        diags_.error(r.loc, "the interface '" + iface.text +
                                "' is unfinished ('...')");
        continue;
      }
      // `let theory T` (ADR 0088): the module declares T, whose members
      // are its items `T.x` once flattened.
      if (r.kind == NodeKind::SigTheory) {
        std::string prefix = r.text + ".";
        auto member = sigs_.lower_bound(prefix);
        if ((member == sigs_.end() ||
             !llvm::StringRef(member->first).starts_with(prefix)) &&
            !typeItemWithPrefix(prefix))
          diags_.error(r.loc, unmet + "no theory '" + r.text + "'");
        continue;
      }
      if (r.kind == NodeKind::SigType) {
        if (std::optional<std::string> name = privateType(*r.kids[0], shown))
          diags_.error(r.loc, "the type '" + r.text + "' is shown, but its "
                                  "definition names '" + *name + "', which "
                                  "no interface of '" + header.text +
                                  "' lists");
        const Node *own = typeItem(r.text);
        bool ownRec = own && own->flags.find("rec") != std::string::npos;
        if (!own)
          diags_.error(r.loc, unmet + "no type '" + r.text + "'");
        else if (ownRec != (r.flags == "rec"))
          diags_.error(r.loc, unmet + "the type '" + r.text + "' is " +
                                  (ownRec ? "" : "not ") +
                                  "recursive, so the interface must show it "
                                  "with " + (ownRec ? "'let rec'" : "'let'"));
        else if (!sameDefinition(*own, *r.kids[0]))
          diags_.error(r.loc, unmet + "the type '" + r.text +
                                  "' is defined differently; an interface "
                                  "that shows a type with '=' must show its "
                                  "definition exactly");
        continue;
      }
      if (r.kind != NodeKind::SigVal) continue;
      // `let meta C : concept`: the concept, exported with its definition.
      // `let meta m : item` (any other result): a metaprogram, which
      // expansion has run and removed; the expander checks it is defined.
      if (r.flags == "meta") {
        const Node &t = *r.kids[0]->kids[1];
        // Only a concept is checked here; `: type` lists a type-level
        // metaprogram, which the expander checks like any other.
        if (t.kind != NodeKind::TypeName || t.text != "concept")
          continue;
        if (!concepts_.count(r.text))
          diags_.error(r.loc, unmet + "no concept '" + r.text + "'");
        continue;
      }
      const Node &type = *r.kids[0]->kids[1];
      // `let spec f : ...`: a spec function, exported with its definition
      // so importers reason with its body; codegen erases it, so it has
      // no link symbol.
      if (r.flags == "spec") {
        if (std::optional<std::string> name = privateType(type, shown))
          diags_.error(r.loc, "'" + r.text + "' is exported, but its type "
                                  "names '" + *name + "', which no "
                                  "interface of '" + header.text + "' lists");
        const sema::FuncSig *own = nullptr;
        for (const std::string &symbol : overloads_[r.text])
          if (!own && sigs_.at(symbol).item &&
              hasFlag(*sigs_.at(symbol).item, "spec") &&
              sameSignature(r, *sigs_.at(symbol).item))
            own = &sigs_.at(symbol);
        bool found = own != nullptr;
        // A spec function over function values, such as a law (ADR 0044).
        if (auto h = hofs_.find(r.text); h != hofs_.end())
          for (const sema::FuncSig &f : h->second)
            found = found || (hasFlag(*f.item, "spec") &&
                              sameSignature(r, *f.item));
        if (!found)
          diags_.error(r.loc, unmet + "no spec function '" + r.text +
                                  "' with exactly this signature; a spec "
                                  "function is exported with its definition, "
                                  "so its interface entry repeats its "
                                  "parameters and result");
        // Importers reason with the definition, but the interface's
        // contract is a claim too, so it must follow from the definition's
        // (#591): by the lemma an ordinary function's is proved by. One
        // the definition took from the interface, or states exactly, has
        // nothing to prove.
        if (own && !r.kids[2]->kids.empty() &&
            own->item->kids[2]->flags != "inherited" &&
            !sameContract(*own->item->kids[2], *r.kids[2])) {
          std::vector<std::string> names;
          for (const Node *a = r.kids[0]->kids[1].get();
               a->kind == NodeKind::ArrowType; a = a->kids[1].get())
            names.push_back(a->kids[0]->text);
          if (names.size() == own->params.size())
            queueContractLemma(r, key, names, *own, {}, nullptr);
        }
        continue;
      }
      // A generic function is exported with its definition, which
      // importers instantiate, so the interface repeats its signature and
      // contract exactly.
      if (isGenericSig(type)) {
        if (std::optional<std::string> name = privateType(type, shown))
          diags_.error(r.loc, "'" + r.text + "' is exported, but its type "
                                  "names '" + *name + "', which no "
                                  "interface of '" + header.text + "' lists");
        bool found = false;
        for (const std::string &symbol : overloads_[r.text])
          if (!found && sigs_.at(symbol).isGeneric() &&
              sameSignature(r, *sigs_.at(symbol).item)) {
            found = true;
            if (!r.kids[2]->kids.empty())
              genericInterfaceChecks_.emplace_back(&r, key, symbol);
          }
        if (auto h = hofs_.find(r.text); h != hofs_.end())
          for (const sema::FuncSig &f : h->second)
            found = found || (f.isGeneric() && sameSignature(r, *f.item));
        if (!found)
          diags_.error(r.loc, unmet + "no generic function '" + r.text +
                                  "' with exactly this signature; a generic "
                                  "function is exported with its definition, "
                                  "so its interface entry repeats its "
                                  "parameters and result");
        continue;
      }
      if (type.kind == NodeKind::TypeKind) {
        if (!types_.named(r.text) && !typeItem(r.text))
          diags_.error(r.loc, unmet + "no type '" + r.text + "'");
        continue;
      }
      if (auto c = consts_.find(r.text); c != consts_.end()) {
        if (types_.resolve(type) != Type(c->second.type))
          diags_.error(r.loc, unmet + "'" + r.text + "' has type " +
                                  typeName(c->second.type));
        continue;
      }
      if (auto e = embeds_.find(r.text); e != embeds_.end()) {
        if (!syntax::findSigEmbedAttr(r)) {
          diags_.error(r.loc,
                       unmet + "'" + r.text +
                           "' is an @embed binding; mark it '@embed' in the "
                           "interface as 'let " +
                           r.text + " : [u8] @embed'");
          continue;
        }
        if (types_.resolve(type) != Type(e->second.type))
          diags_.error(r.loc, unmet + "'" + r.text + "' has type " +
                                  typeName(e->second.type));
        const std::string &mods = r.kids[0]->kids[0]->text;
        if (sema::hasModifier(mods, "mutable"))
          diags_.error(r.loc, unmet +
                                  "an @embed binding is always 'fixed'; remove "
                                  "'mutable'");
        if (!r.kids[2]->kids.empty())
          diags_.error(r.loc,
                       unmet + "an @embed binding cannot have contracts");
        continue;
      }
      if (syntax::findSigEmbedAttr(r)) {
        diags_.error(r.loc,
                     unmet + "'" + r.text + "' is not an @embed binding");
        continue;
      }
      if (std::optional<std::string> name = privateType(type, shown))
        diags_.error(r.loc, "'" + r.text + "' is exported, but its type "
                                "names '" + *name + "', which no interface "
                                "of '" + header.text + "' lists");
      std::string symbol;
      if (std::optional<std::string> why =
              sigValUnmet(r, key, {}, nullptr, &symbol, /*strict=*/true)) {
        diags_.error(r.loc, unmet + *why);
        continue;
      }
      // `let lemma f : ...`: proved here, and a fact to importers, who call
      // it as one: its precondition a goal, its postcondition assumed. It
      // has no code, so no link symbol (#305).
      if (r.flags == "lemma" || hasFlag(*sigs_.at(symbol).item, "lemma")) {
        if (r.flags != "lemma" || !hasFlag(*sigs_.at(symbol).item, "lemma"))
          diags_.error(
              r.loc,
              unmet + "'" + r.text + "' is " +
                  (r.flags == "lemma"
                       ? "listed as a lemma but defined as a function"
                       : "a lemma, so the interface lists it as 'let lemma'"));
        continue;
      }
      // `let n : u32 = 4096`: importers get the value from the interface,
      // so it must be the definition's.
      if (r.kids.size() > 3) {
        const Node &own = *sigs_.at(symbol).item;
        if (!own.kids[0]->kids.empty() || own.kids.size() < 4 ||
            !sameTree(*own.kids[3], *r.kids[3]))
          diags_.error(r.loc, unmet + "'" + r.text + "' is defined "
                                  "differently; an interface that shows a "
                                  "value with '=' must show its definition "
                                  "exactly");
      }
      if (sigs_.at(symbol).isGeneric() || !sigs_.at(symbol).typeArgs.empty())
        continue;
      // A function in a C interface keeps its C name.
      exports_.emplace(symbol, header.text);
      if (hasAbiC(iface)) abiC_.insert(symbol);
    }
  }

  // A generic is exported with its definition, and importers instantiate
  // the definition with its own contract, but the interface's contract
  // must still follow from it: otherwise the interface promises what the
  // module never proved (#725). The check is a generic of its own, with
  // the definition's parameters, proved once over its type parameters as
  // any generic is: a lemma whose precondition is the interface's, which
  // asserts the definition's preconditions and ensures the interface's
  // postconditions of a call; or, when the interface bounds a cost or the
  // function writes a parameter, a function with the interface's contract
  // whose body is the call (as queueContractCall makes for a monomorphic
  // function). A check that cannot be proved over its type parameters is
  // an error, since nothing would prove it at all.
  // Whether a definition's contract `def` is the interface's `req`
  // exactly. A definition's `with` reveals are how it is proved, not part
  // of its contract, and an interface cannot state them.
  static bool sameContract(const Node &def, const Node &req) {
    auto clauses = [](const Node &cs) {
      std::vector<const Node *> out;
      for (const syntax::NodePtr &c : cs.kids)
        if (c->kind != NodeKind::Reveal && c->kind != NodeKind::Comment)
          out.push_back(c.get());
      return out;
    };
    std::vector<const Node *> mine = clauses(def), theirs = clauses(req);
    return mine.size() == theirs.size() &&
           llvm::all_of(llvm::seq<size_t>(0, mine.size()), [&](size_t i) {
             return sameTree(*mine[i], *theirs[i]);
           });
  }

  void checkGenericInterface(const Node &req, const std::string &key,
                             const sema::FuncSig &generic) {
    const Node &def = *generic.item;
    syntax::SourceLoc at = req.loc;
    // The definition's own contract is what importers get with its body,
    // so an interface that states it exactly has nothing to prove; nor
    // has one whose contract the definition took (ADR 0077, #1197).
    if (def.kids[2]->flags == "inherited" ||
        sameContract(*def.kids[2], *req.kids[2]))
      return;
    auto unproved = [&](const std::string &why) {
      diags_.error(at, "the interface's contract of '" + req.text +
                           "' is not its definition's, and cannot be proved "
                           "from it over its type parameters, since " +
                           why +
                           "; state the definition's contract in the "
                           "interface exactly");
    };
    if (!generic.valueParams.empty())
      return unproved("it has a value parameter");
    std::string what =
        overloadSet(req.text).size() > 1 ? generic.name : req.text;
    std::string symbol = key + "." + what + ".contract";
    if (sigs_.count(symbol))
      return;
    auto call = syntax::makeNode(NodeKind::Apply, at);
    call->add(syntax::makeNode(NodeKind::Name, at, req.text));
    for (const syntax::NodePtr &p : def.kids[0]->kids)
      if (p->kind == NodeKind::Param && !sema::isTypeParam(*p))
        call->add(syntax::makeNode(NodeKind::Name, at, p->text));
    bool costs = llvm::any_of(req.kids[2]->kids, [](const NodePtr &c) {
      return c->kind == NodeKind::Costs;
    });
    bool lemma = !costs && !writesParam(*req.kids[0]->kids[1]);
    auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
    if (lemma)
      item->flags = "lemma";
    item->add(syntax::clone(*def.kids[0]));
    if (lemma) {
      Node *ret = item->add(syntax::makeNode(NodeKind::RetAnnot, at));
      Node *annot = ret->add(syntax::makeNode(NodeKind::Annot, at));
      annot->add(syntax::makeNode(NodeKind::Modifiers, at));
      annot->add(syntax::makeNode(NodeKind::TypeName, at, "unit"));
      annot->add(syntax::makeNode(NodeKind::None, at));
      ret->add(syntax::makeNode(NodeKind::Attrs, at));
    } else {
      item->add(syntax::clone(*def.kids[1]));
    }
    auto contracts = syntax::makeNode(NodeKind::Contracts, at);
    for (const syntax::NodePtr &c : req.kids[2]->kids) {
      NodePtr copy = syntax::clone(*c);
      renameNames(*copy, {},
                  lemma && c->kind == NodeKind::Ensures ? call.get() : nullptr);
      contracts->add(std::move(copy));
    }
    item->add(std::move(contracts));
    // A call proves the definition's preconditions where it is made; the
    // lemma, which has none, asserts them instead.
    NodePtr body =
        lemma ? syntax::makeNode(NodeKind::Unit, at) : syntax::clone(*call);
    if (lemma)
      for (size_t i = def.kids[2]->kids.size(); i-- > 0;) {
        const Node &c = *def.kids[2]->kids[i];
        if (c.kind != NodeKind::Requires)
          continue;
        auto seq = syntax::makeNode(NodeKind::Sequence, at);
        Node *a = seq->add(syntax::makeNode(NodeKind::Assert, c.loc));
        a->add(syntax::clone(*c.kids[0]));
        seq->add(std::move(body));
        body = std::move(seq);
      }
    item->add(std::move(body));
    // Its proof over sorts is `definition of <symbol>`, and says the same.
    std::string claim = "the interface '" +
                        llvm::StringRef(key).rsplit('.').second.str() +
                        "' gives the precondition of '" + req.text + "'";
    assertClaims_.emplace(symbol, claim);
    assertClaims_.emplace("definition of " + symbol, claim);
    sema::FuncSig sig;
    sig.name = symbol;
    sig.item = item.get();
    for (const NodePtr &q : item->kids[0]->kids)
      if (sema::isTypeParam(*q))
        sig.typeParams.push_back(q->text);
    synthesized_.push_back(std::move(item));
    sigs_.emplace(symbol, std::move(sig));
    size_t errors = diags_.count(), notes = notParametric_.size();
    checkDefinition(symbol);
    if (diags_.count() > errors) {
      std::string why = diags_.errors()[errors].message;
      diags_.truncate(errors);
      notParametric_.resize(notes);
      return unproved("the check cannot be made: " + why);
    }
    if (notParametric_.size() > notes ||
        !module_.lookupSymbol<mlir::func::FuncOp>("definition of " + symbol)) {
      std::string why = notParametric_.size() > notes
                            ? notParametric_[notes].why
                            : "it is not parametric";
      notParametric_.resize(notes);
      unproved(why);
    }
  }

  // Whether a signature's type takes a type parameter, `(t : type) -> ...`.
  static bool isGenericSig(const Node &type) {
    for (const Node *cur = &type; cur->kind == NodeKind::ArrowType;
         cur = cur->kids[1].get())
      if (cur->kids[0]->kids.size() > 1 &&
          cur->kids[0]->kids[1]->kind == NodeKind::TypeKind)
        return true;
    return false;
  }

  // Whether `let f : (a : t) -> r` in a sig has exactly the parameters
  // and result of the definition `let f (a : t) : r = ...`.
  static bool sameSignature(const Node &sigVal, const Node &def) {
    const Node *cur = sigVal.kids[0]->kids[1].get();
    const Node &params = *def.kids[0];
    auto none = [](const Node *n) { return !n || n->kind == NodeKind::None; };
    for (const syntax::NodePtr &p : params.kids) {
      if (p->kind != NodeKind::Param || cur->kind != NodeKind::ArrowType ||
          p->kids.empty())
        return false;
      const Node &dom = *cur->kids[0];
      const Node &annot = *p->kids[0];
      // A spec parameter is erased at the call, so both must agree on it
      // (ADR 0058).
      if ((dom.flags == "spec") != (p->flags == "spec"))
        return false;
      // So must they on `@keeps`, which callers rely on (ADR 0103).
      if (llvm::StringRef(dom.flags).starts_with("keeps") !=
          llvm::StringRef(p->flags).starts_with("keeps"))
        return false;
      if (dom.text != p->text || dom.kids.size() < 2 || annot.kids.size() < 2 ||
          !sameTree(*dom.kids[0], *annot.kids[0]) ||
          !sameTree(*dom.kids[1], *annot.kids[1]))
        return false;
      const Node *w1 = dom.kids.size() > 2 ? dom.kids[2].get() : nullptr;
      const Node *w2 = annot.kids.size() > 2 ? annot.kids[2].get() : nullptr;
      if (none(w1) != none(w2) || (!none(w1) && !sameTree(*w1, *w2)))
        return false;
      cur = cur->kids[1].get();
    }
    if (cur->kind == NodeKind::ArrowType) return false;
    const Node &ret = *def.kids[1];
    if (ret.kind != NodeKind::RetAnnot || ret.kids.empty() ||
        ret.kids[0]->kids.size() < 2)
      return false;
    // `-> borrowed(m) t`: a lent result keeps its modifiers, which say
    // what callers' loans come from (ADR 0103).
    if (cur->kind == NodeKind::Annot && cur->kids.size() >= 2)
      return sameTree(*cur->kids[0], *ret.kids[0]->kids[0]) &&
             sameTree(*cur->kids[1], *ret.kids[0]->kids[1]);
    if (!sameTree(*ret.kids[0]->kids[1], *cur))
      return false;
    // Importers get the definition's contract with its body, so the
    // interface's copy is documentation; the artifact holds the real one.
    return true;
  }

  static bool hasEnsures(const Node &sigVal) {
    for (const syntax::NodePtr &c : sigVal.kids[2]->kids)
      if (c->kind == NodeKind::Ensures) return true;
    return false;
  }

  // Whether a function type has an `out`, `inout` or `mutable` parameter.
  static bool writesParam(const Node &type) {
    for (const Node *cur = &type; cur->kind == NodeKind::ArrowType;
         cur = cur->kids[1].get()) {
      const std::string &mods = cur->kids[0]->kids[0]->text;
      if (sema::hasModifier(mods, "out") || sema::hasModifier(mods, "inout") ||
          sema::hasModifier(mods, "mutable"))
        return true;
    }
    return false;
  }

  // A type of this program that `type` names and no interface lists. A
  // qualified name, `M.t`, is a type imported from another module's
  // interface, so it is already public there (ADR 0039).
  std::optional<std::string> privateType(const Node &type,
                                         const std::set<std::string> &shown) {
    if ((type.kind == NodeKind::TypeName || type.kind == NodeKind::TypeInst) &&
        typeItem(type.text) && !shown.count(type.text) &&
        type.text.find('.') == std::string::npos)
      return type.text;
    for (const syntax::NodePtr &k : type.kids)
      if (std::optional<std::string> name = privateType(*k, shown))
        return name;
    return std::nullopt;
  }

  // The top-level `let t = type ...` named `name`, if any.
  const Node *typeItem(const std::string &name) const {
    for (const auto &[n, item] : typeItems_)
      if (n == name) return item;
    return nullptr;
  }

  // Whether a type item's name starts with `prefix`, as a theory's sorts
  // start with `T.`.
  bool typeItemWithPrefix(const std::string &prefix) const {
    for (const auto &[n, item] : typeItems_)
      if (llvm::StringRef(n).starts_with(prefix))
        return true;
    return false;
  }

  // Whether two trees are the same apart from locations and comments.
  // Whether the type item `own` has the definition `shown`, as an
  // interface writes it. A distinct type's definition was rewritten to the
  // record that holds its value (meta/Expand.cpp, makeDistinct), so its
  // one field's type is what the interface shows.
  static bool sameDefinition(const Node &own, const Node &shown) {
    const Node &value = *own.kids[3];
    if (own.flags.find("distinct") == std::string::npos || value.kids.empty() ||
        value.kids[0]->kind != NodeKind::RecordType ||
        value.kids[0]->kids.size() != 1 ||
        !llvm::StringRef(value.kids[0]->kids[0]->text).starts_with("raw#") ||
        shown.kids.size() != value.kids.size())
      return sameTree(value, shown);
    const Node &under = *value.kids[0]->kids[0]->kids[0]->kids[1];
    if (!sameTree(under, *shown.kids[0]))
      return false;
    for (size_t i = 1; i < value.kids.size(); ++i)
      if (!sameTree(*value.kids[i], *shown.kids[i]))
        return false;
    return true;
  }

  static bool sameTree(const Node &a0, const Node &b0) {
    auto code = [](const Node &n) {
      std::vector<const Node *> out;
      for (const syntax::NodePtr &k : n.kids)
        if (k->kind != NodeKind::Comment) out.push_back(k.get());
      return out;
    };
    // Its own stack of pairs to compare (#642).
    std::vector<std::pair<const Node *, const Node *>> todo{{&a0, &b0}};
    while (!todo.empty()) {
      auto [a, b] = todo.back();
      todo.pop_back();
      if (a->kind != b->kind || a->text != b->text || a->flags != b->flags)
        return false;
      std::vector<const Node *> x = code(*a), y = code(*b);
      if (x.size() != y.size())
        return false;
      for (size_t i = x.size(); i-- > 0;)
        todo.push_back({x[i], y[i]});
    }
    return true;
  }

  // --- the definition check (ADR 0034) --------------------------------

  // Generates the body of `symbol`, a generic, once with each type
  // parameter standing for an unknown type: a record named after it with
  // no fields. A call with an argument of such a type resolves against the
  // requirements of the concepts its constraints promise, and nothing else
  // it can do with a value of that type than pass it on. The generated
  // function, and every instance it made, is thrown away.
  void checkDefinition(const std::string &symbol) {
    const sema::FuncSig &generic = sigs_.at(symbol);
    // A value parameter has no stand-in: `vec u8 n` is a type only for a
    // known n, so each instance is checked and proved on its own.
    if (!generic.valueParams.empty())
      return;
    AdlScope adl(adlModule_, fromModule(*generic.item));
    std::map<std::string, Type> bound;
    for (const std::string &t : generic.typeParams) {
      Type a = RecordType::get(&ctx_, t, {}, {});
      bound[t] = a;
      archetypes_[a] = {t, {}, {}};
      standIns_.insert(a);
    }
    if (!promiseConstraints(generic, bound)) {
      archetypes_.clear();
      promised_.clear();
      promisedArgs_.clear();
      promisedFns_.clear();
      return;
    }
    std::string key = "definition of " + generic.name;
    sema::FuncSig check = generic;
    check.name = key;
    check.typeArgs = bound;
    check.result = Type();
    std::map<std::string, std::optional<std::string>> savedMet = met_;
    size_t pending = pendingInstances_.size();
    std::set<std::string> before;
    for (auto &[k, v] : sigs_) before.insert(k);
    checking_ = true;
    opaqueStandIn_ = false;
    perInstance_.clear();
    // A signature that applies a type-level metaprogram to a type
    // parameter, as in `: widen t`, has a type that is only known for
    // each instance, so its body is checked in each instance instead
    // (ADR 0035).
    size_t errors = diags_.count();
    bool generated = false;
    if (sema::resolveSignature(check, types_, diags_) && !opaqueStandIn_) {
      sigs_.emplace(key, std::move(check));
      genFunction(key);
      generated = true;
    }
    // A body that passed the check is proved once, over its type
    // parameters as uninterpreted sorts, when it is parametric (ADR 0043,
    // step 1). Otherwise only its instances are proved, and the report
    // says why.
    std::set<std::string> kept;
    std::vector<std::string> concrete;
    if (generated && diags_.count() == errors && !perInstance_.empty())
      notParametric(generic, perInstance_);
    else if (generated && diags_.count() == errors)
      keepGenericProof(generic, key, bound, pending, kept, concrete);
    else if (generated || opaqueStandIn_)
      notParametric(generic, "its signature applies a type-level "
                             "metaprogram to a type parameter");
    checking_ = false;
    // Nothing else the check made survives it.
    if (!kept.count(key))
      if (auto f = module_.lookupSymbol<mlir::func::FuncOp>(key)) f.erase();
    for (auto it = sigs_.begin(); it != sigs_.end();)
      it = before.count(it->first) || kept.count(it->first)
               ? std::next(it)
               : sigs_.erase(it);
    pendingInstances_.resize(pending);
    // The instances at concrete types that the kept proof calls are made
    // as ordinary instances, outside the check (#815).
    for (const std::string &k : concrete)
      pendingInstances_.push_back(k);
    met_ = std::move(savedMet);
    promised_.clear();
      promisedArgs_.clear();
    promisedFns_.clear();
    promisedSigs_.clear();
    archetypes_.clear();
  }

  // --- generic proofs (ADR 0043, step 1) ------------------------------

  // `a = b` for values of the stand-in type `t`: a call of `pia.eq<t>`,
  // which the verifier encodes as equality in t's sort (ADR 0043).
  Value standInEq(Location l, Value a, Value b, Type t) {
    std::string name = "pia.eq<" + typeName(t) + ">";
    if (!module_.lookupSymbol<mlir::func::FuncOp>(name)) {
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointToEnd(module_.getBody());
      auto f = create<mlir::func::FuncOp>(l, name,
                                          b_.getFunctionType({t, t}, {b_.getI1Type()}));
      f.setPrivate();
      f->setAttr(PiaDialect::getSpecAttrName(), b_.getUnitAttr());
      f->setAttr("pia.generic_eq", b_.getUnitAttr());
      f->setAttr("pia.generic_proof", b_.getStringAttr("="));
    }
    return create<mlir::func::CallOp>(l, name, mlir::TypeRange{b_.getI1Type()},
                                      mlir::ValueRange{a, b})
        .getResult(0);
  }

  // Records why `generic` is proved only at its instances, for the report.
  void notParametric(const sema::FuncSig &generic, const std::string &why) {
    for (const NotParametric &n : notParametric_)
      if (n.generic == generic.name) return;
    syntax::SourceLoc at = generic.item->loc;
    notParametric_.push_back(
        {file_.str() + ":" + std::to_string(at.line) + ":" +
             std::to_string(at.column),
         generic.name, why});
  }

  // Why the function `f`, made at stand-in types, is not one the verifier
  // can prove over sorts, or empty. Values of a type parameter may only be
  // passed on, stored in and loaded from buffers and records, chosen
  // between by `if`, and given to the concepts' functions. A record, or a
  // variant, is its fields in the proof as anywhere else, those of a type
  // parameter over its sort (#770); only a record with no fields, which
  // has no leaves, cannot stand beside the stand-ins, which are records
  // with no fields too.
  std::string notAbstract(mlir::func::FuncOp f) {
    std::function<bool(Type)> plain = [&](Type t) -> bool {
      if (!t)
        return true;
      if (standIns_.contains(t))
        return true;
      if (auto r = mlir::dyn_cast<RecordType>(t))
        return !r.getFieldTypes().empty() &&
               llvm::all_of(r.getFieldTypes(), plain);
      if (auto a = mlir::dyn_cast<ArrayType>(t))
        return plain(a.getElementType());
      if (auto sl = mlir::dyn_cast<SliceType>(t))
        return plain(sl.getElementType());
      return true;
    };
    std::function<bool(Type)> touches = [&](Type t) -> bool {
      if (standIns_.contains(t))
        return true;
      if (auto r = mlir::dyn_cast<RecordType>(t))
        return llvm::any_of(r.getFieldTypes(), touches);
      if (auto a = mlir::dyn_cast<ArrayType>(t))
        return touches(a.getElementType());
      if (auto sl = mlir::dyn_cast<SliceType>(t))
        return touches(sl.getElementType());
      return false;
    };
    std::string why;
    for (Type t : f.getArgumentTypes())
      if (!plain(t)) why = "it takes a value of " + typeName(t);
    for (Type t : f.getResultTypes())
      if (!plain(t)) why = "it returns a value of " + typeName(t);
    if (!why.empty()) return why;
    f.walk([&](mlir::Operation *op) {
      if (!why.empty()) return;
      for (Type t : op->getResultTypes())
        if (!plain(t)) why = "it makes a value of " + typeName(t);
      for (Type t : op->getOperandTypes())
        if (!plain(t)) why = "it uses a value of " + typeName(t);
      if (!why.empty()) return;
      bool abstract = llvm::any_of(op->getOperandTypes(), touches) ||
                      llvm::any_of(op->getResultTypes(), touches);
      if (!abstract) return;
      if (mlir::isa<mlir::func::CallOp, mlir::func::ReturnOp, mlir::scf::IfOp,
                    mlir::scf::YieldOp, mlir::scf::WhileOp,
                    mlir::scf::ConditionOp, mlir::scf::ForOp, LoadOp, StoreOp,
                    SliceOp, LenOp, RecordOp, FieldOp, ArbitraryOp, EmptyOp>(
              op))
        return;
      if (op->getDialect() &&
          op->getDialect()->getNamespace() == "pia_contract")
        return;
      why = "it applies '" + op->getName().getStringRef().str() +
            "' to a value of a type parameter";
    });
    return why;
  }

  // Whether `t` is a stand-in or is made of one.
  bool mentionsStandIn(Type t) {
    if (!t)
      return false;
    if (standIns_.contains(t))
      return true;
    if (auto r = mlir::dyn_cast<RecordType>(t))
      return llvm::any_of(r.getFieldTypes(),
                          [&](Type f) { return mentionsStandIn(f); });
    if (auto a = mlir::dyn_cast<ArrayType>(t))
      return mentionsStandIn(a.getElementType());
    if (auto sl = mlir::dyn_cast<SliceType>(t))
      return mentionsStandIn(sl.getElementType());
    return false;
  }

  // Why a cost the proof `f` counts cannot be bounded over sorts, or
  // empty: a call, perhaps through others, of a requirement that writes or
  // returns a record (#770), whose cost the concept does not bound, is
  // known only at each instance's own function (ADR 0062).
  std::string unboundedCost(mlir::func::FuncOp f) {
    std::string why;
    f.walk([&](ConstantOp c) {
      auto callee = c->getAttrOfType<mlir::StringAttr>("pia.cost_of");
      auto counter = c->getAttrOfType<mlir::StringAttr>("pia.cost_counter");
      if (!why.empty() || !callee || !counter)
        return;
      std::set<std::string> seen;
      if (std::string r =
              unboundedRequirement(callee.str(), counter.str(), seen);
          !r.empty())
        why = "the requirement '" + r + "' has no bound on " + counter.str();
    });
    return why;
  }

  // The requirement on contract that `symbol` calls, perhaps through other
  // functions, with no bound on `counter`, or empty.
  std::string unboundedRequirement(const std::string &symbol,
                                   const std::string &counter,
                                   std::set<std::string> &seen) {
    auto f = module_.lookupSymbol<mlir::func::FuncOp>(symbol);
    if (!f || !seen.insert(symbol).second)
      return "";
    if (f->hasAttr("pia.requirement")) {
      auto sig = sigs_.find(symbol);
      return sig == sigs_.end() || !costClause(sig->second, counter) ? symbol
                                                                     : "";
    }
    std::string found;
    f.walk([&](mlir::func::CallOp c) {
      if (found.empty())
        found = unboundedRequirement(c.getCallee().str(), counter, seen);
    });
    return found;
  }

  // Keeps the check's body of `generic`, made at the stand-ins `bound`, as
  // its generic proof: the instances it made at the stand-ins, each
  // requirement of its constraints as an uninterpreted function, and each
  // requirement's contract as an axiom about it. The use check proves
  // every requirement contract at every type that meets the concept, so
  // the axioms hold of every instance. Laws wait for step 3. `pending` is
  // where the check's queued instances start; `kept` gets the symbols that
  // survive.
  void keepGenericProof(const sema::FuncSig &generic, const std::string &key,
                        const std::map<std::string, Type> &bound,
                        size_t pending, std::set<std::string> &kept,
                        std::vector<std::string> &concrete) {

    for (const syntax::NodePtr &p : generic.item->kids[0]->kids)
      if (const Node *pred = wherePredicate(*p)) {
        std::vector<const Node *> cs, preds;
        constraintsOf(*pred, cs, &preds);
        if (!preds.empty()) {
          notParametric(generic, "a 'where' predicate that is not a concept "
                                 "constrains '" + p->text + "'");
          return;
        }
      }
    for (const sema::FuncSig &r : promisedSigs_)
      if (!r.result) {
        notParametric(generic,
                      "the requirement '" + r.name + "' has no result type");
        return;
      }
    std::vector<std::string> made = {key};
    // An instance the body made at concrete types, `first<u32>` for a call
    // `first ys` with `ys : [u32]`, is not part of the proof: it is the
    // instance every caller at those types needs, under the same name. Made
    // here as a stand-in, it would shadow that instance and never be code
    // (#815). It is made later as an ordinary instance instead.
    std::vector<std::string> atConcrete;
    // The instances the body made at the stand-ins are part of its proof;
    // the laws and contracts queued for the stand-ins are not proved, they
    // are what the proof assumes.
    for (size_t i = pending; i < pendingInstances_.size(); ++i) {
      std::string k = pendingInstances_[i];
      auto it = sigs_.find(k);
      if (it == sigs_.end()) continue;
      // A concept's law or requirement contract at the stand-ins, such as
      // `Ord<t>.irreflexive`, is assumed, not proved; a generic lemma's
      // instance at them is part of the proof.
      if (hasFlag(*it->second.item, "lemma") &&
          promised_.count(llvm::StringRef(k).split('.').first.str()))
        continue;
      if (module_.lookupSymbol<mlir::func::FuncOp>(k))
        continue;
      if (isConcreteInstance(it->second)) {
        atConcrete.push_back(k);
        continue;
      }
      // An instance at concrete type arguments whose parameters still name
      // a stand-in, such as a higher-order copy at a function parameter's,
      // is an ordinary instance too: made outside the proof and kept, it is
      // discharged by its generic's proof like any other (#770).
      if (!it->second.typeArgs.empty() &&
          llvm::none_of(it->second.typeArgs, [&](const auto &a) {
            return mentionsStandIn(a.second);
          })) {
        size_t errors = diags_.count();
        bool saved = std::exchange(checking_, false);
        genFunction(k);
        checking_ = saved;
        if (diags_.count() != errors)
          return dropProof(generic, made, errors);
        kept.insert(k);
        continue;
      }
      size_t errors = diags_.count();
      genFunction(k);
      made.push_back(k);
      if (diags_.count() != errors) return dropProof(generic, made, errors);
      // Another generic at the stand-ins is that generic's own proof over
      // sorts with the sorts renamed: the verifier takes it as proved by
      // that proof when there is one, and does not prove its body again
      // in each generic that calls it, nor in every importer when the
      // generic is imported (#714).
      if (auto f = module_.lookupSymbol<mlir::func::FuncOp>(k))
        if (!f->hasAttr("pia.proved_by"))
          f->setAttr("pia.stand_in_of",
                     b_.getStringAttr(llvm::StringRef(k).split('<').first));
    }
    // Each requirement: an uninterpreted function of the concept's theory,
    // `Ord<t>.less`, and its contract as that theory's axiom.
    std::vector<std::string> &decls = made;
    for (const sema::FuncSig &r : promisedSigs_) {
      // The concept at the stand-ins, `Pia.Core.Order.Ord<t>`: the name
      // up to its requirement.
      std::string theory = llvm::StringRef(r.name).rsplit('.').first.str();
      // A requirement that writes a parameter, such as Freeing's `take (m
      // : inout mutable a)`, or returns a record, such as its lease, is not
      // a function of the theory: the proof calls it as it calls an
      // imported function, on its contract, which the use check proves of
      // every function that meets it (#770).
      if (effectful(r)) {
        if (module_.lookupSymbol<mlir::func::FuncOp>(r.name))
          continue;
        size_t errors = diags_.count();
        if (!queueRequirementImport(r, requirementScope(theory, bound))) {
          made.push_back(r.name);
          return dropProof(generic, made, errors);
        }
        genFunction(r.name);
        made.push_back(r.name);
        if (diags_.count() != errors)
          return dropProof(generic, made, errors);
        auto f = module_.lookupSymbol<mlir::func::FuncOp>(r.name);
        if (!f)
          return dropProof(generic, made, errors);
        f->setAttr("pia.requirement", b_.getUnitAttr());
        continue;
      }
      if (!module_.lookupSymbol<mlir::func::FuncOp>(r.name)) {
        llvm::SmallVector<Type> ins;
        for (const sema::Param &p : r.params) ins.push_back(p.type);
        llvm::SmallVector<Type> outs;
        if (!isUnit(r.result)) outs.push_back(r.result);
        b_.setInsertionPointToEnd(module_.getBody());
        auto f = create<mlir::func::FuncOp>(loc(*r.item), r.name,
                                            b_.getFunctionType(ins, outs));
        f.setPrivate();
        f->setAttr(PiaDialect::getSpecAttrName(), b_.getUnitAttr());
        f->setAttr(PiaDialect::getAbstractAttrName(), b_.getUnitAttr());
        f->setAttr("pia.theory", b_.getStringAttr(theory));
        f->setAttr("pia.generic_proof", b_.getStringAttr(generic.name));
        decls.push_back(r.name);
      } else if (!llvm::is_contained(decls, r.name)) {
        // Another generic's proof declared it: shared, and kept by it.
      }
      std::string axiom = r.name + ".contract";
      // A requirement with only a precondition has no fact to assume: its
      // precondition is a goal at each call.
      bool ensures = false;
      for (const syntax::NodePtr &c : r.item->kids[2]->kids)
        ensures |= c->kind == NodeKind::Ensures;
      if (!ensures || sigs_.count(axiom)) continue;
      size_t errors = diags_.count();
      std::map<std::string, Type> scope = requirementScope(theory, bound);
      if (!queueRequirementAxiom(r, axiom, scope)) {
        made.push_back(axiom);
        return dropProof(generic, made, errors);
      }
      genFunction(axiom);
      made.push_back(axiom);
      if (diags_.count() != errors) return dropProof(generic, made, errors);
    }
    // Each law of each concept the constraints promise, as an axiom of the
    // concept's theory (ADR 0043, step 3): the use check proves every law
    // at every type that meets the concept.
    for (auto &[key, ca] : promisedArgs_) {
      auto c = concepts_.find(ca.first);
      if (c == concepts_.end()) continue;
      const Node &item = *c->second;
      std::map<std::string, Type> scope;
      size_t i = 0;
      for (const syntax::NodePtr &p : item.kids[0]->kids)
        if (sema::isTypeParam(*p) && i < ca.second.size())
          scope[p->text] = ca.second[i++];
      for (const syntax::NodePtr &r : item.kids[3]->kids) {
        if (r->kind != NodeKind::SigLemma) continue;
        std::string axiom = key + "." + r->text + ".law";
        if (sigs_.count(axiom) || module_.lookupSymbol<mlir::func::FuncOp>(axiom))
          continue;
        size_t errors = diags_.count();
        if (!queueLawAxiom(axiom, *r, scope)) {
          made.push_back(axiom);
          return dropProof(generic, made, errors);
        }
        genFunction(axiom);
        if (diags_.count() != errors) {
          made.push_back(axiom);
          return dropProof(generic, made, errors);
        }
        // A law the solver could not instantiate is left out: the proof
        // then assumes less, which is sound.
        if (auto f = module_.lookupSymbol<mlir::func::FuncOp>(axiom)) {
          verify::AxiomTriggers t = verify::axiomTriggers(module_, f);
          if (t.triggers.empty()) {
            f.erase();
            continue;
          }
        }
        made.push_back(axiom);
      }
    }
    for (const std::string &m : made) {
      auto f = module_.lookupSymbol<mlir::func::FuncOp>(m);
      if (!f) return;
      if (f.isExternal()) continue;
      std::string why = notAbstract(f);
      if (why.empty())
        why = unboundedCost(f);
      if (!why.empty()) {
        for (const std::string &k : made)
          if (k != key)
            if (auto g = module_.lookupSymbol<mlir::func::FuncOp>(k)) g.erase();
        notParametric(generic, why);
        return;
      }
    }
    // An imported generic was proved over sorts by its own module, which a
    // build of it requires (ADR 0039: an exported generic is checked once,
    // in its module). Its proof is kept here only so that instances can be
    // matched against it; it is not proved again.
    bool imported = llvm::StringRef(generic.item->flags).contains("from:");
    // The theories a proof may use: the concepts its constraints promise.
    llvm::SmallVector<mlir::Attribute> concepts;
    for (auto &[key, ca] : promisedArgs_) concepts.push_back(b_.getStringAttr(key));
    for (const std::string &m : made) {
      auto f = module_.lookupSymbol<mlir::func::FuncOp>(m);
      if (!f->hasAttr("pia.generic_proof"))
        f->setAttr("pia.generic_proof", b_.getStringAttr(generic.name));
      if (imported && !f.isExternal() &&
          !f->hasAttr(PiaDialect::getAxiomAttrName()))
        f->setAttr("pia.generic_imported", b_.getUnitAttr());
      // An axiom belongs to its concept's theory, named in full.
      if (f->hasAttr(PiaDialect::getAxiomAttrName())) {
        llvm::StringRef n = f.getSymName();
        // `Pia.Core.Order.Ord<t>.less.contract`, `...Ord<t>.irreflexive.law`.
        llvm::StringRef theory = n.rsplit('.').first.rsplit('.').first;
        f->setAttr("pia.theory", b_.getStringAttr(theory));
      } else if (!f.isExternal()) {
        f->setAttr("pia.concepts", b_.getArrayAttr(concepts));
      }
      kept.insert(m);
    }
    for (const std::string &k : atConcrete) {
      kept.insert(k);
      concrete.push_back(k);
    }
  }

  // Whether no type argument or parameter type of the instance `sig` is,
  // or is built from, a stand-in. A type whose parts are not looked into counts
  // as not concrete, which keeps the instance in the proof.
  bool isConcreteInstance(const sema::FuncSig &sig) {
    if (sig.typeArgs.empty())
      return false;
    std::function<bool(Type)> concrete = [&](Type t) -> bool {
      if (!t)
        return false;
      if (standIns_.contains(t) || valueStandIns_.contains(t))
        return false;
      if (auto a = mlir::dyn_cast<ArrayType>(t))
        return concrete(a.getElementType());
      if (auto sl = mlir::dyn_cast<SliceType>(t))
        return concrete(sl.getElementType());
      // A record with no fields may be a stand-in's own, or one a
      // metaprogram made of it.
      if (auto r = mlir::dyn_cast<RecordType>(t))
        return !r.getFieldTypes().empty() &&
               llvm::all_of(r.getFieldTypes(), concrete);
      return mlir::isa<IntType, UnboundedIntType, RealType, mlir::IntegerType,
                       mlir::FloatType>(t);
    };
    for (auto &[n, t] : sig.typeArgs)
      if (!concrete(t))
        return false;
    // A function parameter's type in a higher-order specialisation, such
    // as `find_from#p#type`, stands for the caller's argument (ADR 0044).
    for (const sema::Param &p : sig.params)
      if (p.type && !concrete(p.type))
        return false;
    return true;
  }

  // Gives up the generic proof of `generic`: erases what it made but its
  // definition body, which the caller erases, and drops the errors after
  // the first `errors`, which only meant the proof cannot be made.
  void dropProof(const sema::FuncSig &generic,
                 const std::vector<std::string> &made, size_t errors) {
    std::string why = "it cannot be generated over its type parameters";
    if (diags_.count() > errors) why += ": " + diags_.errors()[errors].message;
    diags_.truncate(errors);
    for (size_t i = 1; i < made.size(); ++i)
      if (auto g = module_.lookupSymbol<mlir::func::FuncOp>(made[i])) g.erase();
    notParametric(generic, why);
  }

  // The law `r` of a concept, `let lemma name (params) requires ...
  // ensures ...`, as the axiom `name` at the stand-ins `scope`.
  bool queueLawAxiom(const std::string &name, const Node &r,
                     const std::map<std::string, Type> &scope) {
    syntax::SourceLoc at = r.loc;
    auto item = syntax::makeNode(NodeKind::LetItem, at, name);
    item->flags = "axiom theory";
    item->add(syntax::clone(*r.kids[0]));
    Node *ret = item->add(syntax::makeNode(NodeKind::RetAnnot, at));
    Node *annot = ret->add(syntax::makeNode(NodeKind::Annot, at));
    annot->add(syntax::makeNode(NodeKind::Modifiers, at));
    annot->add(syntax::makeNode(NodeKind::TypeName, at, "unit"));
    annot->add(syntax::makeNode(NodeKind::None, at));
    Node *attrs = ret->add(syntax::makeNode(NodeKind::Attrs, at));
    // A law whose hypotheses chain calls, such as transitivity's `less a b`
    // and `less b c`, is triggered by all of them together: one pattern of
    // the calls its `requires` makes (ADR 0036, "Triggers").
    std::vector<const Node *> calls;
    auto collect = [&](const Node &root) {
      syntax::preorder(root, [&](const Node &n) {
        if (n.kind == NodeKind::Apply && !n.kids.empty() &&
            n.kids[0]->kind == NodeKind::Name &&
            promisedFns_.count(n.kids[0]->text)) {
          calls.push_back(&n);
          return false;
        }
        return true;
      });
    };
    for (const syntax::NodePtr &c : r.kids[1]->kids)
      if (c->kind == NodeKind::Requires) collect(*c);
    if (calls.size() > 1) {
      Node *trig = attrs->add(syntax::makeNode(NodeKind::Attribute, at, "trigger"));
      for (const Node *c : calls) trig->add(syntax::clone(*c));
    }
    item->add(syntax::clone(*r.kids[1]));
    item->add(syntax::makeNode(NodeKind::Unit, at));
    sema::FuncSig sig;
    sig.name = name;
    sig.item = item.get();
    sig.typeArgs = scope;
    for (auto &[n, t] : scope) sig.typeParams.push_back(n);
    synthesized_.push_back(std::move(item));
    if (!sema::resolveSignature(sig, types_, diags_)) return false;
    sigs_.emplace(name, std::move(sig));
    return true;
  }

  // The axiom `name` about the requirement `r` at the stand-ins `scope`:
  // `forall params. requires ==> ensures`, with `result` as the call.
  // The types a requirement of `theory` may name: the generic's stand-ins
  // `bound`, and the concept's own parameters, `t` in `Ord (t : type)`,
  // which an imported concept's syntax still spells, bound to the
  // concept's arguments (#714).
  std::map<std::string, Type>
  requirementScope(const std::string &theory,
                   const std::map<std::string, Type> &bound) {
    std::map<std::string, Type> scope = bound;
    if (auto pa = promisedArgs_.find(theory); pa != promisedArgs_.end())
      if (auto c = concepts_.find(pa->second.first); c != concepts_.end()) {
        size_t i = 0;
        for (const syntax::NodePtr &p : c->second->kids[0]->kids)
          if (sema::isTypeParam(*p) && i < pa->second.second.size())
            scope[p->text] = pa->second.second[i++];
      }
    return scope;
  }

  // Whether the requirement `r` writes a parameter or returns a record
  // other than a stand-in: then it is no uninterpreted function.
  bool effectful(const sema::FuncSig &r) {
    if (mlir::isa<RecordType>(r.result) && !standIns_.contains(r.result))
      return true;
    for (const sema::Param &p : r.params)
      if (sema::hasModifier(p.modifiers, "out") ||
          sema::hasModifier(p.modifiers, "inout"))
        return true;
    return false;
  }

  // The requirement `r` as a function the proof calls on its contract,
  // like an imported one (genImport): `r`'s parameters, modifiers and all,
  // its result, and its `requires` and `ensures`, at the stand-ins `scope`.
  bool queueRequirementImport(const sema::FuncSig &r,
                              const std::map<std::string, Type> &scope) {
    const Node &req = *r.item;
    syntax::SourceLoc at = req.loc;
    auto item = syntax::makeNode(NodeKind::LetItem, at, r.name);
    item->flags = "import";
    Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
    const Node *cur = req.kids[0]->kids[1].get();
    for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get()) {
      const Node &d = *cur->kids[0];
      if (d.text.empty())
        return false;
      Node *p = params->add(syntax::makeNode(NodeKind::Param, at, d.text));
      Node *annot = p->add(syntax::makeNode(NodeKind::Annot, at));
      annot->add(syntax::clone(*d.kids[0]));
      annot->add(syntax::clone(*d.kids[1]));
      annot->add(syntax::makeNode(NodeKind::None, at));
    }
    Node *ret = item->add(syntax::makeNode(NodeKind::RetAnnot, at));
    Node *annot = ret->add(syntax::makeNode(NodeKind::Annot, at));
    annot->add(syntax::makeNode(NodeKind::Modifiers, at));
    annot->add(syntax::clone(*cur));
    annot->add(syntax::makeNode(NodeKind::None, at));
    ret->add(syntax::makeNode(NodeKind::Attrs, at));
    item->add(syntax::clone(*req.kids[2]));
    item->add(syntax::makeNode(NodeKind::Unit, at));
    sema::FuncSig sig;
    sig.name = r.name;
    sig.item = item.get();
    sig.typeArgs = scope;
    for (auto &[n, t] : scope)
      sig.typeParams.push_back(n);
    synthesized_.push_back(std::move(item));
    if (!sema::resolveSignature(sig, types_, diags_))
      return false;
    sigs_.insert_or_assign(r.name, std::move(sig));
    return true;
  }

  bool queueRequirementAxiom(const sema::FuncSig &r, const std::string &name,
                             const std::map<std::string, Type> &scope) {
    const Node &req = *r.item;
    syntax::SourceLoc at = req.loc;
    auto item = syntax::makeNode(NodeKind::LetItem, at, name);
    item->flags = "axiom theory";
    Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
    auto call = syntax::makeNode(NodeKind::Apply, at);
    call->add(syntax::makeNode(NodeKind::Name, at, req.text));
    const Node *cur = req.kids[0]->kids[1].get();
    std::vector<std::string> names;
    for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get()) {
      const Node &d = *cur->kids[0];
      if (d.text.empty()) return false;
      names.push_back(d.text);
      Node *p = params->add(syntax::makeNode(NodeKind::Param, at, d.text));
      Node *annot = p->add(syntax::makeNode(NodeKind::Annot, at));
      annot->add(syntax::makeNode(NodeKind::Modifiers, at));
      annot->add(syntax::clone(*d.kids[1]));
      annot->add(syntax::makeNode(NodeKind::None, at));
      call->add(syntax::makeNode(NodeKind::Name, at, d.text));
    }
    Node *ret = item->add(syntax::makeNode(NodeKind::RetAnnot, at));
    Node *annot = ret->add(syntax::makeNode(NodeKind::Annot, at));
    annot->add(syntax::makeNode(NodeKind::Modifiers, at));
    annot->add(syntax::makeNode(NodeKind::TypeName, at, "unit"));
    annot->add(syntax::makeNode(NodeKind::None, at));
    ret->add(syntax::makeNode(NodeKind::Attrs, at));
    auto contracts = syntax::makeNode(NodeKind::Contracts, at);
    for (const syntax::NodePtr &c : req.kids[2]->kids) {
      NodePtr copy = syntax::clone(*c);
      renameNames(*copy, {}, c->kind == NodeKind::Ensures ? call.get() : nullptr);
      contracts->add(std::move(copy));
    }
    item->add(std::move(contracts));
    item->add(syntax::makeNode(NodeKind::Unit, at));
    sema::FuncSig sig;
    sig.name = name;
    sig.item = item.get();
    sig.typeArgs = scope;
    for (auto &[n, t] : scope) sig.typeParams.push_back(n);
    synthesized_.push_back(std::move(item));
    if (!sema::resolveSignature(sig, types_, diags_)) return false;
    sigs_.emplace(name, std::move(sig));
    return true;
  }

  // Records what the constraints of `generic` promise when its type
  // parameters are the stand-in types `bound`. False when a type in them
  // cannot be formed.
  bool promiseConstraints(const sema::FuncSig &generic,
                          const std::map<std::string, Type> &bound) {
    for (const syntax::NodePtr &p : generic.item->kids[0]->kids) {
      const Node *pred = wherePredicate(*p);
      if (!pred) continue;
      std::vector<const Node *> cs, preds;
      constraintsOf(*pred, cs, &preds);
      archetypes_[bound.at(p->text)].constraints = cs;
      archetypes_[bound.at(p->text)].predicates = preds;
      for (const Node *c : cs) {
        std::vector<Type> args;
        if (!constraintArgs(*c, bound, args)) return false;
        promise(c->kids[0]->text, args);
      }
    }
    return true;
  }

  // The types a constraint `C t u8` names, with `bound` for the type
  // parameters. False when one cannot be formed.
  bool constraintArgs(const Node &c, const std::map<std::string, Type> &bound,
                      std::vector<Type> &args) {
    for (size_t i = 1; i < c.kids.size(); ++i) {
      auto b = bound.find(c.kids[i]->text);
      Type ty;
      if (b != bound.end()) {
        ty = b->second;
      } else {
        Node asType;
        asType.kind = NodeKind::TypeName;
        asType.text = c.kids[i]->text;
        asType.loc = c.kids[i]->loc;
        ty = types_.resolve(asType);
      }
      if (!ty) return false;
      args.push_back(ty);
    }
    return true;
  }

  // --- ranking generic overloads (ADR 0034, step 5) --------------------

  // Stand-in types for the type parameters of `sig`.
  std::map<std::string, Type> standIns(const sema::FuncSig &sig) {
    std::map<std::string, Type> bound;
    unsigned values = 0;
    for (const std::string &t : sig.typeParams) {
      // A value parameter, `k` in `simd f32 k`, stands for a value, one
      // per parameter, so `simd f32 k` is not an instance of `simd u8 k`.
      // 2^32 and up: no program spells such an extent, and a type that
      // lowers to it is still within MLIR's limits.
      if (llvm::is_contained(sig.valueParams, t)) {
        llvm::APInt v(kWidth, (uint64_t(1) << 32) + values++);
        bound[t] = IntType::get(&ctx_, v, v);
        valueStandIns_.insert(bound[t]);
        continue;
      }
      bound[t] = RecordType::get(&ctx_, t, {}, {});
      standIns_.insert(bound[t]);
    }
    return bound;
  }

  // Whether the parameter types of the generic `a` are an instance of
  // those of `b`: `[u8]` of `[t]`, `pair t t` of `pair a b`. `mapB` binds
  // b's type parameters to a's stand-ins.
  bool instanceOf(const sema::FuncSig &a, const sema::FuncSig &b,
                  std::map<std::string, Type> &mapB) {
    sema::FuncSig ai = a;
    ai.typeArgs = standIns(a);
    ai.result = Type();
    if (!sema::resolveSignature(ai, types_, diags_)) return false;
    std::vector<const Node *> vb = valueParamsOf(b);
    if (vb.size() != ai.params.size()) return false;
    for (size_t i = 0; i < vb.size(); ++i)
      if (vb[i]->kids.empty() || vb[i]->kids[0]->kind != NodeKind::Annot ||
          !types_.unify(*vb[i]->kids[0], ai.params[i].type, b.typeParams,
                        mapB))
        return false;
    // Deduction only binds b's type parameters; the types must also be
    // the same once they are bound.
    for (const std::string &t : b.typeParams)
      if (!mapB.count(t)) return false;
    sema::FuncSig bi = b;
    bi.typeArgs = mapB;
    bi.result = Type();
    if (!sema::resolveSignature(bi, types_, diags_)) return false;
    for (size_t i = 0; i < bi.params.size(); ++i)
      if (bi.params[i].type != ai.params[i].type) return false;
    return true;
  }

  // Whether the constraints of `a` entail those of `b`, with `mapB`
  // binding b's type parameters to a's stand-ins: each concept b names is
  // promised by a's constraints, through `include`, or else a's promised
  // requirements have every one of its requirements, and it states no law
  // or contract, which would need a proof.
  bool entails(const sema::FuncSig &a, const sema::FuncSig &b,
               const std::map<std::string, Type> &mapB) {
    auto savedArch = std::move(archetypes_);
    auto savedPromised = std::move(promised_);
    auto savedFns = std::move(promisedFns_);
    archetypes_.clear();
    promised_.clear();
      promisedArgs_.clear();
    promisedFns_.clear();
    std::map<std::string, Type> boundA = standIns(a);
    for (auto &[t, ty] : boundA) archetypes_[ty] = {t, {}, {}};
    bool ok = promiseConstraints(a, boundA);
    for (const syntax::NodePtr &p : b.item->kids[0]->kids) {
      const Node *pred = wherePredicate(*p);
      if (!pred || !ok) continue;
      std::vector<const Node *> cs, preds;
      constraintsOf(*pred, cs, &preds);
      for (const Node *c : cs) {
        std::vector<Type> args;
        ok = ok && constraintArgs(*c, mapB, args) &&
             entailed(c->kids[0]->text, args, 0);
      }
      // A predicate is entailed when a states it too (ADR 0035).
      for (const Node *q : preds) ok = ok && !predicateUnmet(*q, mapB);
    }
    archetypes_ = std::move(savedArch);
    promised_ = std::move(savedPromised);
    promisedFns_ = std::move(savedFns);
    return ok;
  }

  bool entailed(const std::string &cname, const std::vector<Type> &args,
                int depth) {
    std::string key = cname + "<" + spellTypes(args) + ">";
    if (promised_.count(key)) return true;
    auto c = concepts_.find(cname);
    if (c == concepts_.end() || depth > 16) return false;
    const Node &item = *c->second;
    std::map<std::string, Type> scope;
    size_t i = 0;
    for (const syntax::NodePtr &p : item.kids[0]->kids)
      if (sema::isTypeParam(*p) && i < args.size()) scope[p->text] = args[i++];
    std::vector<std::map<std::string, Type>> saved =
        types_.replaceTypeScopes({scope});
    bool ok = true;
    for (const syntax::NodePtr &r : item.kids[3]->kids) {
      if (!ok) break;
      if (r->kind == NodeKind::SigLemma) {
        ok = false;
      } else if (r->kind == NodeKind::SigInclude) {
        std::vector<Type> inner;
        for (const syntax::NodePtr &a : r->kids)
          if (Type t = types_.resolve(*a)) inner.push_back(t);
        types_.replaceTypeScopes(std::move(saved));
        ok = inner.size() == r->kids.size() &&
             entailed(r->text, inner, depth + 1);
        saved = types_.replaceTypeScopes({scope});
      } else if (r->kind == NodeKind::SigVal) {
        if (!r->kids[2]->kids.empty()) {
          ok = false;
          continue;
        }
        std::vector<Type> ptypes;
        const Node *cur = r->kids[0]->kids[1].get();
        for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get())
          ptypes.push_back(types_.resolve(*cur->kids[0]->kids[1]));
        Type result = types_.resolve(*cur);
        bool found = false;
        for (const sema::FuncSig *f : promisedFns_[r->text]) {
          bool same = f->params.size() == ptypes.size() && f->result == result;
          for (size_t k = 0; same && k < ptypes.size(); ++k)
            same = f->params[k].type == ptypes[k];
          found = found || same;
        }
        ok = found;
      }
    }
    types_.replaceTypeScopes(std::move(saved));
    return ok;
  }

  // 1 when the generic `a` is more specific than `b`, -1 when `b` is, and
  // 0 when neither is: first by parameter patterns, then by constraints.
  int moreSpecific(const sema::FuncSig &a, const sema::FuncSig &b) {
    std::string key = a.name + "|" + b.name;
    if (auto it = specificity_.find(key); it != specificity_.end())
      return it->second;
    std::map<std::string, Type> mapB, mapA;
    bool aInB = instanceOf(a, b, mapB), bInA = instanceOf(b, a, mapA);
    int result = 0;
    if (aInB && !bInA) {
      result = 1;
    } else if (bInA && !aInB) {
      result = -1;
    } else if (aInB && bInA) {
      bool ab = entails(a, b, mapB), ba = entails(b, a, mapA);
      result = ab && !ba ? 1 : ba && !ab ? -1 : 0;
    }
    specificity_[key] = result;
    specificity_[b.name + "|" + a.name] = -result;
    return result;
  }

  // Two generic overloads with the same parameter patterns and constraints
  // that entail each other could never be told apart: an error at the
  // second.
  void checkGenericOverloads() {
    for (auto &[name, symbols] : overloads_) {
      std::vector<const sema::FuncSig *> gs;
      for (const std::string &sym : symbols)
        if (const sema::FuncSig &f = sigs_.at(sym); f.isGeneric())
          gs.push_back(&f);
      std::sort(gs.begin(), gs.end(), [](auto *x, auto *y) {
        return std::make_pair(x->item->loc.line, x->item->loc.column) <
               std::make_pair(y->item->loc.line, y->item->loc.column);
      });
      for (size_t i = 0; i < gs.size(); ++i)
        for (size_t j = 0; j < i; ++j) {
          std::map<std::string, Type> m1, m2;
          if (instanceOf(*gs[i], *gs[j], m1) &&
              instanceOf(*gs[j], *gs[i], m2) && entails(*gs[i], *gs[j], m1) &&
              entails(*gs[j], *gs[i], m2)) {
            diags_.error(gs[i]->item->loc,
                         "'" + name + "' already has a generic overload "
                         "with these parameter types and constraints that "
                         "say the same, at line " +
                             std::to_string(gs[j]->item->loc.line) +
                             ", so no call could choose between them");
            break;
          }
        }
    }
  }

  // --- overloads told apart by preconditions (ADR 0034, step 6) --------

  // The `requires` clauses of `sig`, with its parameters renamed by
  // position, as text: two overloads' clauses compare equal when they say
  // the same of the same arguments.
  std::set<std::string> requiresOf(const sema::FuncSig &sig) {
    std::map<std::string, std::string> rename;
    for (size_t i = 0; i < sig.params.size(); ++i)
      rename[sig.params[i].name] = "#" + std::to_string(i);
    std::set<std::string> out;
    for (const syntax::NodePtr &c : sig.item->kids[2]->kids) {
      if (c->kind != NodeKind::Requires) continue;
      NodePtr copy = syntax::clone(*c->kids[0]);
      renameNames(*copy, rename, nullptr);
      if (copy->kind == NodeKind::Name)
        if (auto it = rename.find(copy->text); it != rename.end())
          copy->text = it->second;
      std::ostringstream os;
      syntax::dump(os, *copy);
      out.insert(os.str());
    }
    return out;
  }

  // Overloads with the same parameter types must be ordered by their
  // preconditions: each one's `requires` clauses include every clause of
  // the next. That is a proof that each precondition implies the next,
  // so the most specific proved at a call is well defined. They must also
  // return the same type.
  void checkPreconditionOverloads() {
    for (auto &[name, symbols] : overloads_) {
      // Grouped in the order the overloads are visited: mlir::Type has no
      // ordering, and pointer order would make the diagnostics' order vary.
      std::vector<std::pair<std::vector<Type>,
                            std::vector<const sema::FuncSig *>>>
          byTypes;
      for (const std::string &sym : symbols) {
        const sema::FuncSig &f = sigs_.at(sym);
        if (f.isGeneric()) continue;
        // Values are told apart by their types instead (Sema).
        if (f.item && f.item->kids[0]->kids.empty())
          continue;
        std::vector<Type> ts;
        for (const sema::Param &p : f.params) ts.push_back(p.type);
        auto it = std::find_if(byTypes.begin(), byTypes.end(),
                               [&](const auto &e) { return e.first == ts; });
        if (it == byTypes.end()) {
          byTypes.emplace_back(ts, std::vector<const sema::FuncSig *>{});
          it = std::prev(byTypes.end());
        }
        it->second.push_back(&f);
      }
      for (auto &[ts, group] : byTypes) {
        if (group.size() < 2) continue;
        std::sort(group.begin(), group.end(), [](auto *x, auto *y) {
          return std::make_pair(x->item->loc.line, x->item->loc.column) <
                 std::make_pair(y->item->loc.line, y->item->loc.column);
        });
        std::vector<std::pair<std::set<std::string>, const sema::FuncSig *>>
            ranked;
        bool ok = true;
        for (const sema::FuncSig *f : group) {
          std::set<std::string> req = requiresOf(*f);
          for (auto &[other, g] : ranked) {
            std::string at = " at line " + std::to_string(g->item->loc.line);
            if (f->result != g->result) {
              diags_.error(f->item->loc,
                           "'" + name + "' has an overload with these "
                           "parameter types" + at + " that returns " +
                           typeName(g->result) + "; overloads told apart by "
                           "their preconditions return the same type");
              ok = false;
            } else if (req == other) {
              diags_.error(f->item->loc,
                           "'" + name + "' already has an overload with "
                           "these parameter types and the same "
                           "preconditions" + at + ", so no call could "
                           "choose between them");
              ok = false;
            } else if (!std::includes(req.begin(), req.end(), other.begin(),
                                      other.end()) &&
                       !std::includes(other.begin(), other.end(), req.begin(),
                                      req.end()) &&
                       // A box's direct overloads, one per type, are not
                       // ordered among themselves: their preconditions,
                       // `holds_t`, exclude each other by the box's theory,
                       // so at most one is proved at a call.
                       !(hasFlag(*f->item, "box_direct") &&
                         hasFlag(*g->item, "box_direct"))) {
              diags_.error(f->item->loc,
                           "the preconditions of this overload of '" + name +
                           "' and the one" + at + " are not ordered: the "
                           "'requires' of one must include each 'requires' "
                           "of the other");
              ok = false;
            }
            if (!ok) break;
          }
          if (!ok) break;
          ranked.emplace_back(std::move(req), f);
        }
        if (!ok) continue;
        // Most specific first: the most clauses.
        std::stable_sort(ranked.begin(), ranked.end(), [](auto &x, auto &y) {
          return x.first.size() > y.first.size();
        });
        std::vector<std::string> order;
        for (auto &[req, f] : ranked) order.push_back(f->name);
        for (const std::string &sym : order) preconditionOrder_[sym] = order;
      }
    }
  }

  // Records that the constraints promise `cname` for `args`, with what it
  // includes, and the requirement functions they promise.
  void promise(const std::string &cname, const std::vector<Type> &args) {
    auto c = concepts_.find(cname);
    if (c == concepts_.end()) return;
    std::string key = cname + "<" + spellTypes(args) + ">";
    if (!promised_.insert(key).second) return;
    promisedArgs_[key] = {cname, args};
    const Node &item = *c->second;
    std::map<std::string, Type> scope;
    size_t i = 0;
    for (const syntax::NodePtr &p : item.kids[0]->kids)
      if (sema::isTypeParam(*p) && i < args.size()) scope[p->text] = args[i++];
    std::vector<std::map<std::string, Type>> saved =
        types_.replaceTypeScopes({scope});
    for (const syntax::NodePtr &r : item.kids[3]->kids) {
      if (r->kind == NodeKind::SigInclude) {
        std::vector<Type> inner;
        for (const syntax::NodePtr &a : r->kids)
          if (Type t = types_.resolve(*a)) inner.push_back(t);
        if (inner.size() == r->kids.size()) {
          types_.replaceTypeScopes(std::move(saved));
          promise(r->text, inner);
          saved = types_.replaceTypeScopes({scope});
        }
        continue;
      }
      if (r->kind != NodeKind::SigVal) continue;
      sema::FuncSig sig;
      sig.name = key + "." + r->text;
      sig.item = r.get();
      bool ok = true;
      const Node *cur = r->kids[0]->kids[1].get();
      for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get()) {
        const Node &d = *cur->kids[0];
        sema::Param param;
        param.name = d.text.empty() ? "_" : d.text;
        param.modifiers = d.kids[0]->text;
        param.loc = d.loc;
        param.type = types_.resolve(*d.kids[1]);
        param.regions = regionsOfFlags(d.flags);
        ok = ok && param.type;
        sig.params.push_back(std::move(param));
      }
      sig.result = types_.resolve(*cur);
      if (!ok || !sig.result) continue;
      // `borrowed(r)` of the concept's region r (ADR 0042, step 2).
      if (const Node *l = sema::findLender(*cur); l && l->flags == "region") {
        const Node &lent = *sema::findLentAnnot(*cur);
        sig.lentType = types_.resolveAnnot(lent);
        sig.lentModifiers = lent.kids[0]->text;
        sig.lentFromRegion = true;
        sig.resultRegions = {l->text};
      }
      // Two concepts may promise the same function.
      bool dup = false;
      for (const sema::FuncSig *other : promisedFns_[r->text]) {
        bool same = other->params.size() == sig.params.size() &&
                    other->result == sig.result;
        for (size_t k = 0; same && k < sig.params.size(); ++k)
          same = other->params[k].type == sig.params[k].type;
        dup = dup || same;
      }
      if (dup) continue;
      promisedSigs_.push_back(std::move(sig));
      promisedFns_[r->text].push_back(&promisedSigs_.back());
    }
    types_.replaceTypeScopes(std::move(saved));
  }

  // `Ord t`, as written, for each constraint of the type parameter `t`.
  std::string constraintsText(Type archetype) {
    const Archetype &a = archetypes_.at(archetype);
    if (a.constraints.empty()) return "'" + a.name + "', which has no constraints";
    std::string out;
    for (size_t i = 0; i < a.constraints.size(); ++i) {
      const Node &c = *a.constraints[i];
      std::string one = c.kids[0]->text;
      for (size_t k = 1; k < c.kids.size(); ++k) one += " " + c.kids[k]->text;
      out += (i ? " && " : "") + one;
    }
    return "'" + out + "'";
  }

  // Why a generic body cannot call `name` with arguments of the type
  // parameters' types `abstract`, with a concept that would promise it.
  // Empty when no argument has such a type and no concept requires `name`.
  std::string notPromised(const std::string &name,
                          const std::vector<Type> &abstract) {
    std::string suggestion;
    for (auto &[cname, item] : concepts_) {
      for (const syntax::NodePtr &r : item->kids[3]->kids)
        if (r->kind == NodeKind::SigVal && r->text == name) {
          suggestion = cname;
          break;
        }
      if (!suggestion.empty()) break;
    }
    if (abstract.empty() && suggestion.empty()) return "";
    std::string what = abstract.empty()
                           ? std::string("the constraints of this generic")
                           : constraintsText(abstract[0]);
    std::string out = "'" + name + "' is not promised by " + what;
    if (!suggestion.empty()) {
      std::string t = abstract.empty() ? "t" : archetypes_.at(abstract[0]).name;
      out += "; constrain '" + t + "' by a concept that requires it, such "
             "as '" + suggestion + " " + t + "'";
    }
    return out;
  }

  // The instance of a generic function for `bound`, made and queued on
  // first use. Null after an error.
  sema::FuncSig *genericInstance(const sema::FuncSig &generic,
                                 std::map<std::string, Type> bound,
                                 const Choice &choice = {}) {
    const std::vector<std::string> &params = generic.typeParams;
    std::string key = generic.name + "<";
    for (size_t i = 0; i < params.size(); ++i) {
      // A value parameter's argument, int{8..8}, is spelled 8.
      auto single = mlir::dyn_cast_or_null<IntType>(bound[params[i]]);
      bool value = single && single.getLo() == single.getHi() &&
                   llvm::is_contained(generic.valueParams, params[i]);
      key +=
          (i ? ", " : "") +
          (value ? llvm::toString(single.getLo().sextOrTrunc(kWidth), 10, true)
                 : typeName(bound[params[i]]));
    }
    // An instance made through adapters is its own instance.
    for (auto &[concept_key, adapter] : choice.adapterFor)
      key += ", " + concept_key.substr(0, concept_key.find('<')) + " = " +
             adapter;
    key += ">";
    auto it = sigs_.find(key);
    if (it == sigs_.end()) {
      sema::FuncSig inst = generic;
      inst.name = key;
      inst.typeArgs = bound;
      inst.result = Type();
      inst.adapted = choice.adapted;
      inst.adapterFor = choice.adapterFor;
      if (!sema::resolveSignature(inst, types_, diags_)) return nullptr;
      // A generic lambda's instance infers what it returns.
      if (!inst.result && !retAnnotOf(generic) &&
          llvm::StringRef(generic.name).starts_with("lambda@") &&
          !inferResult(inst, *generic.item))
        return nullptr;
      if (!inst.result && !retAnnotOf(generic)) {
        fail(*generic.item, "a generic function needs its return type for "
                            "now, as in 'let " + generic.name + " ... : T = "
                            "...'");
        return nullptr;
      }
      it = sigs_.emplace(key, std::move(inst)).first;
      pendingInstances_.push_back(key);
    }
    return &it->second;
  }

  // Binds the type arguments `f<u8, t = u16>` gives. False after an error.
  bool bindTypeArgs(const sema::FuncSig &generic, const Node *targs,
                    std::map<std::string, Type> &bound,
                    std::map<std::string, std::string> *named = nullptr) {
    const std::vector<std::string> &params = generic.typeParams;
    if (targs) {
      size_t next = 0;
      for (size_t i = 1; i < targs->kids.size(); ++i) {
        const Node &t = *targs->kids[i];
        std::string name;
        const Node *typeNode = &t;
        if (t.kind == NodeKind::NamedArg) {
          name = t.text;
          typeNode = t.kids[0].get();
          // `f<Eq = bitwise_eq>` names the adapter for a constraint.
          if (named && concepts_.count(name) &&
              typeNode->kind == NodeKind::Name) {
            (*named)[name] = typeNode->text;
            continue;
          }
          if (!llvm::is_contained(params, name)) {
            fail(t, "'" + generic.name + "' has no type parameter '" + name +
                        "'");
            return false;
          }
        } else {
          if (next >= params.size()) {
            fail(t, "'" + generic.name + "' takes " +
                        plural(params.size(), "type argument") +
                        ", given more");
            return false;
          }
          name = params[next++];
        }
        // `t = u8` parses its value as an expression: a bare name is a
        // type name there.
        Node asType;
        if (typeNode->kind == NodeKind::Name) {
          asType.kind = NodeKind::TypeName;
          asType.text = typeNode->text;
          asType.loc = typeNode->loc;
          typeNode = &asType;
        }
        Type ty = types_.resolve(*typeNode);
        if (!ty) return false;
        if (!bound.emplace(name, ty).second) {
          fail(t, "the type parameter '" + name + "' is given twice");
          return false;
        }
      }
    }
    return true;
  }

  // Whether a written type mentions a type parameter that is not bound.
  static bool mentionsUnbound(const Node &type,
                              const std::vector<std::string> &params,
                              const std::map<std::string, Type> &bound) {
    if (type.kind == NodeKind::TypeName && llvm::is_contained(params, type.text))
      return !bound.count(type.text);
    for (const syntax::NodePtr &k : type.kids)
      if (k && mentionsUnbound(*k, params, bound)) return true;
    return false;
  }

  // Why an argument's type does not match its parameter's written type.
  std::string clashMessage(const Node &annot, Type actual,
                           const std::map<std::string, Type> &bound) {
    std::map<std::string, Type> alone;
    std::vector<std::string> names;
    for (auto &[name, t] : bound) names.push_back(name);
    if (types_.unify(annot, actual, names, alone))
      for (auto &[name, t] : alone)
        if (bound.count(name) && bound.at(name) != t)
          return "'" + name + "' is already " + typeName(bound.at(name)) +
                 ", but this makes it " + typeName(t);
    return "it does not match its parameter's type";
  }

  static bool writes(const sema::Param &p) {
    return sema::hasModifier(p.modifiers, "out") ||
           sema::hasModifier(p.modifiers, "inout");
  }

  // Whether a buffer is, or views, read-only constant data.
  static bool isConstantData(Value v) {
    while (auto s = v.getDefiningOp<SliceOp>()) v = s.getBuffer();
    return v.getDefiningOp<ConstArrayOp>() != nullptr ||
           v.getDefiningOp<EmbedOp>() != nullptr;
  }

  R emitCall(const Node &n, const sema::FuncSig &sig,
             llvm::ArrayRef<Value> operands) {
    llvm::SmallVector<Type> results;
    if (!isUnit(sig.result)) results.push_back(sig.result);
    std::vector<size_t> through = threaded(sig);
    for (size_t i : through) results.push_back(sig.params[i].type);
    auto call = create<mlir::func::CallOp>(loc(n), sig.name, results,
                                              operands);
    if (options_.collect && !costSymbol_.empty())
      options_.collect->calls[costSymbol_].insert(sig.name);
    threadedResults_.clear();
    for (size_t k = 0; k < through.size(); ++k)
      threadedResults_.push_back(
          call.getResult(results.size() - through.size() + k));
    if (unsafeAt_ == &n) call->setAttr("pia.unsafe", b_.getUnitAttr());
    // A call a contract makes, such as `g a` in `ensures result = g a`,
    // never runs, so a callee's inferred cost leaves it out, as a cost
    // clause on the function itself does (#1202).
    if (contract_)
      call->setAttr("pia.in_contract", b_.getUnitAttr());
    if (!costs_.empty() && !contract_ && !ghost_ &&
        !countCall(n, sig, operands, call))
      return std::nullopt;
    // A call left open between overloads told apart by their
    // preconditions: the verifier chooses (verify::resolveOverloads).
    if (openCandidates_ && sig.name == openFor_) {
      call->setAttr("pia.overload_candidates", openCandidates_);
      openCandidates_ = {};
    }
    if (isUnit(sig.result)) return unit();
    return TV{call.getResult(0), sig.result};
  }

  // The parameters whose final values a call hands back: `inout` or `out`
  // ones that are not buffers. A buffer is written in place; a scalar or a
  // record is an SSA value, so the callee returns its new value after its
  // result, and the caller rebinds its variable to it.
  static std::vector<size_t> threaded(const sema::FuncSig &sig) {
    std::vector<size_t> out;
    for (size_t i = 0; i < sig.params.size(); ++i) {
      const sema::Param &p = sig.params[i];
      if ((sema::hasModifier(p.modifiers, "inout") ||
           sema::hasModifier(p.modifiers, "out")) &&
          p.type && !mlir::isa<ArrayType, SliceType>(p.type))
        out.push_back(i);
    }
    return out;
  }

  // `<`, `<=`, `>` and `>=` on records call `lt_<name>` and the rest,
  // which `@derive(ord)` makes (ADR 0064, section 4).
  R genRecordOrder(const Node &n, const std::string &op, TV a, TV c) {
    auto rt = mlir::dyn_cast<RecordType>(a.type);
    if (!rt || a.type != c.type)
      return fail(n, "'" + op + "' compares two values of one type, found " +
                         typeName(a.type) + " and " + typeName(c.type));
    std::string name = rt.getName().str();
    const sema::FuncSig *sig = recordOpSig(op, rt);
    if (!sig)
      return fail(n, "'" + op + "' is not defined on " + name +
                         "; add @derive(ord) to '" + name + "'");
    if (sig->params.size() != 2 || sig->params[0].type != a.type ||
        sig->params[1].type != a.type || sig->result != boolType())
      return fail(n, "'" + recordOpName(op, name) + "' must take two " + name +
                         " values and return bool");
    return emitCall(n, *sig, {a.value, c.value});
  }

  // `+` and `-` between two values of a record type, and `*`, `/` and `%`
  // of one by its underlying type, call `add_<name>` and the rest, which
  // `@derive(add)` and `@derive(scale)` make (ADR 0064, section 4). The
  // function's precondition is where overflow is a goal.
  R genRecordArith(const Node &n, const std::string &op, TV a, TV c) {
    auto rt = mlir::dyn_cast<RecordType>(a.type);
    if (!rt) {
      std::string other = typeName(c.type);
      return fail(n, "'" + op + "' is not defined with " + typeName(a.type) +
                         " on the left and " + other + " on the right; a " +
                         "derived operator takes the " + other + " first");
    }
    std::string name = rt.getName().str();
    const sema::FuncSig *sig = recordOpSig(op, rt);
    if (!sig) {
      std::string derive = op == "+" || op == "-"                ? "add"
                           : op == "*" || op == "/" || op == "%" ? "scale"
                                                                 : "";
      if (derive.empty())
        return fail(n, "'" + op + "' is not defined on " + name);
      return fail(n, "'" + op + "' is not defined on " + name +
                         "; add @derive(" + derive + ") to '" + name + "'");
    }
    if (sig->params.size() != 2 || sig->params[0].type != a.type ||
        sig->params[1].type != c.type)
      return fail(n,
                  "'" + op + "' on " + name + " takes " +
                      (sig->params.size() == 2 ? typeName(sig->params[1].type)
                                               : std::string("one value")) +
                      " on the right, found " + typeName(c.type));
    return emitCall(n, *sig, {a.value, c.value});
  }

  // `=` and `<>` on records call `eq_<name>`, which `@derive(eq)` makes.
  R genRecordEq(const Node &n, const std::string &op, TV a,
                const Node &lhsNode, TV c, const Node &rhsNode) {
    if (op != "=" && op != "<>")
      return genRecordOrder(n, op, a, c);
    auto rt = mlir::dyn_cast<RecordType>(a.type);
    if (!rt || a.type != c.type)
      return fail(n, "'" + op + "' compares two values of one record type, "
                     "found " + typeName(a.type) + " and " + typeName(c.type));
    std::string name = rt.getName().str();
    auto it = sigs_.find("eq_" + name);
    // In a contract, `=` without an `eq_` is equality of the values
    // themselves, which every type has: a generic contract that compares
    // values of a type parameter means the same in each instance as at the
    // definition, where it was accepted.
    if (it == sigs_.end() && contract_) {
      Location l = loc(n);
      bool frame = n.flags == "state_frame";
      Value eq = sameValue(l, a.value, c.value, a.type, frame);
      // A state's frame, `s = old s` (sema::rewriteState), says nothing of
      // a field that has no equality here.
      if (!eq && frame)
        return TV{boolConst(l, true), boolType()};
      if (!eq)
        return fail(n, "comparing values of type " + name + " with '" + op +
                           "' in a contract is not supported yet: a field's "
                           "type has no equality there");
      if (op == "<>")
        eq = create<mlir::arith::XOrIOp>(l, eq, boolConst(l, true));
      return TV{eq, boolType()};
    }
    if (it == sigs_.end())
      return fail(n, "comparing records of type " + name + " with '" + op +
                         "' needs 'eq_" + name + "'; add @derive(eq) to '" +
                         name + "'");
    const sema::FuncSig &sig = it->second;
    if (sig.params.size() != 2 || sig.params[0].type != a.type ||
        sig.params[1].type != a.type || sig.result != boolType())
      return fail(n, "'eq_" + name + "' must take two " + name +
                         " values and return bool");
    (void)lhsNode;
    (void)rhsNode;
    R eq = emitCall(n, sig, {a.value, c.value});
    if (!eq || op == "=") return eq;
    Location l = loc(n);
    Value v = create<mlir::arith::XOrIOp>(l, eq->value, boolConst(l, true));
    return TV{v, boolType()};
  }

  // `=` on two arrays or slices in a contract: the same length and the
  // same element at every index, as
  // `len a = len b && forall (k in 0..len a). a.[k] = b.[k]`.
  R genBufferEq(const Node &n, const std::string &op, TV a, TV c) {
    syntax::SourceLoc at = n.loc;
    unsigned k = matchCounter_++;
    std::string an = "#eqa" + std::to_string(k), cn = "#eqb" + std::to_string(k),
                kn = "#eqk" + std::to_string(k);
    auto name = [&](const std::string &s) {
      return syntax::makeNode(NodeKind::Name, at, s);
    };
    auto len = [&](const std::string &s) {
      auto app = syntax::makeNode(NodeKind::Apply, at);
      app->add(name("len"));
      app->add(name(s));
      return app;
    };
    auto index = [&](const std::string &s) {
      auto ix = syntax::makeNode(NodeKind::Index, at);
      ix->add(name(s));
      ix->add(name(kn));
      return ix;
    };
    auto range = syntax::makeNode(NodeKind::Range, at);
    range->add(syntax::makeNode(NodeKind::IntLit, at, "0"));
    range->add(len(an));
    auto binder = syntax::makeNode(NodeKind::RangeBinder, at, kn);
    binder->add(std::move(range));
    auto same = syntax::makeNode(NodeKind::Binary, at, "=");
    same->add(index(an));
    same->add(index(cn));
    auto all = syntax::makeNode(NodeKind::Quantifier, at, "forall");
    all->add(std::move(binder));
    all->add(std::move(same));
    syntax::NodePtr pred = std::move(all);
    if (mlir::isa<SliceType>(a.type)) {
      auto lens = syntax::makeNode(NodeKind::Binary, at, "=");
      lens->add(len(an));
      lens->add(len(cn));
      auto both = syntax::makeNode(NodeKind::Binary, at, "&&");
      both->add(std::move(lens));
      both->add(std::move(pred));
      pred = std::move(both);
    }
    const Node &ref = *pred;
    matchTrees_.push_back(std::move(pred));
    pushScope();
    bind(an, a.value, a.type, false);
    bind(cn, c.value, c.type, false);
    R r = genExpr(ref, boolType());
    popScope();
    if (!r || op == "=") return r;
    Location l = loc(n);
    return TV{create<mlir::arith::XOrIOp>(l, r->value, boolConst(l, true)),
              boolType()};
  }

  // Whether `a` and `b`, of type `t`, are the same value: integers and
  // bools compare, records field by field, and variants by tag and then by
  // the payload of the constructor they hold. Null when some part of `t`
  // has no such equality (a buffer).
  // `frame` is for a state's frame, `s = old s`: a field with no equality
  // here, such as a slice, says nothing, so the fields that have one still
  // carry across a call that only reads the state.
  Value sameValue(Location l, Value a, Value b, Type t, bool frame = false) {
    // A type parameter's stand-in has no fields, so field by field it would
    // always equal itself: in a generic's proof its values are equal only
    // when they are the same element of its sort (ADR 0043).
    if (checking_ && standIns_.contains(t)) return standInEq(l, a, b, t);
    if (mlir::isa<IntType>(t)) return cmp(l, CmpPredicate::eq, a, b);
    if (isFloat(t))
      return create<mlir::arith::CmpFOp>(l, mlir::arith::CmpFPredicate::OEQ, a,
                                         b);
    if (mlir::isa<UnboundedIntType, RealType, SortType>(t))
      return create<ExactCmpOp>(l, b_.getI1Type(),
                                CmpPredicateAttr::get(&ctx_, CmpPredicate::eq),
                                a, b);
    if (isBool(t))
      return create<mlir::arith::CmpIOp>(l, mlir::arith::CmpIPredicate::eq,
                                         a, b);
    if (mlir::isa<RecType>(t)) return create<RecEqOp>(l, a, b);
    auto rt = mlir::dyn_cast<RecordType>(t);
    if (!rt) return Value();
    auto field = [&](Value v, llvm::StringRef name, Type ft) -> Value {
      return create<FieldOp>(l, ft, v, b_.getStringAttr(name));
    };
    if (types_.isVariant(t)) {
      Type tt = rt.getFieldTypes()[*rt.fieldIndex("tag")];
      Value ta = field(a, "tag", tt), tb = field(b, "tag", tt);
      Value all = cmp(l, CmpPredicate::eq, ta, tb);
      for (const sema::Ctor *c : types_.ctorsOf(t)) {
        if (!c->payload) continue;
        Value same =
            sameValue(l, field(a, c->name, c->payload),
                      field(b, c->name, c->payload), c->payload, frame);
        if (!same && frame)
          same = boolConst(l, true);
        if (!same) return Value();
        Value k = create<ConstantOp>(
            l, tt,
            b_.getIntegerAttr(b_.getIntegerType(kWidth),
                              llvm::APInt(kWidth, c->tag)));
        Value holds = cmp(l, CmpPredicate::eq, ta, k);
        all = create<mlir::arith::AndIOp>(l, all, implies(l, holds, same));
      }
      return all;
    }
    Value all = boolConst(l, true);
    for (auto [name, ft] : llvm::zip(rt.getFieldNames(), rt.getFieldTypes())) {
      Value same = sameValue(l, field(a, name.getValue(), ft),
                             field(b, name.getValue(), ft), ft, frame);
      if (!same && frame)
        continue;
      if (!same) return Value();
      all = create<mlir::arith::AndIOp>(l, all, same);
    }
    return all;
  }

  Type elementType(Type buffer) {
    if (auto a = mlir::dyn_cast<ArrayType>(buffer)) return a.getElementType();
    if (auto s = mlir::dyn_cast<SliceType>(buffer)) return s.getElementType();
    return {};
  }

  // The index of `xs.[i]`, as an `index` value.
  std::optional<Value> genIndexValue(const Node &index) {
    if (index.kind == NodeKind::Range) {
      fail(index, "a slice 'xs.[a .. b]' is a view to read or pass on; "
                  "write through one inside a function that takes it 'out'");
      return std::nullopt;
    }
    R i = genExpr(index, types_.usize());
    if (!i) return std::nullopt;
    if (!mlir::isa<IntType>(i->type)) {
      fail(index, "an index must be an integer, found " + typeName(i->type));
      return std::nullopt;
    }
    return toIndex(loc(index), i->value);
  }

  // `Pia.Mem.Map.ref<v>`: the proxy a container's `index` lends for one
  // of its values (ADR 0103, section 4).
  static bool isRefType(Type t) {
    auto rt = mlir::dyn_cast_or_null<RecordType>(t);
    if (!rt)
      return false;
    llvm::StringRef name = rt.getName();
    return name == "Pia.Mem.Map.ref" || name.starts_with("Pia.Mem.Map.ref<");
  }

  // `Pia.Mem.Map.spot`: where a container's `entry m k ?` found k, or made
  // room for it (ADR 0103, "Upsert with entry").
  static bool isSpotType(Type t) {
    auto rt = mlir::dyn_cast_or_null<RecordType>(t);
    return rt && rt.getName() == "Pia.Mem.Map.spot";
  }

  // A spot bound here from `entry m k ?`, which reads and writes through
  // its container.
  BindingPtr boundSpot(const Node &at, Type t) {
    if (!isSpotType(t) || at.kind != NodeKind::Name || !at.flags.empty())
      return nullptr;
    BindingPtr b = lookup(at.text);
    return b && b->refMap ? b : nullptr;
  }

  // `m` and `k` when `n` is `entry m k ?`, `insert m k v ?`, or either
  // through a path such as `M.entry m k ?`: both give k's spot, which
  // `e <- v` writes with `put_at`. By the time a `let` binds it, genTry
  // has replaced the `?` with the payload of its hidden result,
  // `#payload #tryN Ok`.
  std::optional<std::pair<const Node *, const Node *>>
  entryCall(const Node &n) {
    const Node *t = &n;
    if (n.kind == NodeKind::Apply && n.kids.size() == 3 &&
        n.kids[0]->text == "#payload" && n.kids[2]->text == "Ok")
      if (auto it = tryNodes_.find(n.kids[1]->text); it != tryNodes_.end())
        t = it->second;
    if (t->kind != NodeKind::Try || t->kids.empty())
      return std::nullopt;
    const Node &call = *t->kids[0];
    if (call.kind != NodeKind::Apply ||
        (call.kids.size() != 3 && call.kids.size() != 4))
      return std::nullopt;
    // `entry`, or a path to it such as `Pia.Mem.HashMap.entry`: one
    // dotted name once resolved, or fields of a name before. A map's
    // `insert` takes the value too; a set's, with none, gives a bool.
    const Node *fn = call.kids[0].get();
    llvm::StringRef name = fn->text;
    llvm::StringRef want = call.kids.size() == 3 ? "entry" : "insert";
    if (!(name == want || name.ends_with(("." + want).str())) ||
        !fn->flags.empty())
      return std::nullopt;
    while (fn->kind == NodeKind::Field && fn->kids.size() == 1)
      fn = fn->kids[0].get();
    if (fn->kind != NodeKind::Name)
      return std::nullopt;
    return std::make_pair(call.kids[1].get(), call.kids[2].get());
  }

  // Which call made the spot that entryCall found in `n`, for an error to
  // name: "entry" or "insert", or with `whole`, "entry m k" or
  // "insert m k v".
  std::string spotMaker(const Node &n, bool whole) {
    if (n.kind == NodeKind::Field) // element 0 of an insert's tuple
      return whole ? "insert m k v" : "insert";
    const Node *t = &n;
    if (n.kind == NodeKind::Apply && n.kids.size() == 3 &&
        n.kids[0]->text == "#payload")
      if (auto it = tryNodes_.find(n.kids[1]->text); it != tryNodes_.end())
        t = it->second;
    if (t->kind == NodeKind::Try && !t->kids.empty() &&
        t->kids[0]->kids.size() == 4)
      return whole ? "insert m k v" : "insert";
    return whole ? "entry m k" : "entry";
  }

  // The value a ref lends: its slot's one cell, which the type's invariant
  // keeps in bounds. A ref reads through wherever a value is wanted. A ref
  // bound here from `m.[k]` is read with the container's `read m k r.at`
  // instead, whose contract ties the value to the container's model; a
  // slot's elements are not tied to it (ADR 0103, section 3).
  R readRef(const Node &at, const TV &r) {
    if (at.kind == NodeKind::Name && at.flags.empty())
      if (BindingPtr b = lookup(at.text); b && b->refMap) {
        BindingPtr m = lookup(b->refMap->text);
        std::string from = m ? moduleOf(m->type) : "";
        std::string fn = from.empty() ? "read" : from + ".read";
        if (m && !overloadSet(fn).empty()) {
          syntax::NodePtr pos = syntax::makeNode(NodeKind::Field, at.loc, "at");
          pos->add(syntax::makeNode(NodeKind::Name, at.loc, b->name));
          const Node &posNode = *keep(std::move(pos));
          return genExpr(synthCall(at, fn, {b->refMap, b->refKey, &posNode}),
                         Type());
        }
      }
    // A spot has no slot of its own to read: only its container's `read`
    // reads through it.
    if (!isRefType(r.type))
      return fail(at, "'" + at.text +
                          "' is a spot, and its container has no 'read' to "
                          "read its value through it; '" +
                          at.text + ".found' says whether the key was there");
    return readThrough(loc(at), r);
  }

  TV readThrough(Location l, const TV &r) {
    auto rt = mlir::cast<RecordType>(r.type);
    Type st = rt.getFieldTypes()[*rt.fieldIndex("slot")];
    Value slot = create<FieldOp>(l, st, r.value, "slot");
    Type elem = elementType(st);
    Value zero = create<mlir::arith::ConstantIndexOp>(l, 0);
    return TV{create<LoadOp>(l, elem, slot, zero), elem};
  }

  R throughRef(const Node &at, const TV &v) {
    return isRefType(v.type) || boundSpot(at, v.type) ? readRef(at, v) : R(v);
  }

  // `f a b ...` at `at`, a call that a construct such as `m.[k]` means.
  const Node &synthCall(const Node &at, const std::string &fn,
                        const std::vector<const Node *> &args) {
    syntax::NodePtr call = syntax::makeNode(NodeKind::Apply, at.loc);
    call->add(syntax::makeNode(NodeKind::Name, at.loc, fn));
    for (const Node *a : args)
      call->add(syntax::clone(*a));
    return *keep(std::move(call));
  }

  // A key `m.[k]` passes to both `index` and `set`, so evaluated twice: a
  // literal, or a name that cannot change, or a field of one.
  bool stableKey(const Node &k) {
    if (isLiteral(k) || k.kind == NodeKind::BoolLit)
      return true;
    if (k.kind == NodeKind::Field && !k.kids.empty())
      return stableKey(*k.kids[0]);
    if (k.kind != NodeKind::Name || !k.flags.empty())
      return false;
    BindingPtr b = lookup(k.text);
    return b && !b->isMutable && !(b->isParam && writableValue(*b));
  }

  // `m.[k]` on a container (ADR 0103, section 4): `let r = m.[k]` calls
  // `index` from the module that defines the container's type, which
  // lends a ref; read as a value, it calls that module's `value`, which
  // reads it in one search. Nothing when `m` is not a named record.
  std::optional<R> genContainerIndex(const Node &n, bool wantRef) {
    const Node &obj = *n.kids[0];
    if (obj.kind != NodeKind::Name || !obj.flags.empty() ||
        n.kids[1]->kind == NodeKind::Range)
      return std::nullopt;
    BindingPtr b = lookup(obj.text);
    if (!b)
      return std::nullopt;
    auto rt = mlir::dyn_cast<RecordType>(b->type);
    if (!rt || isRefType(rt))
      return std::nullopt;
    std::string from = moduleOf(rt);
    std::string what = wantRef ? "index" : "value";
    std::string fn = from.empty() ? what : from + "." + what;
    if (overloadSet(fn).empty())
      return R(fail(n, typeName(rt) + " cannot be indexed: '" + fn +
                           "' is not defined, which the Indexable concept "
                           "needs (ADR 0103)"));
    const Node &call = synthCall(n, fn, {&obj, n.kids[1].get()});
    R c = genExpr(call, Type());
    if (!c)
      return c;
    passLenders(n, call);
    return c;
  }

  // `r <- y` for `let r = m.[k]`, and `m.[k] <- y`: a call of the
  // container's `set m k r.at y`, which writes the slot `index` found with
  // no second search, and whose contract says what the container holds
  // after it. A write through the slot alone would not reach the
  // container's model (#824).
  R genRefWrite(const Node &n, const Node &mapNode, const Node &keyNode,
                const std::string &ref) {
    BindingPtr m = lookup(mapNode.text);
    if (!m)
      return fail(mapNode, "unknown name '" + mapNode.text + "'");
    std::string from = moduleOf(m->type);
    std::string fn = from.empty() ? "set" : from + ".set";
    if (overloadSet(fn).empty())
      return fail(n, typeName(m->type) + " lends refs but defines no '" + fn +
                         "' to write them (ADR 0103)");
    syntax::NodePtr at = syntax::makeNode(NodeKind::Field, n.loc, "at");
    at->add(syntax::makeNode(NodeKind::Name, n.loc, ref));
    const Node &atNode = *keep(std::move(at));
    const Node &call =
        synthCall(n, fn, {&mapNode, &keyNode, &atNode, n.kids[1].get()});
    return genExpr(call, Type());
  }

  // `e <- y` for `let e = entry m k ?`: a call of the container's
  // `put_at m k e y`, which fills the slot `entry` found or made, with no
  // second search and no allocation.
  R genSpotWrite(const Node &n, const Binding &e) {
    BindingPtr m = lookup(e.refMap->text);
    if (!m)
      return fail(*e.refMap, "unknown name '" + e.refMap->text + "'");
    std::string from = moduleOf(m->type);
    std::string fn = from.empty() ? "put_at" : from + ".put_at";
    if (overloadSet(fn).empty())
      return fail(n, typeName(m->type) + " has 'entry' but no '" + fn +
                         "' to write its spots (ADR 0103)");
    const Node &call = synthCall(
        n, fn, {e.refMap, e.refKey, n.kids[0].get(), n.kids[1].get()});
    return genExpr(call, Type());
  }

  // `m.[k] <- y`: the ref `index` lends, written at once.
  R genIndexWrite(const Node &n) {
    const Node &place = *n.kids[0];
    if (!stableKey(*place.kids[1]))
      return fail(*place.kids[1],
                  "the key of 'm.[k] <- v' is passed to both 'index' and "
                  "'set'; bind it first, as in 'let k = ... in m.[k] <- v'");
    std::optional<R> r = genContainerIndex(place, true);
    if (!*r)
      return std::nullopt;
    if (!isRefType((*r)->type))
      return fail(n, "an element of " +
                         typeName(lookup(place.kids[0]->text)->type) +
                         " is read-only: writing it would change its hash, "
                         "and so its slot; take it and insert the new one "
                         "(ADR 0103)");
    std::string name = "#ref" + std::to_string(refCount_++);
    pushScope();
    BindingPtr b = bind(name, (*r)->value, (*r)->type, false);
    b->lenders = lendersOf(place);
    R w = genRefWrite(n, *place.kids[0], *place.kids[1], name);
    popScope();
    return w;
  }

  R genIndex(const Node &n) {
    if (std::optional<R> c = genContainerIndex(n, refLet_ == &n))
      return *c;
    R buf = genExpr(*n.kids[0], Type());
    if (!buf) return buf;
    unconsume(*n.kids[0]);
    Type elem = elementType(buf->type);
    if (!elem)
      return fail(*n.kids[0], "only arrays and slices can be indexed, found " +
                                  typeName(buf->type));
    if (n.kids[1]->kind == NodeKind::Range) {
      // `xs.[a .. b]`: a view of elements [a, b). A missing end is the
      // buffer's own, `xs.[a ..]` is `xs.[a .. len xs]` and `xs.[.. b]` is
      // `xs.[0 .. b]`, with no bounds goal on it (ADR 0105, section 1).
      const Node &range = *n.kids[1];
      Location rl = loc(range);
      std::optional<Value> lo =
          range.kids[0]->kind == NodeKind::None
              ? std::optional<Value>(
                    create<mlir::arith::ConstantIndexOp>(rl, 0))
              : genIndexValue(*range.kids[0]);
      if (!lo) return std::nullopt;
      std::optional<Value> hi = range.kids[1]->kind == NodeKind::None
                                    ? std::optional<Value>(create<LenOp>(
                                          rl, b_.getIndexType(), buf->value))
                                    : genIndexValue(*range.kids[1]);
      if (!hi) return std::nullopt;
      Type t = SliceType::get(&ctx_, elem);
      Value v = create<SliceOp>(loc(n), t, buf->value, *lo, *hi);
      return TV{v, t};
    }
    std::optional<Value> idx;
    // `xs.[k]` of an array over a range reads its cell `k - r.lo`, which
    // the bounds goal keeps within it (ADR 0086).
    BindingPtr ranged =
        n.kids[0]->kind == NodeKind::Name ? lookup(n.kids[0]->text) : nullptr;
    if (ranged && ranged->over) {
      R k = genExpr(*n.kids[1], types_.usize());
      if (!k)
        return std::nullopt;
      R ku = coerce(*k, types_.usize(), *n.kids[1]);
      if (!ku)
        return std::nullopt;
      Location il = loc(*n.kids[1]);
      Value lo = create<FieldOp>(il, types_.usize(), ranged->over->value, "lo");
      if (!contract_ && !ghost_) {
        auto inRange = create<contract::AssertOp>(
            il, cmp(il, CmpPredicate::ge, ku->value, lo));
        inRange->setAttr("pia.claim",
                         b_.getStringAttr("the position is in '" +
                                          ranged->over->name + "'"));
      }
      // The position goal above keeps the subtraction exact.
      idx = toIndex(il, exactWrap(create<SubOp>(
                            il, types_.usize(), ku->value, lo,
                            OverflowModeAttr::get(&ctx_, OverflowMode::wrap))));
    } else {
      idx = genIndexValue(*n.kids[1]);
    }
    if (!idx) return std::nullopt;
    if (spread_ && n.kids[0]->kind == NodeKind::Name)
      if (BindingPtr b = lookup(n.kids[0]->text))
        if (!ownedHere(n, b, *idx, false))
          return std::nullopt;
    Value v = create<LoadOp>(loc(n), elem, buf->value, *idx);
    if (!contract_ && !ghost_ && ownsSlices(elem))
      noteMoveOut(n, buf->value, *idx, v, elem);
    else if (!contract_ && !ghost_ && (isLinear(elem) || hasDrop(elem)) &&
             !launchItem_)
      noteMoveOutOwner(n, buf->value, *idx, v, elem);
    return TV{v, elem};
  }

  // `xs.[i]` read as a value moves the element out when it is linear or
  // has a drop and holds no slices (#1210, #1227). Its slot keeps its
  // bits, so the store that marks it is of the value read, and the
  // verifier keeps which slots are empty: the read requires the slot
  // full and leaves it empty, as `moved xs.[i]` says in a contract. A
  // read that turns out to be a borrow undoes it (`keepElement`).
  void noteMoveOutOwner(const Node &n, Value buf, Value idx, Value v,
                        Type elem) {
    const Node &place = *n.kids[0];
    if (!writable(place) && !writablePath(place)) {
      copiedOwner_[&n] = {n.loc, elem};
      return;
    }
    auto store = create<StoreOp>(loc(n), v, buf, idx);
    store->setAttr("pia.moved_out", b_.getUnitAttr());
    movedOut_[&n] = store;
  }

  // `xs.[i]` read as a value moves the element out when it owns slices,
  // as a box does (ADR 0048, section 6): the element left behind keeps
  // empty slices, so it owns nothing and its old slots are the moved
  // value's alone. The emptying store is spec-only; codegen erases it. A
  // read that turns out to be a borrow, `xs.[i].slot`, undoes it
  // (`unconsume`).
  void noteMoveOut(const Node &n, Value buf, Value idx, Value v, Type elem) {
    const Node &place = *n.kids[0];
    if (!writable(place) && !writablePath(place)) {
      copiedOut_[&n] = n.loc;
      return;
    }
    Location l = loc(n);
    auto store = create<StoreOp>(l, emptied(l, v, elem), buf, idx);
    store->setAttr("pia.moved_out", b_.getUnitAttr());
    movedOut_[&n] = store;
  }

  // `v` with every slice it holds, directly or in a field, empty.
  Value emptied(Location l, Value v, Type t) {
    if (mlir::isa<SliceType>(t)) {
      Value zero = create<mlir::arith::ConstantIndexOp>(l, 0);
      // An empty view at 0 is within any slice, whose length is never
      // negative: no goal (#961).
      auto empty = create<SliceOp>(l, t, v, zero, zero);
      empty->setAttr("pia.emptied", b_.getUnitAttr());
      return empty;
    }
    auto rt = mlir::dyn_cast<RecordType>(t);
    if (!rt || types_.isVariant(rt) || !holdsSlice(t))
      return v;
    llvm::SmallVector<Value> fields;
    for (auto [ft, name] : llvm::zip(rt.getFieldTypes(), rt.getFieldNames()))
      fields.push_back(emptied(l, create<FieldOp>(l, ft, v, name), ft));
    return create<RecordOp>(l, rt, fields);
  }

  static bool holdsSlice(Type t) {
    if (mlir::isa<SliceType>(t))
      return true;
    if (auto rt = mlir::dyn_cast<RecordType>(t))
      return llvm::any_of(rt.getFieldTypes(), holdsSlice);
    return false;
  }

  // An element read only to be borrowed was not moved out: erase the
  // emptying store and what fed it.
  void keepElement(const Node &n) {
    copiedOut_.erase(&n);
    copiedOwner_.erase(&n);
    if (auto r = elementRoots_.find(&n); r != elementRoots_.end()) {
      addLenders(lent_[&n], {r->second});
      elementRoots_.erase(r);
    }
    auto m = movedOut_.find(&n);
    if (m == movedOut_.end())
      return;
    mlir::Operation *store = m->second;
    movedOut_.erase(m);
    // The store, then each record, field read, view and constant made
    // only for it, once nothing else uses it.
    llvm::SmallVector<mlir::Operation *> work{store};
    llvm::SmallPtrSet<mlir::Operation *, 8> erased;
    while (!work.empty()) {
      mlir::Operation *op = work.pop_back_val();
      if (erased.count(op) || !op->use_empty())
        continue;
      llvm::SmallVector<mlir::Operation *> feeds;
      for (Value o : op->getOperands())
        if (mlir::Operation *d = o.getDefiningOp();
            d &&
            mlir::isa<RecordOp, FieldOp, SliceOp, mlir::arith::ConstantIndexOp>(
                d))
          feeds.push_back(d);
      erased.insert(op);
      op->erase();
      for (mlir::Operation *d : feeds)
        if (!erased.count(d))
          work.push_back(d);
    }
  }

  // `[e for i < n]` (ADR 0088, section 5): in a specification, the array
  // of the expected type whose element i is e, for each i below n, which
  // is its length. It is the array literal of its n elements, with each
  // `i` a literal, so the prover sees each element's value directly.
  R genArrayFor(const Node &n, Type expected) {
    if (!contract_ && !ghost_)
      return fail(n, "'[e for i < n]' builds an array in a specification "
                     "only: a spec function, a contract or a lemma");
    auto arr = mlir::dyn_cast_or_null<ArrayType>(expected);
    if (!arr)
      return fail(n, "'[e for " + n.text +
                         " < n]' needs its type from the "
                         "context, as in 'let spec f (a : [u8; 4]) : [u8; 4] = "
                         "[a.[i] + 1 for i < 4]'");
    uint64_t length = arr.getLength();
    R bound = genExpr(*n.kids[1], types_.usize());
    if (!bound)
      return bound;
    auto c = bound->value.getDefiningOp<ConstantOp>();
    if (!c || c.getValue() != length)
      return fail(*n.kids[1], "the length of '[e for " + n.text +
                                  " < n]' must be the "
                                  "array's, " +
                                  std::to_string(length) +
                                  ", as a literal or a value parameter");
    if (length > 1024)
      return fail(n, "'[e for " + n.text +
                         " < n]' takes at most 1024 "
                         "elements for now");
    auto list = syntax::makeNode(NodeKind::ListLit, n.loc);
    auto index = [&](Node &root, uint64_t i) {
      syntax::preorder(root, [&](Node &e) {
        // The resolver does not know the index binds, so it may have marked
        // it a top-level name; no shadowing means it cannot be one.
        if (e.kind == NodeKind::Name && e.text == n.text &&
            (e.flags.empty() || e.flags == "toplevel")) {
          e.kind = NodeKind::IntLit;
          e.text = std::to_string(i);
          e.kids.clear();
          return false;
        }
        return true;
      });
    };
    for (uint64_t i = 0; i < length; ++i) {
      syntax::NodePtr e = syntax::clone(*n.kids[0]);
      index(*e, i);
      list->add(std::move(e));
    }
    Type elem = arr.getElementType();
    llvm::SmallVector<Value> elements;
    for (const syntax::NodePtr &k : list->kids) {
      R e = genExpr(*k, elem);
      if (!e)
        return e;
      R c = coerce(*e, elem, *k);
      if (!c)
        return c;
      elements.push_back(c->value);
    }
    generated_.push_back(std::move(list));
    auto op = create<ArrayOfOp>(loc(n), arr, elements);
    return TV{op.getResult(), arr};
  }

  // The record types of this program whose fields are exactly those `n`,
  // a record literal, writes.
  std::vector<RecordType> recordsWithFields(const Node &n) {
    std::set<std::string> written;
    for (const syntax::NodePtr &f : n.kids)
      written.insert(f->text);
    std::vector<RecordType> matches;
    for (const auto &[name, t] : types_.namedTypes()) {
      auto r = mlir::dyn_cast<RecordType>(t);
      if (!r || r.getName() != name || types_.isVariant(r))
        continue;
      std::set<std::string> fields;
      for (mlir::StringAttr f : r.getFieldNames())
        fields.insert(f.str());
      if (fields == written)
        matches.push_back(r);
    }
    return matches;
  }

  // A record literal no one record type names by its fields, such as `{
  // val = v }` for a generic `just v`: an overloaded call types it from
  // the parameter it is passed to, once the other arguments have chosen
  // that parameter's type (ADR 0103, `update m k { val = v }`).
  bool untypedRecord(const Node &n) {
    if (n.kind != NodeKind::RecordLit || n.kids.empty())
      return false;
    for (const syntax::NodePtr &f : n.kids)
      if (f->kind != NodeKind::FieldInit ||
          llvm::StringRef(f->text).starts_with("raw#"))
        return false;
    return recordsWithFields(n).size() != 1;
  }

  // Whether `t` is a record whose fields are exactly those `n` writes.
  bool hasExactlyFields(Type t, const Node &n) {
    auto rt = mlir::dyn_cast_or_null<RecordType>(t);
    if (!rt || types_.isVariant(rt) ||
        rt.getFieldNames().size() != n.kids.size())
      return false;
    for (const syntax::NodePtr &f : n.kids)
      if (!rt.fieldIndex(f->text))
        return false;
    return true;
  }

  // `{ r = x; g = 0 }`: the record type comes from the context or, failing
  // that, from the one record whose fields are exactly these.
  R genRecordLit(const Node &n, Type expected) {
    if (n.flags == "tuple") {
      std::string generic = "__pia_tuple" + std::to_string(n.kids.size());
      auto want = mlir::dyn_cast_or_null<RecordType>(expected);
      const sema::Instance *in = want ? types_.instanceOf(want) : nullptr;
      if (!in || in->generic != generic)
        return genTuple(n, generic);
    }
    auto rt = mlir::dyn_cast_or_null<RecordType>(expected);
    if (rt && types_.isVariant(rt))
      return fail(n, typeName(rt) + " is a variant; build it with one of its "
                     "constructors");
    if (!rt) {
      std::vector<RecordType> matches = recordsWithFields(n);
      if (matches.size() != 1)
        return fail(n, matches.empty()
                           ? "no record type has exactly these fields"
                           : "more than one record type has these fields; "
                             "annotate the type, as in 'let p : T = { ... }'");
      rt = matches[0];
    }
    for (const syntax::NodePtr &f : n.kids)
      if (!rt.fieldIndex(f->text))
        return fail(*f, typeName(rt) + " has no field '" + f->text + "'");
    if (!mayBuild(rt, n, "built"))
      return std::nullopt;
    llvm::SmallVector<Value> fields;
    // Each field's value, for checkApartFields.
    std::vector<std::tuple<std::string, const Node *, Value>> sources;
    for (auto [name, ft] : llvm::zip(rt.getFieldNames(), rt.getFieldTypes())) {
      const Node *init = nullptr;
      for (const syntax::NodePtr &f : n.kids) {
        if (f->text != name.getValue()) continue;
        if (init)
          return fail(*f, "the field '" + f->text + "' is given twice");
        init = f.get();
      }
      if (!init)
        return fail(n, "the field '" + name.str() + "' of " + typeName(rt) +
                           " is missing");
      // A spec field's value is specification (ADR 0058). An array one
      // has storage of its own, which codegen erases.
      if (rt.isSpecField(*rt.fieldIndex(name.getValue())) && !contract_ &&
          !ghost_) {
        contract_ = true;
        R sv = mlir::isa<ArrayType>(ft)
                   ? genLocalArray(*init->kids[0], mlir::cast<ArrayType>(ft))
                   : genExpr(*init->kids[0], ft);
        if (sv && !mlir::isa<ArrayType>(ft))
          sv = coerce(*sv, ft, *init->kids[0]);
        contract_ = false;
        if (!sv)
          return sv;
        if (mlir::isa<ArrayType>(ft))
          sv->value.getDefiningOp()->setAttr(PiaDialect::getSpecStateAttrName(),
                                             b_.getUnitAttr());
        fields.push_back(sv->value);
        continue;
      }
      if (mlir::isa<mlir::FunctionType>(ft)) {
        R r = referenceFieldValue(rt, *rt.fieldIndex(name.getValue()),
                                  *init->kids[0]);
        if (!r)
          return r;
        fields.push_back(r->value);
        continue;
      }
      R v = genExpr(*init->kids[0], ft);
      if (!v) return v;
      R c = coerce(*v, ft, *init->kids[0]);
      if (!c) return c;
      // An array field is the record's own: one read from a mutable local
      // is copied, so a later write to the local does not reach it.
      const Node &fv = *init->kids[0];
      if (auto at = mlir::dyn_cast<ArrayType>(ft);
          at && !contract_ && !ghost_ && fv.kind == NodeKind::Name)
        if (BindingPtr fb = lookup(fv.text); fb && fb->writable && !fb->isParam) {
          Value storage = create<RegionOp>(loc(fv), at);
          create<CopyOp>(loc(fv), c->value, storage);
          c = TV{storage, at};
        }
      fields.push_back(c->value);
      sources.emplace_back(name.str(), &fv, c->value);
    }
    if (!contract_ && !ghost_ && !checkApartFields(rt, sources, 0))
      return std::nullopt;
    return TV{create<RecordOp>(loc(n), rt, fields), rt};
  }

  // `(a, b)` where no tuple type is expected: its type is the tuple of its
  // elements' types (ADR 0112).
  R genTuple(const Node &n, const std::string &generic) {
    llvm::SmallVector<Value> fields;
    llvm::SmallVector<Type> types;
    std::vector<std::tuple<std::string, const Node *, Value>> sources;
    for (const syntax::NodePtr &f : n.kids) {
      R v = genExpr(*f->kids[0], Type());
      if (!v)
        return v;
      fields.push_back(v->value);
      types.push_back(v->type);
      sources.emplace_back(f->text, f->kids[0].get(), v->value);
    }
    Type t = types_.instantiate(generic, types, n.loc);
    if (!t)
      return std::nullopt;
    auto rt = mlir::cast<RecordType>(t);
    if (!contract_ && !ghost_ && !checkApartFields(rt, sources, 0))
      return std::nullopt;
    return TV{create<RecordOp>(loc(n), rt, fields), rt};
  }

  // `rec` with the field at `path[at..]` replaced by `v`.
  Value withField(Location l, Value rec, const std::vector<std::string> &path,
                  size_t at, Value v) {
    if (at == path.size()) return v;
    auto rt = mlir::cast<RecordType>(rec.getType());
    llvm::SmallVector<Value> fields;
    for (auto [name, ft] : llvm::zip(rt.getFieldNames(), rt.getFieldTypes())) {
      Value f = create<FieldOp>(l, ft, rec, name);
      fields.push_back(name.getValue() == path[at]
                           ? withField(l, f, path, at + 1, v)
                           : f);
    }
    return create<RecordOp>(l, rt, fields);
  }

  R genField(const Node &n, Type expected = Type()) {
    if (std::optional<std::string> resolved = resolveTheoryInstanceMember(n))
      return genName(*keep(syntax::makeNode(NodeKind::Name, n.loc, *resolved)),
                     expected);
    // `p.1` after `let moved a, _ = p`: the read checks its whole path
    // against the parts moved out of `p` (ADR 0112, section 2).
    if (!parts_.empty() && !inFieldChain_ && !contract_ && !ghost_) {
      std::vector<std::string> path;
      if (BindingPtr r = placeOf(n, path))
        if (!wholeUsable(r, path, n))
          return std::nullopt;
    }
    bool saved = inFieldChain_;
    inFieldChain_ =
        n.kids[0]->kind == NodeKind::Name || n.kids[0]->kind == NodeKind::Field;
    R obj = genExpr(*n.kids[0], Type());
    inFieldChain_ = saved;
    if (!obj) return obj;
    unconsume(*n.kids[0]);
    auto rt = mlir::dyn_cast<RecordType>(obj->type);
    if (!rt || types_.isVariant(rt))
      return fail(n, "'." + n.text + "' needs a record, found " +
                         typeName(obj->type) +
                         (rt ? "; use 'match' to read a variant" : ""));
    std::optional<unsigned> i = rt.fieldIndex(n.text);
    if (!i)
      return fail(n, noField(rt, n.text));
    Type ft = rt.getFieldTypes()[*i];
    // A spec field (ADR 0058) is read only by specification, or for a
    // spec write into it.
    if (rt.isSpecField(*i) && !contract_ && !ghost_ && !specPlace_)
      return fail(n, "'." + n.text + "' is a spec field of " + typeName(rt) +
                         ", which code may write but not read: only "
                         "contracts, loop invariants, asserts, lemma calls "
                         "and spec parameters may read it, so that codegen "
                         "can erase it (ADR 0058)");
    if (rt.isSpecField(*i))
      specFieldSeen_ = true;
    Value v = create<FieldOp>(loc(n), ft, obj->value, b_.getStringAttr(n.text));
    // The outer read of a chain, `x.b` in `x.b.c`, borrows this one.
    if (!inFieldChain_)
      consumeField(n, ft);
    return stored(n, TV{v, ft});
  }

  // `xs.[i].r <- v` reads element i, replaces its field and writes it back.
  // Once records are scalarized, only the field's own buffer is written.
  R genElementFieldAssign(const Node &n) {
    const Node &place = *n.kids[0];
    const Node &index = *place.kids[0];
    const Node &obj = *index.kids[0];
    if (obj.kind != NodeKind::Name)
      return fail(obj, "only a named array or slice can be written");
    BindingPtr b = lookup(obj.text);
    if (!b) return fail(obj, "unknown name '" + obj.text + "'");
    Type elem = elementType(b->type);
    if (!elem)
      return fail(obj, "only arrays and slices can be indexed, found " +
                           typeName(b->type));
    auto rt = mlir::dyn_cast<RecordType>(elem);
    if (!rt || types_.isVariant(rt))
      return fail(place, "'." + place.text + "' needs a record, found " +
                             typeName(elem));
    if (!writableBuffer(*b))
      return fail(obj, "cannot write to '" + obj.text +
                           "': declare the parameter 'out' or 'inout'");
    std::optional<unsigned> i = rt.fieldIndex(place.text);
    if (!i)
      return fail(place, typeName(rt) + " has no field '" + place.text + "'");
    if (!mayBuild(rt, place, "changed"))
      return std::nullopt;
    auto idx = genIndexValue(*index.kids[1]);
    if (!idx) return std::nullopt;
    Type ft = rt.getFieldTypes()[*i];
    // A spec field's new value is specification (ADR 0058).
    bool specValue = rt.isSpecField(*i) && !contract_ && !ghost_;
    if (specValue)
      contract_ = true;
    R c = mlir::isa<mlir::FunctionType>(ft)
              ? referenceFieldValue(rt, *i, *n.kids[1])
              : genExpr(*n.kids[1], ft);
    if (c && !mlir::isa<mlir::FunctionType>(ft))
      c = coerce(*c, ft, *n.kids[1]);
    if (specValue)
      contract_ = false;
    if (!c)
      return std::nullopt;
    Location l = loc(n);
    Value old = create<LoadOp>(l, rt, b->value, *idx);
    llvm::SmallVector<Value> fields;
    for (auto [j, name] : llvm::enumerate(rt.getFieldNames()))
      fields.push_back(j == *i ? c->value
                               : create<FieldOp>(l, rt.getFieldTypes()[j], old,
                                                 name)
                                     .getResult());
    create<StoreOp>(l, create<RecordOp>(l, rt, fields).getResult(), b->value,
                    *idx);
    // The buffer now holds what the value borrows, as a whole element
    // stored would: a local's storage kept in an inout buffer, or in a
    // module state, would outlive the frame (#1270).
    if (!specValue)
      addLenders(b->lenders, frameLenders(*n.kids[1]));
    return unit();
  }

  R genAssign(const Node &n) {
    // An `inout` binder's write back into its source, at the end of its
    // loan, which is what the loan was for.
    if (n.flags == "writeback" && !writingBack_) {
      writingBack_ = true;
      R r = genAssign(n);
      writingBack_ = false;
      return r;
    }
    const Node &place = *n.kids[0];
    const Node &valueNode = *n.kids[1];
    // `r <- y` through a ref, and `m.[k] <- y` on a container (ADR 0103).
    if (place.kind == NodeKind::Name && place.flags.empty())
      if (BindingPtr r = lookup(place.text); r && isRefType(r->type)) {
        if (!r->refMap)
          return fail(place, "'" + r->name +
                                 "' is a ref not bound here "
                                 "from 'm.[k]', so it cannot be written yet; "
                                 "write 'm.[k] <- v'");
        return genRefWrite(n, *r->refMap, *r->refKey, r->name);
      }
    if (place.kind == NodeKind::Name && place.flags.empty())
      if (BindingPtr e = lookup(place.text); e && isSpotType(e->type)) {
        if (!e->refMap)
          return fail(place, "'" + e->name +
                                 "' is a spot not bound here from "
                                 "'entry m k ?' or 'insert m k v ?', so it "
                                 "cannot be written; "
                                 "bind it with 'let " +
                                 e->name + " = entry m k ? in'");
        return genSpotWrite(n, *e);
      }
    if (place.kind == NodeKind::Index &&
        place.kids[0]->kind == NodeKind::Name && place.kids[0]->flags.empty() &&
        place.kids[1]->kind != NodeKind::Range)
      if (BindingPtr m = lookup(place.kids[0]->text);
          m && mlir::isa<RecordType>(m->type) && !isRefType(m->type))
        return genIndexWrite(n);
    if (place.kind == NodeKind::Field) {
      // `p.r <- v` rebuilds the record `p` with one field replaced.
      const Node &obj = *place.kids[0];
      if (obj.kind == NodeKind::Index) return genElementFieldAssign(n);
      if (obj.kind != NodeKind::Name)
        return fail(obj, "only a field of a named record can be assigned");
      BindingPtr b = lookup(obj.text);
      if (!b) return fail(obj, "unknown name '" + obj.text + "'");
      if (!usable(b, obj)) return std::nullopt;
      auto rt = mlir::dyn_cast<RecordType>(b->type);
      if (!rt)
        return fail(place, "'." + place.text + "' needs a record, found " +
                               typeName(b->type));
      if (!b->isMutable)
        return fail(obj, "'" + obj.text + "' is not mutable; declare it "
                         "as 'let " + obj.text + " : mutable T = ...'");
      if (!notLent(b, obj, "assigned")) return std::nullopt;
      if (!mayBuild(rt, place, "changed"))
        return std::nullopt;
      std::optional<unsigned> i = rt.fieldIndex(place.text);
      if (i && !rt.isSpecField(*i) &&
          !keepsStorage(place, rt.getFieldTypes()[*i],
                        "its field '" + place.text + "' cannot be replaced"))
        return std::nullopt;
      struct AddLenders {
        Gen &g;
        BindingPtr b;
        const Node &v;
        ~AddLenders() { addLenders(b->lenders, g.lendersOf(v)); }
      } addAfter{*this, b, valueNode};
      if (!i)
        return fail(place, typeName(rt) + " has no field '" + place.text + "'");
      Type ft = rt.getFieldTypes()[*i];
      // A spec field's new value is specification (ADR 0058).
      bool specValue = rt.isSpecField(*i) && !contract_ && !ghost_;
      if (specValue && mlir::isa<ArrayType>(ft))
        return fail(place, "assigning a whole spec array is not supported "
                           "yet; write its elements");
      if (specValue)
        contract_ = true;
      R c = mlir::isa<mlir::FunctionType>(ft)
                ? referenceFieldValue(rt, *i, valueNode)
                : genExpr(valueNode, ft);
      if (c && !mlir::isa<mlir::FunctionType>(ft))
        c = coerce(*c, ft, valueNode);
      if (specValue)
        contract_ = false;
      if (!c)
        return std::nullopt;
      // The field holds a value again, as a moved local does once it is
      // assigned (#1225).
      std::string key = place.text;
      for (auto it = parts_.lower_bound({b.get(), key});
           it != parts_.end() && it->first.first == b.get() &&
           llvm::StringRef(it->first.second).starts_with(key);
           ++it)
        if (it->first.second.size() == key.size() ||
            it->first.second[key.size()] == '.')
          moved_.erase(it->second);
      Location l = loc(n);
      llvm::SmallVector<Value> fields;
      for (auto [j, name] : llvm::enumerate(rt.getFieldNames()))
        fields.push_back(j == *i ? c->value
                                 : create<FieldOp>(l, rt.getFieldTypes()[j],
                                                   b->value, name)
                                       .getResult());
      // The new buffer is apart from the record's other buffers. Their
      // nodes are not at hand, so only their values are compared, and the
      // new one's storage against the record's own.
      if (!specValue && !contract_ && !ghost_ &&
          mlir::isa<SliceType>(c->value.getType())) {
        std::vector<std::tuple<std::string, const Node *, Value>> sources;
        for (auto [j, name] : llvm::enumerate(rt.getFieldNames()))
          if (j != *i)
            sources.emplace_back(name.str(), nullptr, fields[j]);
        sources.emplace_back(place.text, &valueNode, c->value);
        if (!checkApartFields(rt, sources, sources.size() - 1))
          return std::nullopt;
        if (Value bv = bufferOf(c->value))
          if (auto f = fieldSource(bv).getDefiningOp<FieldOp>();
              f &&
              sameStorage(fieldSource(f->getOperand(0)), fieldSource(b->value)))
            return fail(valueNode,
                        "the field '" + place.text + "' of " + typeName(rt) +
                            " would share storage with its field '" +
                            f.getField().str() +
                            "': a record's borrowed buffers must be apart");
      }
      b->value = create<RecordOp>(l, rt, fields);
      return unit();
    }
    if (place.kind == NodeKind::Name) {
      BindingPtr b = lookup(place.text);
      if (!b) return fail(place, "unknown name '" + place.text + "'");
      if (b->spec && !isSpecScalar(b->type))
        return fail(place, "assigning a whole spec array is not supported "
                           "yet; write its elements");
      if (!b->isMutable)
        return fail(place, "'" + place.text + "' is not mutable; declare it "
                           "as 'let " + place.text + " : mutable T = ...'");
      // A whole array is copied into the local's own storage.
      if (auto at = mlir::dyn_cast<ArrayType>(b->type); at && b->writable) {
        R v = genExpr(valueNode, at);
        if (!v) return v;
        R c = coerce(*v, at, valueNode);
        if (!c) return c;
        create<CopyOp>(loc(n), c->value, b->value);
        return unit();
      }
      if (mlir::isa<ArrayType, SliceType>(b->type))
        return fail(place, "assigning a whole array is not supported yet");
      // `h <- twice`: rebinding a mutable function reference (ADR 0071).
      if (auto ft = mlir::dyn_cast<mlir::FunctionType>(b->type);
          ft && b->arrowType) {
        R v = referenceValue(valueNode, arrowOf(*b->arrowType), ft,
                             "'" + place.text + "'");
        if (!v)
          return std::nullopt;
        b->value = v->value;
        return unit();
      }
      if (!notLent(b, place, "assigned")) return std::nullopt;
      if (!keepsStorage(place, b->type, "it cannot be assigned"))
        return std::nullopt;
      R v = genExpr(valueNode, b->type);
      if (!v) return v;
      R c = coerce(*v, b->type, valueNode);
      if (!c) return c;
      // The arrays a record holds are copied into storage of this
      // assignment's own: an array a call made in a loop lives in storage
      // the next iteration's call reuses, and the local outlives it.
      b->value = contract_ || ghost_ ? c->value : ownArrays(loc(n), c->value);
      debugName(b->value, b->name, b->type);
      addLenders(b->lenders, lendersOf(valueNode));
      moved_.erase(b);  // a moved local holds a value again
      for (auto it = parts_.lower_bound({b.get(), ""});
           it != parts_.end() && it->first.first == b.get(); ++it)
        moved_.erase(it->second);
      return unit();
    }
    if (place.kind == NodeKind::Index) {
      const Node &obj = *place.kids[0];
      // `r.f.[i] <- v` writes the buffer the field holds, as
      // `let b = r.f in b.[i] <- v` does.
      if (obj.kind == NodeKind::Field) {
        if (spread_ && !contract_ && !ghost_)
          return fail(obj, "writing a record's buffer in a spread is not "
                           "supported yet; name the buffer (ADR 0060)");
        // `r.hist.[i] <- v` into a spec field is a spec write (ADR 0058).
        bool savedPlace = specPlace_;
        specPlace_ = true;
        specFieldSeen_ = false;
        R buf = genExpr(obj, Type());
        specPlace_ = savedPlace;
        bool specBuffer = specFieldSeen_ && !contract_ && !ghost_;
        if (!buf) return buf;
        Type elem = elementType(buf->type);
        if (!elem)
          return fail(obj, "only arrays and slices can be indexed, found " +
                               typeName(buf->type));
        // The record the field chain starts from: an `out` or `inout`
        // parameter, or a writable borrow, lets its buffers be written.
        const Node *root = &obj;
        while (root->kind == NodeKind::Field && !root->kids.empty())
          root = root->kids[0].get();
        BindingPtr rb = root->kind == NodeKind::Name && root->flags.empty()
                            ? lookup(root->text)
                            : nullptr;
        // A spec field of a mutable local record is its own spec state.
        if (!writable(obj) && !(rb && writableValue(*rb)) &&
            !(specBuffer && rb && rb->isMutable))
          return fail(obj, "cannot write to this buffer: its record must be "
                           "an 'out' or 'inout' parameter or a writable "
                           "borrow");
        if (specBuffer) {
          contract_ = true;
          auto idx = genIndexValue(*place.kids[1]);
          R v = idx ? genExpr(valueNode, elem) : std::nullopt;
          R c = v ? coerce(*v, elem, valueNode) : std::nullopt;
          contract_ = false;
          if (!c)
            return std::nullopt;
          create<StoreOp>(loc(n), c->value, buf->value, *idx);
          return unit();
        }
        auto idx = genIndexValue(*place.kids[1]);
        if (!idx) return std::nullopt;
        R v = genExpr(valueNode, elem);
        if (!v) return v;
        R c = coerce(*v, elem, valueNode);
        if (!c) return c;
        fillElement(create<StoreOp>(loc(n), c->value, buf->value, *idx), elem);
        if (rb)
          addLenders(rb->lenders, frameLenders(valueNode));
        if (rb && !wroteThrough(obj, rb, buf->value, elem))
          return std::nullopt;
        if (rb)
          forgetBorrowers(loc(n), rb, elem);
        return unit();
      }
      if (obj.kind != NodeKind::Name)
        return fail(obj, "only a named array or slice can be written");
      BindingPtr b = lookup(obj.text);
      if (!b) {
        if (consts_.count(obj.text) || embeds_.count(obj.text))
          return fail(obj, "cannot write to '" + obj.text +
                               "': it is fixed read-only data");
        return fail(obj, "unknown name '" + obj.text + "'");
      }
      Type elem = elementType(b->type);
      if (!elem)
        return fail(obj, "only arrays and slices can be indexed, found " +
                             typeName(b->type));
      if (!writableBuffer(*b))
        return fail(obj, "cannot write to '" + obj.text + "': " +
                             (b->isParam ? "declare the parameter 'out' or 'inout'"
                                         : "declare the local 'mutable'"));
      // A lambda that captures the buffer reads it until its last use.
      if (!contract_ && !ghost_)
        for (const auto &scope : scopes_)
          for (const auto &[name, x] : scope)
            if (x->closure && llvm::is_contained(x->lenders, b))
              if (const Node *use = usedAfter(x, obj))
                return fail(obj, "'" + b->name + "' is lent to '" + x->name +
                                     "', so it cannot be assigned here; " +
                                     stillUsed(x, obj, use) +
                                     ", and a borrow lasts until its last "
                                     "use");
      // A write to spec state is specification: its index and value may
      // read spec state, and codegen erases it (ADR 0058). A spec write
      // is per-thread state, so it is no spread's ownership goal.
      if (b->spec && !contract_ && !ghost_) {
        contract_ = true;
        auto idx = genIndexValue(*place.kids[1]);
        R v = idx ? genExpr(valueNode, elem) : std::nullopt;
        R c = v ? coerce(*v, elem, valueNode) : std::nullopt;
        contract_ = false;
        if (!c)
          return std::nullopt;
        create<StoreOp>(loc(n), c->value, b->value, *idx);
        return unit();
      }
      auto idx = genIndexValue(*place.kids[1]);
      if (!idx) return std::nullopt;
      if (!ownedHere(place, b, *idx, true))
        return std::nullopt;
      R v = genExpr(valueNode, elem);
      if (!v) return v;
      R c = coerce(*v, elem, valueNode);
      if (!c) return c;
      fillElement(create<StoreOp>(loc(n), c->value, b->value, *idx), elem);
      addLenders(b->lenders, frameLenders(valueNode));
      if (!wroteThrough(obj, b, b->value, elem))
        return std::nullopt;
      forgetBorrowers(loc(n), b, elem);
      return unit();
    }
    return fail(place, "only a name or an element can be assigned");
  }

  // A store of a whole element that owns its slices must find the element
  // empty, so that no box is lost by writing over it (ADR 0048, section
  // 6), and so must one that is linear or has a drop, whose slot must
  // have been moved out of (#1227). The verifier proves it from the mark.
  void fillElement(StoreOp store, Type elem) {
    if (contract_ || ghost_ || (launchItem_ && !ownsSlices(elem)) ||
        !(ownsSlices(elem) || isLinear(elem) || hasDrop(elem)))
      return;
    store->setAttr("pia.fills", b_.getUnitAttr());
  }

  // --- ownership: `moved` (docs/design.md) ---------------------------

  // A local after it is moved, and where. `maybe` when only some paths to
  // here move it.
  struct Move {
    syntax::SourceLoc at;
    std::string what;              // "moved to 'take'"
    bool maybe = false;
    const Node *node = nullptr;    // the use that moved it
    // Emptied by `take` or `consume` on every path that moved it, so the
    // box is there, full or empty, and its drop, through its descriptor,
    // is right in either state.
    bool emptied = false;
    // The loops open where it was moved, when that is known: a loop's
    // check skips what was moved before the loop began.
    unsigned depth = ~0u;
  };

  R failAt(syntax::SourceLoc at, const std::string &message) {
    diags_.error(at, message);
    return std::nullopt;
  }

  // `p.0.at`, the path `{_0, at}` from `p` as a reader writes it.
  static bool isElement(const std::string &f) {
    return f.size() > 1 && f[0] == '_' &&
           std::all_of(f.begin() + 1, f.end(),
                       [](char c) { return c >= '0' && c <= '9'; });
  }
  static std::string spellPath(const std::string &root,
                               const std::vector<std::string> &path) {
    std::string out = root;
    for (const std::string &f : path)
      out += "." + (isElement(f) ? f.substr(1) : f);
    return out;
  }
  static bool isPrefix(const std::vector<std::string> &a,
                       const std::vector<std::string> &b) {
    return a.size() <= b.size() && std::equal(a.begin(), a.end(), b.begin());
  }

  // The binding that stands for the part of `b` at `path` in `moved_`.
  BindingPtr part(const BindingPtr &b, const std::vector<std::string> &path) {
    std::string key = llvm::join(path, ".");
    auto it = parts_.find({b.get(), key});
    if (it != parts_.end())
      return it->second;
    auto x = std::make_shared<Binding>();
    x->name = spellPath(b->name, path);
    x->loopDepth = b->loopDepth;
    parts_[{b.get(), key}] = x;
    return x;
  }

  // The part of `b` moved out where `path` is read: the part itself or
  // one that holds it, or, when `inside`, one inside it too.
  std::optional<std::pair<BindingPtr, Move>>
  movedPart(const BindingPtr &b, const std::vector<std::string> &path,
            bool inside) {
    for (auto it = parts_.lower_bound({b.get(), ""});
         it != parts_.end() && it->first.first == b.get(); ++it) {
      auto m = moved_.find(it->second);
      if (m == moved_.end())
        continue;
      std::vector<std::string> moved;
      if (!it->first.second.empty()) {
        llvm::SmallVector<llvm::StringRef> fs;
        llvm::StringRef(it->first.second).split(fs, '.');
        for (llvm::StringRef f : fs)
          moved.push_back(f.str());
      }
      if (isPrefix(moved, path) || (inside && isPrefix(path, moved)))
        return std::make_pair(it->second, m->second);
    }
    return std::nullopt;
  }

  // Whether `path` of `b` may be read whole at `n`: no part of it, and
  // nothing that holds it, was moved out by a pattern.
  bool wholeUsable(const BindingPtr &b, const std::vector<std::string> &path,
                   const Node &n) {
    auto m = movedPart(b, path, !matchSource_);
    if (!m)
      return true;
    std::string whole = spellPath(b->name, path);
    bool inside = m->first->name.size() > whole.size();
    fail(n,
         "'" + m->first->name + "' " +
             (m->second.maybe ? "may have been" : "was") + " " +
             m->second.what + " at " + std::to_string(m->second.at.line) + ":" +
             std::to_string(m->second.at.column) + ", so " +
             (inside ? "'" + whole +
                           "' can no longer be used whole; its "
                           "other parts can still be read"
                     : "it can no longer be used here") +
             (m->second.maybe ? " (it is moved on some paths to here)" : ""));
    return false;
  }

  // Whether every @linear part of `b` at `path`, of type `t`, has been
  // moved out by patterns.
  bool partsConsumed(const BindingPtr &b, Type t,
                     const std::vector<std::string> &path) {
    if (!isLinear(t))
      return true;
    if (!path.empty()) {
      auto it = parts_.find({b.get(), llvm::join(path, ".")});
      if (it != parts_.end())
        if (auto m = moved_.find(it->second); m != moved_.end())
          return !m->second.maybe;
    }
    auto rt = mlir::dyn_cast<RecordType>(t);
    if (!rt || types_.isVariant(rt) || markedLinear(t))
      return false;
    for (auto [j, f] : llvm::enumerate(rt.getFieldNames())) {
      std::vector<std::string> sub = path;
      sub.push_back(f.getValue().str());
      if (!partsConsumed(b, rt.getFieldTypes()[j], sub))
        return false;
    }
    return true;
  }

  // Whether a `t` owns something that copying it would duplicate: it is
  // @linear, has a `drop`, or holds a field that does.
  bool owning(Type t) {
    if (!t || copied(t))
      return false;
    if (isLinear(t) || hasDrop(t))
      return true;
    auto rt = mlir::dyn_cast<RecordType>(t);
    if (!rt || types_.isVariant(rt))
      return false;
    return llvm::any_of(rt.getFieldTypes(), [&](Type f) { return owning(f); });
  }

  // Whether `t` is itself marked `@linear`, rather than holding a field
  // that is: matching it releases it whole.
  bool markedLinear(Type t) {
    if (linear_.count(t.getAsOpaquePointer()))
      return true;
    if (auto rt = mlir::dyn_cast<RecordType>(t)) {
      llvm::StringRef name = rt.getName();
      if (size_t lt = name.find('<'); lt != llvm::StringRef::npos)
        if (linearGenerics_.count(name.substr(0, lt).str()))
          return true;
    }
    return false;
  }

  // The local or parameter `n` names, with the field path read from it,
  // as `p` and `{_0, at}` for `p.0.at`; null for any other expression.
  BindingPtr placeOf(const Node &n, std::vector<std::string> &path) {
    if (n.kind == NodeKind::Name) {
      if (!n.flags.empty() || n.text.find('#') != std::string::npos)
        return nullptr;
      return lookup(n.text);
    }
    if (n.kind != NodeKind::Field || n.kids.empty())
      return nullptr;
    BindingPtr r = placeOf(*n.kids[0], path);
    if (r)
      path.push_back(n.text);
    return r;
  }

  struct Deeper {
    unsigned &depth;
    explicit Deeper(unsigned &d) : depth(d) { ++depth; }
    ~Deeper() { --depth; }
  };

  // Values of scalar types are copied, so passing one as `moved` leaves
  // the caller's copy alive.
  bool copied(Type t) {
    return mlir::isa<IntType>(t) || isBool(t) || mlir::isa<mlir::FloatType>(t) ||
           isUnit(t);
  }

  // Whether `b` may be used at `n`: not after it was moved. Contracts and
  // ghost code may still name it, since they describe values, not use them.
  bool usable(const BindingPtr &b, const Node &n) {
    if (contract_ || ghost_) return true;
    auto m = moved_.find(b);
    if (m == moved_.end()) return true;
    fail(n, "'" + n.text + "' " + (m->second.maybe ? "may have been" : "was") +
                " " + m->second.what + " at " +
                std::to_string(m->second.at.line) + ":" +
                std::to_string(m->second.at.column) +
                ", so it can no longer be used here" +
                (m->second.maybe ? " (it is moved on some paths to here)"
                                 : ""));
    return false;
  }

  // The argument `arg` passed as the `moved` parameter `p` of `sig`: a
  // local is dead after the call.
  bool moveArgument(const Node &arg, Type t, const sema::FuncSig &sig,
                    const sema::Param &p) {
    if (contract_ || ghost_ || copied(t)) return true;
    if (arg.kind != NodeKind::Name || !arg.flags.empty()) return true;
    BindingPtr b = lookup(arg.text);
    if (!b) return true;
    if (!b->refMode.empty()) {
      fail(arg,
           "'" + arg.text + "' is bound '" + b->refMode +
               "', a ref to "
               "an element its lender still owns, so it cannot be moved to '" +
               p.name + "' of '" + sig.name +
               "'; bind the element by value "
               "or 'moved' to own it");
      return false;
    }
    if (b->isParam && !sema::hasModifier(b->modifiers, "moved")) {
      fail(arg, "'" + arg.text + "' is borrowed by this function, so it "
                "cannot be moved to '" + p.name + "' of '" + sig.name +
                "'; take it as 'moved', as in '(" + arg.text + " : moved " +
                typeName(t) + ")'");
      return false;
    }
    // A local bound outside a loop and moved inside it is checked when the
    // body ends (checkLoopMoves), not here: `t <- bump t` assigns it again
    // on every path before the next iteration, and the assignment clears
    // the move. One still moved, or maybe moved, at the end is rejected.
    moved_[b] = Move{
        arg.loc, "moved to '" + sig.name + "'", false, &arg, false, loopDepth_};
    return true;
  }

  // The box `b` passed to `take` or `consume` over a concept (ADR 0046,
  // the cache-line amendment): emptied when they return `Ok`, so moved
  // from after the call, except in a match's `Err` arms (genMatch). Only
  // a local or a `moved` parameter can be left empty, since the checker
  // tracks nothing else.
  // A fact IRGen derives from the language's own rules, such as that a box
  // just made is full or that a gathered argument is the iteration's own:
  // a fact of the compiler, not a trusted `assume` of the program's (ADR
  // 0023), so the verifier does not count it as a premise (ADR 0098).
  void derivedAssume(Location l, Value p) {
    create<contract::AssumeOp>(l, p)->setAttr("pia.derived", b_.getUnitAttr());
  }

  // `full v` for a box over a concept (ADR 0046, a box's state), assumed
  // or asserted with the claim `claim`; nothing for any other value, or in
  // a contract.
  bool boxFull(const Node &at, Value v, Type t, bool assume,
               const std::string &claim) {
    auto rt = mlir::dyn_cast<RecordType>(t);
    if (contract_ || ghost_ || !rt || !isConceptBox(rt.getName().str()))
      return true;
    const std::string hidden = "pia$box";
    NodePtr call = syntax::makeNode(NodeKind::Apply, at.loc);
    call->add(syntax::makeNode(NodeKind::Name, at.loc, "full"));
    call->add(syntax::makeNode(NodeKind::Name, at.loc, hidden));
    scopes_.emplace_back();
    auto binding = std::make_shared<Binding>();
    binding->name = hidden;
    binding->value = v;
    binding->type = t;
    scopes_.back()[hidden] = std::move(binding);
    R p = genPredicate(*call);
    scopes_.pop_back();
    if (!p)
      return false;
    Location l = loc(at);
    if (assume) {
      derivedAssume(l, p->value);
      return true;
    }
    auto a = create<contract::AssertOp>(l, p->value);
    a->setAttr("pia.claim", b_.getStringAttr(claim));
    return true;
  }

  // A box read from a field or a payload is full until the amendment's
  // step 3 states them: only a local or a `moved` parameter can be left
  // empty, and the move checker keeps a box so left from being stored
  // anywhere, so no empty box is there. A slice's boxes are each their own
  // (Dean, 2026-11-28): their states are stated in contracts, element by
  // element, and never assumed.
  R stored(const Node &at, R r) {
    if (r && !boxFull(at, r->value, r->type, /*assume=*/true, ""))
      return std::nullopt;
    return r;
  }

  // A box passed to a generic function as a value of its type parameter
  // must be full: the box meets its concept only then, and generic code
  // states no box's state.
  bool fullForGeneric(const Node &arg, const TV &v, const sema::FuncSig &sig,
                      size_t i) {
    if (sig.typeArgs.empty() || !sig.item)
      return true;
    std::vector<const Node *> ps = valueParamsOf(sig);
    if (i >= ps.size() || ps[i]->kids.empty() ||
        ps[i]->kids[0]->kind != NodeKind::Annot)
      return true;
    const Node &type = *ps[i]->kids[0]->kids[1];
    if (type.kind != NodeKind::TypeName || !sig.typeArgs.count(type.text))
      return true;
    return boxFull(arg, v.value, v.type, /*assume=*/false,
                   "the box passed as '" + type.text + "' to '" + sig.source() +
                       "' is full");
  }

  bool emptyBox(const Node &arg, Type t, const sema::FuncSig &sig,
                const sema::Param &p) {
    if (contract_ || ghost_ || !sig.item)
      return true;
    // The overloads and instances have names of their own; the source
    // name is the one written.
    const std::string &name = sig.source();
    if (name != "take" && name != "consume")
      return true;
    auto rt = mlir::dyn_cast<RecordType>(t);
    if (!rt || !rt.getName().starts_with("box_") ||
        !sema::hasModifier(p.modifiers, "inout"))
      return true;
    if (arg.kind != NodeKind::Name || !arg.flags.empty()) {
      fail(arg, "'" + name +
                    "' leaves the box it takes from empty, so "
                    "pass a local box by name");
      return false;
    }
    BindingPtr b = lookup(arg.text);
    if (!b)
      return true;
    if (b->isParam && !sema::hasModifier(b->modifiers, "moved")) {
      fail(arg, "'" + name + "' leaves '" + arg.text +
                    "' empty, and this "
                    "function's caller would still see it full; take it as "
                    "'moved', or copy it into a local first");
      return false;
    }
    if (b->loopDepth < loopDepth_) {
      fail(arg,
           "'" + name + "' empties '" + arg.text +
               "' inside a loop, "
               "so the next iteration would use it empty; refill it in the "
               "loop, or bind it inside the loop");
      return false;
    }
    moved_[b] = Move{arg.loc,   "emptied by '" + name + "'", false, &arg, true,
                     loopDepth_};
    lastEmptied_ = {b, &arg};
    return true;
  }

  // --- `@linear` (#56) --------------------------------------------------

  // The types marked `@linear`: a value of one must be consumed, passed as
  // `moved` or used as a value, on every path out of its scope.
  void collectLinear(const Node &program) {
    for (const syntax::NodePtr &item : program.kids) {
      // A generic type marked `@linear` makes each instance linear, as
      // `box t r` is: `box<u16>`.
      if (sema::isGenericTypeItem(*item)) {
        const Node &tv = *item->kids[3]->kids.back();
        if (tv.kids.size() >= 2)
          for (const syntax::NodePtr &a : tv.kids[1]->kids)
            if (a->text == "linear") linearGenerics_.insert(item->text);
        continue;
      }
      if (!sema::isTypeItem(*item)) continue;
      const Node &tv = *item->kids[3];
      if (tv.kids.size() < 2) continue;
      for (const syntax::NodePtr &a : tv.kids[1]->kids)
        if (a->text == "linear")
          if (Type t = types_.named(item->text))
            linear_.insert(t.getAsOpaquePointer());
    }
  }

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

  void collectSealed(const Node &program) {
    for (const syntax::NodePtr &item : program.kids) {
      const Node *tv = nullptr;
      if (sema::isGenericTypeItem(*item))
        tv = item->kids[3]->kids.back().get();
      else if (sema::isTypeItem(*item))
        tv = item->kids[3].get();
      if (!tv || tv->kids.size() < 2)
        continue;
      for (const syntax::NodePtr &a : tv->kids[1]->kids) {
        if (a->text != "sealed")
          continue;
        // An imported type is named through its module, `Tokens.token`.
        Sealed s;
        auto [module, rest] = llvm::StringRef(item->text).rsplit('.');
        s.module = rest.empty() ? moduleName_ : module.str();
        for (const syntax::NodePtr &k : a->kids)
          if (k->kind == NodeKind::StringLit) {
            llvm::StringRef b = k->text;
            if (b.size() >= 2 && b.front() == '"' && b.back() == '"')
              b = b.drop_front().drop_back();
            s.builders.push_back(b.str());
          } else
            diags_.error(k->loc, "@sealed takes the names of the modules "
                                 "that may build the type, as strings: "
                                 "@sealed(\"Pia.Mem.Slab\")");
        if (rest.empty() && !moduleName_.empty())
          sealed_[moduleName_ + "." + item->text] = s;
        sealed_[item->text] = std::move(s);
      }
    }
  }

  // Whether this module may build or change a value of `rt`; if not, an
  // error at `at` says so. `what` is "built" or "changed".
  bool mayBuild(RecordType rt, const Node &at, llvm::StringRef what) {
    if (sealed_.empty())
      return true;
    std::string name = llvm::StringRef(rt.getName()).split('<').first.str();
    auto it = sealed_.find(name);
    if (it == sealed_.end())
      return true;
    const Sealed &s = it->second;
    // An imported generic's body is its own module's code (ADR 0043).
    const std::string &here = adlModule_.empty() ? moduleName_ : adlModule_;
    if (s.module == here || llvm::is_contained(s.builders, here))
      return true;
    std::string who = s.module;
    for (size_t i = 0; i < s.builders.size(); ++i)
      who += (i + 1 == s.builders.size() ? " and " : ", ") + s.builders[i];
    fail(at, name + " is sealed: only " + who +
                 " can make one or replace "
                 "its fields, so it cannot be " +
                 what.str() +
                 " here; use the "
                 "functions " +
                 s.module + " exports");
    return false;
  }

  // A `@linear` type, or a record, variant or instance holding one.
  // Whether a value of type `t` owns the slices it holds: it is
  // `@linear` or has a `drop`, so it is never copied (ADR 0048).
  // It owns only the slices it holds itself, or in a part that owns
  // them, as a vec's lease does: a slice reached through a plain record,
  // such as the slabs of a `@linear` heap, is its region's, since nothing
  // gives that record's memory back.
  bool ownsSlices(Type t, unsigned depth = 0) {
    auto rt = mlir::dyn_cast_or_null<RecordType>(t);
    if (!rt || depth > 8 || !(isLinear(t) || hasDrop(t)))
      return false;
    for (Type f : rt.getFieldTypes())
      if (mlir::isa<SliceType>(f) || ownsSlices(f, depth + 1))
        return true;
    return false;
  }

  // Whether a record owns slices, as ownsSlices says, or is linear or has
  // a drop and holds slices in a record of its own, such as a slab built
  // from leases: being linear, it holds them alone (apartOwned).
  bool ownsSlicesWithin(Type t) {
    if (ownsSlices(t))
      return true;
    auto rt = mlir::dyn_cast_or_null<RecordType>(t);
    if (!rt || !(isLinear(t) || hasDrop(t)))
      return false;
    return llvm::any_of(rt.getFieldTypes(),
                        [&](Type f) { return holdsSlices(f); });
  }

  // Whether a value of type t holds a slice, in itself or in a field.
  static bool holdsSlices(Type t, unsigned depth = 0) {
    if (mlir::isa<SliceType>(t))
      return true;
    auto rt = mlir::dyn_cast_or_null<RecordType>(t);
    if (!rt || depth > 8)
      return false;
    return llvm::any_of(rt.getFieldTypes(),
                        [&](Type f) { return holdsSlices(f, depth + 1); });
  }

  bool isLinear(Type t) {
    if (!t || (linear_.empty() && linearGenerics_.empty())) return false;
    if (linear_.count(t.getAsOpaquePointer())) return true;
    if (auto rt = mlir::dyn_cast<RecordType>(t)) {
      llvm::StringRef name = rt.getName();
      if (size_t lt = name.find('<'); lt != llvm::StringRef::npos)
        if (linearGenerics_.count(name.substr(0, lt).str())) return true;
    }
    if (auto rt = mlir::dyn_cast<RecordType>(t))
      for (Type f : rt.getFieldTypes())
        if (isLinear(f)) return true;
    return false;
  }

  // --- lowerings (ADR 0065) -----------------------------------------

  // The `@lower` of `t`'s record type (ADR 0074, section 3), or null.
  const sema::TypeResolver::TypeLowering *typeLowering(Type t) const {
    auto rt = mlir::dyn_cast_or_null<RecordType>(t);
    return rt ? types_.lowering(rt.getName().str()) : nullptr;
  }

  // Whether codegen can hand `t` to MLIR text as one value: an integer, a
  // bool, a float, or a buffer of them, which is one memref, or a record whose
  // type has `@lower`, which is a view of its buffer. Any other record becomes
  // its fields and a buffer of records one buffer per field, so neither
  // has a single value to splice.
  bool spliceable(Type t) {
    if (typeLowering(t))
      return true;
    if (auto a = mlir::dyn_cast<ArrayType>(t))
      t = a.getElementType();
    else if (auto s = mlir::dyn_cast<SliceType>(t))
      t = s.getElementType();
    return mlir::isa<IntType>(t) || isBool(t) || mlir::isa<mlir::FloatType>(t);
  }

  // Checks `@lower` on `fn` and marks it for codegen: the MLIR text, with
  // escapes decoded, as `pia.lower`, the attribute's location as
  // `pia.lower_at` (file:line:col), and each parameter's name as the argument
  // attribute `pia.lower_name`, which the signature rewrites before codegen
  // keep with the argument. Outside a @trusted file, `pia.lower_proved`
  // says the lowering must be proved to refine the contract, since only a
  // @trusted file may have a trusted item (ADR 0065, section 3). The body
  // stays: the verifier proves it, and it is what `--lower=off` and the
  // REPL run.
  bool markLowering(const Node &attr, const sema::FuncSig &sig,
                    mlir::func::FuncOp fn, bool isExtern) {
    const std::string &name = sig.source();
    if (ghost_) {
      fail(attr, "@lower applies only to a function that runs, not to a "
                 "spec function, a lemma or an axiom");
      return false;
    }
    if (isExtern) {
      fail(attr, "a lowered function keeps its Pia body, which is its "
                 "specification and its fallback; a foreign function with "
                 "no body stays '= extern \"symbol\"' (ADR 0065)");
      return false;
    }
    // A generic function's definition comes into an importer with its
    // @lower, which its own module, marked @trusted, already declared; its
    // instances here are trusted items of this program's report too, and
    // need no proof here.
    bool importedDefinition = false;
    if (sig.item)
      for (llvm::StringRef w :
           llvm::split(llvm::StringRef(sig.item->flags), ' '))
        if (w.starts_with("from:"))
          importedDefinition = true;
    const sema::TypeResolver::TypeLowering *resultLowering =
        sig.result ? typeLowering(sig.result) : nullptr;
    if (resultLowering && !resultLowering->vector)
      resultLowering = nullptr;
    if (sig.result && !isUnit(sig.result) && !mlir::isa<IntType>(sig.result) &&
        !isBool(sig.result) && !mlir::isa<mlir::FloatType>(sig.result) &&
        !typeLowering(sig.result)) {
      fail(attr, "a lowered function returns unit, an integer, a float, a "
                 "bool or a value of a type with @lower; '" +
                     name + "' returns " + typeName(sig.result));
      return false;
    }
    bool definesResult = false;
    std::string text = unescapeString(attr.kids[0]->text);
    auto isNameChar = [](char c) {
      return std::isalnum(static_cast<unsigned char>(c)) || c == '_' ||
             c == '\'';
    };
    for (size_t i = 0; i < text.size(); ++i) {
      if (text[i] != '$')
        continue;
      size_t end = i + 1;
      while (end < text.size() && isNameChar(text[end]))
        ++end;
      std::string splice = text.substr(i + 1, end - i - 1);
      if (splice.empty() ||
          std::isdigit(static_cast<unsigned char>(splice[0]))) {
        fail(attr, "a '$' in @lower starts a splice: '$name' is the value of "
                   "the parameter 'name', and '$name.type' its MLIR type");
        return false;
      }
      // `$result` is the lowering's value (ADR 0078, section 2), which
      // codegen returns.
      if (splice == "result") {
        if (!sig.result || isUnit(sig.result)) {
          fail(attr, "@lower splices '$result', the value of a function "
                     "that returns one; '" +
                         name + "' returns unit");
          return false;
        }
        definesResult = true;
        i = end - 1;
        continue;
      }
      auto p = llvm::find_if(
          sig.params, [&](const sema::Param &q) { return q.name == splice; });
      if (p == sig.params.end()) {
        std::string names;
        for (const sema::Param &q : sig.params)
          names += (names.empty() ? "'" : ", '") + q.name + "'";
        fail(attr, "@lower splices '$" + splice + "', but '" + name +
                       "' has no parameter '" + splice + "'" +
                       (names.empty() ? std::string(" (it has none)")
                                      : "; its parameters are " + names));
        return false;
      }
      if (p->spec) {
        fail(attr, "@lower splices '$" + splice +
                       "', a spec parameter, which "
                       "code does not have (ADR 0058)");
        return false;
      }
      if (!spliceable(p->type)) {
        fail(attr, "@lower splices '$" + splice + "', of type " +
                       typeName(p->type) +
                       "; a splice is an integer, a bool, a float, a "
                       "buffer of them, or a value of a type with @lower");
        return false;
      }
      i = end - 1;
    }
    // An `out` or `inout` record is returned with its new value, which
    // MLIR text has no way to give. A lowered type whose elements are a
    // slice is the exception: the lowering writes through the loan, and
    // the record itself, the slice, comes back as it went in.
    std::vector<size_t> through = threaded(sig);
    for (size_t i : through) {
      const sema::Param &p = sig.params[i];
      const sema::TypeResolver::TypeLowering *tl = typeLowering(p.type);
      if (!tl) {
        fail(attr,
             "'" + p.name + "' is '" +
                 (sema::hasModifier(p.modifiers, "out") ? "out" : "inout") +
                 "', so '" + name +
                 "' returns its new value, which a lowering cannot "
                 "give; an 'out' or 'inout' parameter of a lowered "
                 "function is a buffer, or a value of a type with "
                 "@lower whose elements are a slice");
        return false;
      }
      auto rt = mlir::cast<RecordType>(p.type);
      if (tl->vector) {
        fail(attr,
             "'" + p.name + "' is '" +
                 (sema::hasModifier(p.modifiers, "out") ? "out" : "inout") +
                 "', but " + typeName(p.type) +
                 " lowers to a vector, which is a value: return it, "
                 "as in '$result = ...' (ADR 0087)");
        return false;
      }
      if (!mlir::isa<SliceType>(rt.getFieldTypes()[tl->fieldIndex])) {
        fail(attr,
             "'" + p.name + "' is '" +
                 (sema::hasModifier(p.modifiers, "out") ? "out" : "inout") +
                 "', but the elements of " + typeName(p.type) +
                 " are an array, which is part of the value and is "
                 "copied back; give it a slice field, as in "
                 "'data : borrowed(r) mutable [t]', for the lowering "
                 "to write through");
        return false;
      }
    }
    if (!through.empty() && sig.result && !isUnit(sig.result)) {
      fail(attr, "a lowered function with an 'out' or 'inout' value of a "
                 "lowered type returns unit, for now; '" +
                     name + "' returns " + typeName(sig.result));
      return false;
    }
    // A value of a lowered type is returned in its destination, a `moved
    // mutable` parameter of the same type, which the caller gave up and
    // the lowering writes in place (ADR 0074, section 4). A vector is the
    // exception: it is a value, returned whole (ADR 0087).
    std::optional<size_t> dest;
    if (const sema::TypeResolver::TypeLowering *rl =
            sig.result ? typeLowering(sig.result) : nullptr;
        rl && !rl->vector) {
      for (size_t i = 0; i < sig.params.size(); ++i) {
        const sema::Param &p = sig.params[i];
        if (p.type != sig.result || !sema::hasModifier(p.modifiers, "moved") ||
            !sema::hasModifier(p.modifiers, "mutable"))
          continue;
        if (dest) {
          fail(attr, "'" + name + "' has two 'moved mutable' parameters of " +
                         typeName(sig.result) +
                         ", so its lowering has no one destination for its "
                         "result");
          return false;
        }
        dest = i;
      }
      if (!dest) {
        fail(attr, "'" + name + "' returns " + typeName(sig.result) +
                       ", which a lowering writes into its destination, a "
                       "'moved mutable' parameter of that type; '" +
                       name + "' has none (ADR 0074, section 4)");
        return false;
      }
      auto rt = mlir::cast<RecordType>(sig.result);
      if (!mlir::isa<SliceType>(rt.getFieldTypes()[rl->fieldIndex])) {
        fail(attr, "the elements of " + typeName(sig.result) +
                       " are an array, which is part of the value and is "
                       "copied; give it a slice field, as in 'data : "
                       "borrowed(r) mutable [t]', for the lowering to write "
                       "its destination in place");
        return false;
      }
      if (rl->tensor && !definesResult) {
        fail(attr, "'" + name + "' returns a tensor, " + typeName(sig.result) +
                       ", so its lowering gives it as '$result', which "
                       "codegen writes into '" +
                       sig.params[*dest].name + "' (ADR 0074, section 4)");
        return false;
      }
      if (!rl->tensor && definesResult) {
        fail(attr, "'" + name + "' returns a memref, " + typeName(sig.result) +
                       ", which its lowering writes "
                       "through '$" +
                       sig.params[*dest].name +
                       "' rather than giving it as '$result'");
        return false;
      }
    }
    fn->setAttr("pia.lower", b_.getStringAttr(text));
    // As text: the printed IR leaves locations out, so a location attribute
    // would print as an alias nothing defines.
    fn->setAttr("pia.lower_at",
                b_.getStringAttr(file_.str() + ":" +
                                 std::to_string(attr.loc.line) + ":" +
                                 std::to_string(attr.loc.column)));
    if (!trusted_ && !importedDefinition)
      fn->setAttr("pia.lower_proved", b_.getUnitAttr());
    // The function's `@fp` licence covers the float ops of its lowering as
    // it covers those of its body (ADR 0012): codegen puts it on them, and
    // the vectoriser reads it to decide whether a contraction may fuse.
    if (fpFlags_ != mlir::arith::FastMathFlags::none)
      fn->setAttr("pia.lower_fp", mlir::arith::FastMathFlagsAttr::get(
                                      b_.getContext(), fpFlags_));
    for (size_t i = 0; i < sig.params.size(); ++i) {
      fn.setArgAttr(i, "pia.lower_name", b_.getStringAttr(sig.params[i].name));
      if (mlir::DictionaryAttr access = loweringAccess(sig.params[i]))
        fn.setArgAttr(i, "pia.lower_access", access);
      if (llvm::is_contained(through, i))
        fn.setArgAttr(i, "pia.lower_threaded", b_.getUnitAttr());
      if (dest == i)
        fn.setArgAttr(i, "pia.lower_dest", b_.getUnitAttr());
      if (const sema::TypeResolver::TypeLowering *tl =
              typeLowering(sig.params[i].type))
        if (!markTypeLowering(sig.params[i], *tl, fn, i))
          return false;
    }
    // A vector result (ADR 0087) is stored into the buffer codegen gives
    // a record result.
    if (resultLowering)
      fn->setAttr("pia.lower_result_view",
                  loweringView(sig.result, *resultLowering));
    return true;
  }

  // How the meaning of a lowering's ops names parameter `p`'s elements in
  // Pia (ADR 0065, section 3): `path`, the expression that indexes them,
  // `a` for a buffer or `a.data` for a value of a lowered type, and
  // `element`, their type. A scalar has `scalar`. Null for a parameter
  // whose elements are not integers, which no meaning reads.
  mlir::DictionaryAttr loweringAccess(const sema::Param &p) {
    std::string path = p.name;
    Type elems = p.type;
    bool scalar = mlir::isa<IntType>(p.type);
    if (const sema::TypeResolver::TypeLowering *tl = typeLowering(p.type)) {
      path += "." + tl->field;
      elems = mlir::cast<RecordType>(p.type).getFieldTypes()[tl->fieldIndex];
    }
    if (auto a = mlir::dyn_cast<ArrayType>(elems))
      elems = a.getElementType();
    else if (auto sl = mlir::dyn_cast<SliceType>(elems))
      elems = sl.getElementType();
    else if (!scalar)
      return {};
    if (!mlir::isa<IntType>(elems))
      return {};
    llvm::SmallVector<mlir::NamedAttribute> d{
        b_.getNamedAttr("path", b_.getStringAttr(path)),
        b_.getNamedAttr("element", b_.getStringAttr(typeName(elems)))};
    if (scalar)
      d.push_back(b_.getNamedAttr("scalar", b_.getUnitAttr()));
    return b_.getDictionaryAttr(d);
  }

  // What codegen needs to make a value of a lowered type from its buffer:
  // the field, its shape, whether it is a vector, and how to name it.
  mlir::DictionaryAttr
  loweringView(Type t, const sema::TypeResolver::TypeLowering &tl) {
    auto rt = mlir::cast<RecordType>(t);
    llvm::SmallVector<mlir::NamedAttribute> view{
        b_.getNamedAttr("field", b_.getI64IntegerAttr(tl.fieldIndex)),
        b_.getNamedAttr("shape", b_.getDenseI64ArrayAttr(tl.extents)),
        b_.getNamedAttr("type", b_.getStringAttr(rt.getName())),
        b_.getNamedAttr("text", b_.getStringAttr(tl.text)),
        b_.getNamedAttr("at",
                        b_.getStringAttr(file_.str() + ":" +
                                         std::to_string(tl.at.line) + ":" +
                                         std::to_string(tl.at.column)))};
    if (!tl.element.empty())
      view.push_back(b_.getNamedAttr("element", b_.getStringAttr(tl.element)));
    if (tl.vector)
      view.push_back(b_.getNamedAttr("vector", b_.getUnitAttr()));
    if (tl.tensor)
      view.push_back(b_.getNamedAttr("tensor", b_.getUnitAttr()));
    return b_.getDictionaryAttr(view);
  }

  // Marks argument `i`, a value of a lowered type, with the view codegen
  // makes of its buffer, `pia.lower_view`, which ScalarizeRecords moves to
  // the buffer's own argument. A slice's length is not in its type, so
  // the body proves it matches the view, from the type's invariant.
  bool markTypeLowering(const sema::Param &p,
                        const sema::TypeResolver::TypeLowering &tl,
                        mlir::func::FuncOp fn, unsigned i) {
    auto rt = mlir::cast<RecordType>(p.type);
    fn.setArgAttr(i, "pia.lower_view", loweringView(p.type, tl));
    if (!mlir::isa<SliceType>(rt.getFieldTypes()[tl.fieldIndex]))
      return true;
    BindingPtr b = lookup(p.name);
    if (!b)
      return true;
    uint64_t count = 1;
    for (int64_t e : tl.extents)
      count *= static_cast<uint64_t>(e);
    Location l = loc(p.loc);
    Type ft = rt.getFieldTypes()[tl.fieldIndex];
    Value buf = create<FieldOp>(l, ft, b->value, b_.getStringAttr(tl.field));
    Value n = create<FromIndexOp>(l, types_.usize(),
                                  create<LenOp>(l, b_.getIndexType(), buf));
    auto a = create<contract::AssertOp>(
        l, cmp(l, CmpPredicate::eq, n, counterConst(l, count)));
    a->setAttr("pia.claim",
               b_.getStringAttr("'" + p.name + "." + tl.field + "' holds " +
                                std::to_string(count) +
                                " elements, as the @lower of " +
                                typeName(p.type) + " views it"));
    return true;
  }

  // A string literal's text as written, quotes included, to its value.
  static std::string unescapeString(const std::string &spelling) {
    std::string out;
    for (size_t i = 1; i + 1 < spelling.size(); ++i) {
      char c = spelling[i];
      if (c != '\\' || i + 2 >= spelling.size()) {
        out += c;
        continue;
      }
      char e = spelling[++i];
      out += e == 'n' ? '\n' : e == 't' ? '\t' : e;
    }
    return out;
  }

  // --- FFI (#55) -------------------------------------------------------

  // Whether `body` is `extern "symbol"`, and the symbol.
  static bool externSymbol(const Node &body, std::string &symbol) {
    if (body.kind != NodeKind::Apply || body.kids.size() != 2) return false;
    const Node &f = *body.kids[0], &s = *body.kids[1];
    if (f.kind != NodeKind::Name || f.text != "extern" || !f.flags.empty() ||
        s.kind != NodeKind::StringLit)
      return false;
    symbol = s.text;
    if (symbol.size() >= 2 && symbol.front() == '"' && symbol.back() == '"')
      symbol = symbol.substr(1, symbol.size() - 2);
    return true;
  }

  bool foreignType(Type t) {
    if (mlir::isa<IntType>(t) || isBool(t) || isFloat(t))
      return true;
    // A function reference of a distinct arrow type is a C function
    // pointer (ADR 0071, step 3): C calls back through it, or gives one.
    if (arrowField(t))
      return true;
    // An `option` of one is C's nullable function pointer.
    if (oneAddressTag(t))
      return true;
    if (mlir::isa<ArrayType, SliceType>(t))
      return mlir::isa<IntType>(elementType(t)) || isFloat(elementType(t));
    return false;
  }

  // The payload of the constructor that holds the reference in an
  // `option` of one, from the variant down to the reference: each record
  // type and the name of its one field.
  std::vector<std::pair<Type, std::string>> oneAddressPath(Type t) {
    std::vector<std::pair<Type, std::string>> path;
    unsigned some = *oneAddressTag(t);
    for (const sema::Ctor *c : types_.ctorsOf(t))
      if (c->tag == some)
        path.push_back({t, c->name});
    Type leaf = mlir::cast<RecordType>(t).getFieldTypes()[1];
    while (auto r = mlir::dyn_cast<RecordType>(leaf)) {
      path.push_back({r, r.getFieldNames()[0].str()});
      leaf = r.getFieldTypes()[0];
    }
    return path;
  }

  // A C variadic function's arguments after its named ones are promoted
  // by C: integers narrower than an int and bools become an int, which
  // the callee reads with va_arg. Pia does not promote silently, so those
  // types are errors, and the declaration says the type C reads
  // (ADR 0051, section 6).
  bool checkVariadic(const sema::FuncSig &sig) {
    if (*variadic_ > sig.params.size()) {
      fail(*variadicNode_, "@variadic(" + std::to_string(*variadic_) +
                               ") names more parameters than the "
                               "declaration has");
      return false;
    }
    for (size_t i = *variadic_; i < sig.params.size(); ++i) {
      const sema::Param &p = sig.params[i];
      if (mlir::isa<ArrayType, SliceType>(p.type))
        continue;
      // C promotes a float to a double, which f64 is.
      if (p.type.isF64())
        continue;
      if (p.type.isF32()) {
        diags_.error(p.loc, "'" + p.name +
                                "' is a variadic argument of a C "
                                "function, which C promotes to double, so it "
                                "must be an f64, not an f32");
        return false;
      }
      auto it = mlir::dyn_cast<IntType>(p.type);
      if (it && it.getStorageWidth() >= 32)
        continue;
      diags_.error(p.loc,
                   "'" + p.name +
                       "' is a variadic argument of a C "
                       "function, which C promotes to int, so it must be "
                       "an integer of 32 bits or more, or a buffer: give "
                       "it the type the function reads, such as i32 or "
                       "u32, instead of " +
                       typeName(p.type));
      return false;
    }
    return true;
  }

  // An extern's body: the C call, with the parameters as its arguments.
  R genForeign(const Node &body, const std::string &symbol,
               const sema::FuncSig &sig, Block *entry) {
    if (symbol.empty() ||
        !llvm::all_of(symbol, [](char c) {
          return std::isalnum(static_cast<unsigned char>(c)) || c == '_';
        }))
      return fail(*body.kids[1], "a C symbol is letters, digits and '_'");
    if (length_)
      return genForeignSlice(body, symbol, sig, entry);
    for (const sema::Param &p : sig.params)
      if (!foreignType(p.type)) {
        diags_.error(p.loc, "a foreign function takes integers, floats, "
                            "bools and buffers of integers or floats for "
                            "now, but '" +
                                p.name + "' has type " + typeName(p.type));
        return std::nullopt;
      }
    if (!sig.result || !(isUnit(sig.result) || mlir::isa<IntType>(sig.result) ||
                         isBool(sig.result) || isFloat(sig.result) ||
                         arrowField(sig.result) || oneAddressTag(sig.result)))
      return fail(body, "a foreign function returns unit, an integer, a "
                        "float, a bool, a function reference of a distinct "
                        "arrow type or an 'option' of one for now");
    if (variadic_ && !checkVariadic(sig))
      return std::nullopt;
    if (deref_ && !mlir::isa<IntType>(sig.result))
      return fail(*deref_, "@deref reads an integer through the pointer C "
                           "returns, so the result must be an integer");
    // C sees a distinct arrow type's reference, its one field, as the
    // function pointer it is.
    Location l = loc(body);
    auto raw = [&](Type t) -> Type {
      if (arrowField(t))
        return mlir::cast<RecordType>(t).getFieldTypes()[0];
      if (oneAddressTag(t)) {
        auto [last, field] = oneAddressPath(t).back();
        auto lr = mlir::cast<RecordType>(last);
        return lr.getFieldTypes()[*lr.fieldIndex(field)];
      }
      return t;
    };
    llvm::SmallVector<Type> results;
    if (!isUnit(sig.result))
      results.push_back(raw(sig.result));
    llvm::SmallVector<Value> args;
    for (Value a : entry->getArguments()) {
      Type t = a.getType();
      if (std::optional<std::string> f = arrowField(t))
        a = create<FieldOp>(l, raw(t), a, b_.getStringAttr(*f));
      if (std::optional<unsigned> some = oneAddressTag(t)) {
        auto rt = mlir::cast<RecordType>(t);
        Value tag = create<FieldOp>(l, rt.getFieldTypes()[0], a,
                                    b_.getStringAttr("tag"));
        Value ref = a;
        for (auto &[rec, field] : oneAddressPath(t)) {
          auto r = mlir::cast<RecordType>(rec);
          ref = create<FieldOp>(l, r.getFieldTypes()[*r.fieldIndex(field)], ref,
                                b_.getStringAttr(field));
        }
        a = create<ToOneAddressOp>(l, raw(t), tag, ref,
                                   b_.getI64IntegerAttr(*some));
      }
      args.push_back(a);
    }
    auto op = create<ForeignOp>(l, results, b_.getStringAttr(symbol), args);
    if (variadic_)
      op->setAttr("pia.variadic", b_.getI64IntegerAttr(*variadic_));
    if (deref_)
      op->setAttr("pia.deref", b_.getUnitAttr());
    if (results.empty()) return unit();
    if (arrowField(sig.result))
      return TV{
          create<RecordOp>(l, sig.result, mlir::ValueRange{op.getResult(0)})
              .getResult(),
          sig.result};
    // C's nullable function pointer: the tag says whether it is `NULL`,
    // and the reference is the address, which nothing reads when it is.
    if (std::optional<unsigned> some = oneAddressTag(sig.result)) {
      auto rt = mlir::cast<RecordType>(sig.result);
      Value tag = create<FromOneAddressOp>(
          l, rt.getFieldTypes()[0], op.getResult(0),
          b_.getI64IntegerAttr(*some), b_.getI64IntegerAttr(1 - *some));
      std::vector<std::pair<Type, std::string>> path =
          oneAddressPath(sig.result);
      Value v = op.getResult(0);
      for (size_t k = path.size(); k-- > 1;)
        v = create<RecordOp>(l, path[k].first, mlir::ValueRange{v}).getResult();
      return TV{
          create<RecordOp>(l, sig.result, mlir::ValueRange{tag, v}).getResult(),
          sig.result};
    }
    return TV{op.getResult(0), sig.result};
  }

  // A foreign function with `@length(n)`: C returns a pointer to `n`
  // elements, or a null or all-ones pointer when it fails, as `malloc` and
  // `mmap` do. The call gives a slice of the `n` elements, or an empty
  // slice when it failed, so the caller checks `len r = n`. The verifier
  // sees a new buffer, of length `n` or 0, overlapping no other: the
  // foreign function's contract, trusted as every extern's is.
  R genForeignSlice(const Node &body, const std::string &symbol,
                    const sema::FuncSig &sig, Block *entry) {
    auto sl = mlir::dyn_cast_or_null<SliceType>(sig.result);
    if (!sl || !mlir::isa<IntType>(sl.getElementType()))
      return fail(*length_, "@length gives a slice of the elements C points "
                            "to, so the result must be a slice of integers, "
                            "as in '[u8]'");
    std::string name = length_->kids[0]->text;
    std::optional<size_t> at;
    for (size_t i = 0; i < sig.params.size(); ++i)
      if (sig.params[i].name == name)
        at = i;
    if (!at || !mlir::isa<IntType>(sig.params[*at].type))
      return fail(*length_, "@length names the integer parameter that "
                            "counts the elements, but '" +
                                name + "' is not one");
    // A record parameter is what the result is borrowed from, such as the
    // address space pages are mapped into: it is Pia's, and C does not
    // see it.
    Location l = loc(body);
    llvm::SmallVector<Value> args;
    for (auto [p, a] : llvm::zip_equal(sig.params, entry->getArguments())) {
      if (mlir::isa<RecordType>(p.type))
        continue;
      if (!foreignType(p.type)) {
        diags_.error(p.loc, "a foreign function takes integers, floats, "
                            "bools and buffers of integers or floats for "
                            "now, but '" +
                                p.name + "' has type " + typeName(p.type));
        return std::nullopt;
      }
      args.push_back(a);
    }
    Type addrType = types_.usize();
    auto op = create<ForeignOp>(l, mlir::TypeRange{addrType},
                                b_.getStringAttr(symbol), args);
    Value n = toIndex(l, entry->getArgument(*at));
    auto view = create<ViewOp>(l, sl, op.getResult(0), n);
    view->setAttr("pia.may_fail", b_.getUnitAttr());
    return TV{view.getResult(), sl};
  }

  // The body of a box's own op (ADR 0046): one `pia.box_pack`,
  // `pia.box_call`, `pia.box_holds`, `pia.box_unpack`, `pia.box_empty` or
  // `pia.box_drop` of the parameters, which codegen lowers through the
  // boxed type's descriptor.
  R genBoxOp(const Node &body, const BoxOp &box, const sema::FuncSig &sig,
             Block *entry) {
    llvm::SmallVector<Type> results;
    if (!isUnit(sig.result))
      results.push_back(sig.result);
    llvm::SmallVector<Value> args(entry->getArguments().begin(),
                                  entry->getArguments().end());
    mlir::Operation *op;
    if (box.kind == BoxOp::Pack) {
      llvm::SmallVector<mlir::Attribute> thunks;
      for (const std::string &t : box.thunks)
        thunks.push_back(b_.getStringAttr(t));
      mlir::StringAttr drop;
      if (!box.drop.empty())
        drop = b_.getStringAttr(box.drop);
      mlir::StringAttr lease;
      if (!box.lease.empty())
        lease = b_.getStringAttr(box.lease);
      op = create<BoxPackOp>(loc(body), results,
                             b_.getStringAttr(box.descriptor),
                             b_.getArrayAttr(thunks), drop, lease, args)
               .getOperation();
      // The object is the last parameter, after a lease's block.
      if (options_.debugNames && !results.empty() && !sig.params.empty() &&
          sig.params.back().type) {
        auto &held = debugBoxes_[sema::typeName(results.front())];
        mlir::Attribute entry = b_.getDictionaryAttr(
            {b_.getNamedAttr("descriptor", b_.getStringAttr(box.descriptor)),
             b_.getNamedAttr("type",
                             mlir::TypeAttr::get(sig.params.back().type))});
        if (!llvm::is_contained(held, entry))
          held.push_back(entry);
      }
    } else if (box.kind == BoxOp::Give) {
      if (results.size() != 1)
        return fail(body, "a box's give returns one block");
      op = create<BoxGiveOp>(loc(body), results.front(),
                             b_.getStringAttr(box.lease), args)
               .getOperation();
      op->setAttr("pia.words", b_.getI64IntegerAttr(box.words));
    } else if (box.kind == BoxOp::Holds) {
      mlir::IntegerAttr entries;
      if (box.emptyBlock)
        entries = b_.getI64IntegerAttr(box.entry);
      op = create<BoxHoldsOp>(loc(body), b_.getStringAttr(box.descriptor),
                              entries, args)
               .getOperation();
    } else if (box.kind == BoxOp::Unpack) {
      op = create<BoxUnpackOp>(loc(body), results, args).getOperation();
    } else if (box.kind == BoxOp::Drop) {
      op = create<BoxDropOp>(loc(body), args).getOperation();
    } else if (box.kind == BoxOp::Empty) {
      op = create<BoxEmptyOp>(loc(body), results,
                              b_.getStringAttr(box.descriptor),
                              b_.getI64IntegerAttr(box.entry), args)
               .getOperation();
    } else {
      op =
          create<BoxCallOp>(loc(body), results, b_.getI64IntegerAttr(box.entry),
                            b_.getI64IntegerAttr(box.words), args)
              .getOperation();
      if (!box.direct.empty())
        op->setAttr("pia.direct", b_.getStringAttr(box.direct));
    }
    if (results.empty())
      return unit();
    return TV{op->getResult(0), sig.result};
  }

  // `unsafe f x`: a call of a foreign function that has no contract. The
  // caller vouches for it; the verifier assumes nothing it does.
  R genUnsafe(const Node &n, Type expected) {
    if (n.kids.size() < 2 || n.kids[1]->kind != NodeKind::Name)
      return fail(n, "'unsafe' marks one call, as in 'unsafe f x'");
    if (n.kids[1]->text == "view" && n.kids[1]->flags.empty() &&
        !lookup("view") && overloadSet("view").empty())
      return genView(n, expected);
    syntax::NodePtr call;
    if (n.kids.size() == 2) {
      call = syntax::clone(*n.kids[1]);
    } else {
      call = syntax::makeNode(NodeKind::Apply, n.kids[1]->loc);
      for (size_t i = 1; i < n.kids.size(); ++i)
        call->add(syntax::clone(*n.kids[i]));
    }
    const Node *c = keep(std::move(call));
    const Node *saved = unsafeAt_;
    unsafeAt_ = c;
    R r = genExpr(*c, Type());
    unsafeAt_ = saved;
    return r;
  }

  // `unsafe view addr n`: the n elements at the address addr, such as the
  // pages a foreign `mmap` returned. The caller vouches that the memory is
  // there and overlaps no other buffer; the view may be written, and it
  // borrows nothing, since the foreign code that made it owns it.
  R genView(const Node &n, Type expected) {
    if (n.kids.size() != 4)
      return fail(n, "'unsafe view' takes an address and a length, as in "
                     "'unsafe view addr n'");
    auto sl = mlir::dyn_cast_or_null<SliceType>(expected);
    if (!sl || !mlir::isa<IntType>(sl.getElementType()))
      return fail(n, "'unsafe view' needs its slice type from the context, "
                     "a slice of integers, as in 'let mem : [u8] = unsafe "
                     "view addr n'");
    R addr = genExpr(*n.kids[2], types_.usize());
    if (!addr) return addr;
    addr = coerce(*addr, types_.usize(), *n.kids[2]);
    if (!addr) return addr;
    auto len = genIndexValue(*n.kids[3]);
    if (!len) return std::nullopt;
    auto op = create<ViewOp>(loc(n), sl, addr->value, *len);
    op->setAttr("pia.unsafe", b_.getUnitAttr());
    writable_.insert(&n);
    return TV{op.getResult(), sl};
  }

  // The bytes an element of a plain type takes, of which every bit
  // pattern is a value: a whole integer type, `u32` or `i32` but not
  // `int{0..9}`, or a float. 0 for any other type. A power of two, as
  // codegen lays elements out.
  static uint64_t plainBytes(Type t) {
    unsigned bits = 0;
    if (auto it = mlir::dyn_cast_or_null<IntType>(t)) {
      unsigned w = it.getStorageWidth();
      llvm::APInt lo = it.getLo().sextOrTrunc(kWidth),
                  hi = it.getHi().sextOrTrunc(kWidth);
      bool whole =
          (lo.isZero() && hi == llvm::APInt::getMaxValue(w).zext(kWidth)) ||
          (lo == llvm::APInt::getSignedMinValue(w).sext(kWidth) &&
           hi == llvm::APInt::getSignedMaxValue(w).sext(kWidth));
      if (whole)
        bits = w;
    } else if (auto ft = mlir::dyn_cast_or_null<mlir::FloatType>(t)) {
      bits = ft.getWidth();
    }
    if (bits == 0)
      return 0;
    return llvm::PowerOf2Ceil(std::max(1u, (bits + 7) / 8));
  }

  // The bytes an element of `t` takes in a buffer, for `cast` and
  // `size_of t` in code: a plain type's, or a bool's or a ranged
  // integer's, whose storage holds bit patterns that are not values, so a
  // cast to them fills the view first. 0 for any other type, such as a
  // type parameter's stand-in or a record.
  uint64_t elementBytes(Type t) {
    if (uint64_t n = plainBytes(t))
      return n;
    if (uint64_t n = recordBytes(t))
      return n;
    if (t && t == types_.boolType())
      return 1;
    if (auto it = mlir::dyn_cast_or_null<IntType>(t))
      return llvm::PowerOf2Ceil(std::max(1u, (it.getStorageWidth() + 7) / 8));
    return 0;
  }

  // The bytes an element of a record of slices and integers takes in a
  // buffer, such as a lease (ADR 0116, step 1): codegen lays a buffer of
  // records out as one buffer per field, and a buffer of slices as their
  // addresses, then their lengths, so an element takes the sum of its
  // fields' sizes, a slice 16 bytes. 0 for any other record. A cast lays
  // the fields' buffers out largest first, so each stays aligned
  // (ScalarizeRecords' view lowering), and fills every element: an empty
  // slice and the integers' defaults, so a buffer of leases from the heap
  // starts owning nothing.
  uint64_t recordBytes(Type t) {
    auto rt = mlir::dyn_cast_or_null<RecordType>(t);
    if (!rt || rt.getFieldTypes().empty())
      return 0;
    uint64_t total = 0;
    for (auto [i, f] : llvm::enumerate(rt.getFieldTypes())) {
      // A spec field (ADR 0058), or a spec-only one such as a lease's
      // owner, takes no bytes.
      if (rt.isSpecField(i) ||
          mlir::isa<UnboundedIntType, RealType, SortType>(f))
        continue;
      if (auto s = mlir::dyn_cast<SliceType>(f)) {
        uint64_t b = sliceBytes(s.getElementType());
        if (b == 0)
          return 0;
        total += b;
        continue;
      }
      uint64_t b = scalarBytes(f);
      if (b == 0)
        return 0;
      total += b;
    }
    return total;
  }

  // The bytes a slice field takes in a buffer of records: its address and
  // length, 16 bytes, for each field of its elements that code keeps, since
  // a slice of records is a slice per field. A slice of plain elements, or
  // of a type parameter's stand-in (a record with no fields), which each
  // instance makes plain, is one. 0 for a slice of slices.
  uint64_t sliceBytes(Type e) {
    auto er = mlir::dyn_cast<RecordType>(e);
    if (mlir::isa<SliceType>(e))
      return 0;
    if (!er || er.getFieldTypes().empty())
      return 16;
    uint64_t total = 0;
    for (auto [i, f] : llvm::enumerate(er.getFieldTypes())) {
      if (er.isSpecField(i) ||
          mlir::isa<UnboundedIntType, RealType, SortType>(f))
        continue;
      if (mlir::isa<RecordType>(f)) {
        uint64_t b = sliceBytes(f);
        if (b == 0)
          return 0;
        total += b;
        continue;
      }
      if (mlir::isa<SliceType>(f) || scalarBytes(f) == 0)
        return 0;
      total += 16;
    }
    return total;
  }

  // The bytes a scalar field takes in a buffer: an integer's storage, a
  // float's width, a bool's byte. 0 for anything else.
  uint64_t scalarBytes(Type f) {
    if (f == types_.boolType())
      return 1;
    if (auto ft = mlir::dyn_cast<mlir::FloatType>(f))
      return ft.getWidth() / 8;
    if (auto it = mlir::dyn_cast<IntType>(f))
      return llvm::PowerOf2Ceil(std::max(1u, (it.getStorageWidth() + 7) / 8));
    return 0;
  }

  // The alignment a cast's bytes need for a buffer of records: its
  // largest field's, a slice's address being a word.
  uint64_t recordAlign(Type t) {
    uint64_t a = 1;
    auto rt = mlir::cast<RecordType>(t);
    for (auto [i, f] : llvm::enumerate(rt.getFieldTypes())) {
      if (rt.isSpecField(i) ||
          mlir::isa<UnboundedIntType, RealType, SortType>(f))
        continue;
      uint64_t bytes = mlir::isa<SliceType>(f) ? 8 : scalarBytes(f);
      a = std::max<uint64_t>(a, std::min<uint64_t>(8, bytes));
    }
    return a;
  }

  // `size_of t` in code: the bytes an element of `t` takes in a buffer, a
  // constant. Of a type parameter it is known only at each instance, so a
  // generic that asks is proved at each instance.
  // A dotted name, `Pia.Mem.Pool.lease`, as one name's text, or "".
  static std::string dottedName(const Node &n) {
    if (n.kind == NodeKind::Name)
      return n.text;
    if (n.kind == NodeKind::Field && n.kids.size() == 1) {
      std::string base = dottedName(*n.kids[0]);
      return base.empty() ? base : base + "." + n.text;
    }
    return "";
  }

  // `size_of (Pia.Mem.Pool.lease (node u64) r)`: an applied type, parsed
  // as an application of names, as the type node it spells. Its region
  // arguments, which the region pass strips from types but not from
  // expressions, name no type and are left out: a size has no region.
  syntax::NodePtr typeNodeOf(const Node &a) {
    if (a.kind == NodeKind::Apply) {
      auto app = syntax::makeNode(NodeKind::TypeApp, a.loc, "");
      for (const auto &k : a.kids) {
        auto arg = typeNodeOf(*k);
        if (!arg)
          return nullptr;
        if (!app->kids.empty() && arg->kind == NodeKind::TypeName) {
          size_t errors = diags_.count();
          bool type = static_cast<bool>(types_.resolve(*arg));
          diags_.truncate(errors);
          if (!type)
            continue;
        }
        app->add(std::move(arg));
      }
      return app;
    }
    std::string name = dottedName(a);
    if (name.empty())
      return nullptr;
    return syntax::makeNode(NodeKind::TypeName, a.loc, name);
  }

  Type appliedOperandType(const Node &a) {
    if (a.kind != NodeKind::Apply)
      return {};
    auto app = typeNodeOf(a);
    if (!app)
      return {};
    size_t errors = diags_.count();
    Type t = types_.resolve(*app);
    diags_.truncate(errors);
    return t;
  }

  R genSizeOf(const Node &n, Type expected) {
    const Node &a = *n.kids[1];
    Type t = boundOperandType(a);
    if (!t)
      t = appliedOperandType(a);
    if (!t)
      return fail(a, "'size_of' takes a type, as in 'size_of u32'");
    uint64_t bytes = elementBytes(t);
    // Checked over a stand-in, or a record that holds one, such as
    // `Pia.Mem.Pool.lease t r`, the size is known only at each instance,
    // which is where the generic is then proved.
    if (checking_ && (standIns_.contains(t) || mentionsStandIn(t))) {
      perInstance_ =
          "'size_of " + typeName(t) + "' is known only at each instance";
      bytes = 1;
    }
    if (bytes == 0)
      return fail(a, "'size_of " + a.text +
                         "' is known only for integer, "
                         "float and bool types, and at each instance of a type "
                         "parameter");
    auto lit = syntax::makeNode(NodeKind::IntLit, n.loc, std::to_string(bytes));
    return genExpr(*keep(std::move(lit)),
                   expected ? expected : Type(types_.usize()));
  }

  // `cast b`: the elements of `b` seen as elements of another plain type,
  // the slice type the context gives, `let w : [u32] = cast b` (ADR 0100,
  // amendment, section 8). Plain types are whole integer types and
  // floats, of which every bit pattern is a value, so nothing read
  // through the view is outside its type. `b` must hold a whole number of
  // the new elements, a goal. Alignment is checked when the cast runs, a
  // mask and a compare, since the verifier does not follow addresses:
  // memory not aligned for the new elements gives an empty view, so a
  // caller tests the view's length, as for a foreign `@length`. The view
  // is a loan of `b`, so `b` keeps still while it is live, and what is
  // written through it reaches `b`.
  R genCast(const Node &n, Type expected) {
    auto sl = mlir::dyn_cast_or_null<SliceType>(expected);
    uint64_t size = sl ? elementBytes(sl.getElementType()) : 0;
    if (size == 0 && checking_ && sl &&
        standIns_.contains(sl.getElementType())) {
      perInstance_ =
          "a 'cast' to " + typeName(sl) + " is made at each instance";
      size = 1;
    }
    if (size == 0)
      return fail(n, "'cast' needs its slice type from the context, a slice "
                     "of integers, floats or bools, as in 'let w : [u32] = "
                     "cast b'");
    // A bool or a ranged integer has bit patterns that are not values, and
    // the bytes may hold anything, such as another type's elements from a
    // block given back to the heap: the view is filled with the type's
    // default when the cast runs, so every element is a value.
    std::optional<int64_t> fill;
    if (plainBytes(sl.getElementType()) == 0) {
      if (auto it = mlir::dyn_cast<IntType>(sl.getElementType()))
        fill = it.contains(llvm::APInt(kWidth, 0))
                   ? 0
                   : it.getLo().sextOrTrunc(kWidth).getSExtValue();
      else
        fill = 0;
    }
    const Node &arg = *n.kids[1];
    R b = genExpr(arg, Type());
    if (!b)
      return b;
    auto bs = mlir::dyn_cast<SliceType>(b->type);
    uint64_t from = bs ? elementBytes(bs.getElementType()) : 0;
    if (from == 0 && checking_ && bs &&
        standIns_.contains(bs.getElementType())) {
      perInstance_ =
          "a 'cast' of " + typeName(b->type) + " is made at each instance";
      from = 1;
    }
    if (from == 0)
      return fail(arg, "'cast' views a slice of integers, floats or bools, "
                       "such as '[u8]', found " +
                           typeName(b->type));
    // A buffer of records of slices and integers is made from bytes and
    // given back as bytes (ADR 0116, step 1): its size is not a power of
    // two, so it is cast to and from '[u8]' only.
    bool toRecord = recordBytes(sl.getElementType()) != 0;
    bool fromRecord = recordBytes(bs.getElementType()) != 0;
    if ((toRecord && from != 1) || (fromRecord && size != 1))
      return fail(n, "a buffer of records is cast from bytes and back to "
                     "bytes, '[u8]', as in 'let w : [lease u64] = cast b'");
    if (fill && !contract_ && !ghost_ && !writable(arg))
      return fail(arg,
                  "a cast to " + typeName(sl) +
                      " fills the view with "
                      "the type's default, since not every bit pattern is "
                      "a value, so the slice must be writable, as an 'out' "
                      "or 'inout' parameter or an allocator's bytes are");
    Location l = loc(n);
    Type usize = types_.usize();
    auto mode = OverflowModeAttr::get(&ctx_, overflow_);
    Value have = create<FromIndexOp>(
        l, usize, create<LenOp>(l, b_.getIndexType(), b->value));
    std::string what = typeName(sl.getElementType());
    // Sizes are powers of two, so one divides the other: k old elements
    // make a new one, or one old element makes k new ones.
    Value count;
    if (from <= size) {
      Value k = counterConst(l, size / from);
      if (!contract_ && !ghost_) {
        auto whole = create<contract::AssertOp>(
            l, cmp(l, CmpPredicate::eq, create<RemOp>(l, usize, have, k, mode),
                   counterConst(l, 0)));
        whole->setAttr("pia.claim",
                       b_.getStringAttr("the slice is a whole number of '" +
                                        what + "' (" + std::to_string(size) +
                                        " bytes each)"));
      }
      count = create<DivOp>(l, usize, have, k, mode);
    } else {
      // A slice's bytes fit in the address space, so its length times its
      // element's size is a usize: a fact of memory, not of the program.
      if (!contract_ && !ghost_) {
        llvm::APInt top =
            mlir::cast<IntType>(usize).getHi().zextOrTrunc(kWidth).udiv(
                llvm::APInt(kWidth, from));
        derivedAssume(l, cmp(l, CmpPredicate::le, have,
                             counterConst(l, top.getZExtValue())));
      }
      count = create<MulOp>(l, usize, have, counterConst(l, from / size), mode);
    }
    Value at = create<FromIndexOp>(
        l, usize, create<AddressOp>(l, b_.getIndexType(), b->value));
    auto op = create<ViewOp>(l, sl, at, toIndex(l, count));
    // The view covers its source's bytes and no others, so the overlap
    // checks may count it as a span of the source (castSource).
    op->setAttr("pia.within", b_.getUnitAttr());
    // A record's fields are laid out largest first, each aligned to its
    // own size, at most a word.
    op->setAttr("pia.align",
                b_.getI64IntegerAttr(toRecord ? recordAlign(sl.getElementType())
                                              : size));
    if (fill)
      op->setAttr("pia.fill", b_.getI64IntegerAttr(*fill));
    if (!contract_ && !ghost_) {
      // A local that only holds a loan from a region, such as bytes from
      // an allocator, is moved into the view, which is then lent from the
      // region: the local cannot be used again, so the two never alias,
      // and the view may outlive the local (ADR 0100, amendment, section
      // 8: `cast` takes the bytes and lends the view).
      BindingPtr own = arg.kind == NodeKind::Name && arg.flags.empty()
                           ? lookup(arg.text)
                           : nullptr;
      // A `mutable` one too, which a fill needs (#1166): once moved, it is
      // not read again, so the view is the only way to its bytes.
      if (own && !own->isParam && !own->lenders.empty() &&
          llvm::all_of(own->lenders,
                       [](const BindingPtr &x) { return x && x->region; })) {
        if (own->loopDepth < loopDepth_)
          return fail(arg,
                      "'" + arg.text +
                          "' is moved into the view inside "
                          "a loop, so the next iteration would use it after "
                          "the move; bind it inside the loop");
        moved_[own] = Move{arg.loc,   "moved into a 'cast'", false, &arg, false,
                           loopDepth_};
        lent_[&n] = own->lenders;
        if (writable(arg))
          writable_.insert(&n);
        return TV{op.getResult(), sl};
      }
      Lenders lenders = storageOf(arg);
      if (lenders.empty())
        return fail(arg, "'cast' lends its view from the slice, so it must "
                         "be a named value, whose scope the loan can end in; "
                         "bind it with 'let' first");
      lent_[&n] = std::move(lenders);
      if (writable(arg))
        writable_.insert(&n);
    }
    return TV{op.getResult(), sl};
  }

  // --- `drop` (#85) -----------------------------------------------------

  // A type has a drop when a `drop (x : moved t) : unit` is in scope: the
  // `Drop` concept, met by name like any other (ADR 0034). A generic one,
  // such as `drop (t : type) (b : moved box t)`, gives a drop to each type
  // its parameter deduces, as it would meet a requirement.
  bool hasDrop(Type t) { return !dropFor(t).empty(); }

  // The name to call to drop a `t`, or nothing. A type of another module,
  // `Pia.Mem.Box.box<u8>`, is dropped by that module's drop, as an
  // importer would not otherwise see it.
  std::string dropFor(Type t) {
    if (!t || copied(t))
      return "";
    if (meetsDrop(overloadSet("drop"), t))
      return "drop";
    std::string from = moduleOf(t);
    if (!from.empty() && meetsDrop(overloadSet(from + ".drop"), t))
      return from + ".drop";
    return "";
  }

  // The module that defines the record `t`, from its name: "Pia.Mem.Box"
  // for `Pia.Mem.Box.box<u8>`, or nothing for one of this program.
  static std::string moduleOf(Type t) {
    auto rec = mlir::dyn_cast<RecordType>(t);
    if (!rec)
      return "";
    llvm::StringRef name = rec.getName();
    name = name.take_until([](char c) { return c == '<'; });
    size_t dot = name.rfind('.');
    return dot == llvm::StringRef::npos ? "" : name.take_front(dot).str();
  }

  bool meetsDrop(const std::vector<sema::FuncSig *> &set, Type t) {
    for (const sema::FuncSig *f : set)
      if (!f->isGeneric() && f->params.size() == 1 &&
          f->params[0].type == t &&
          sema::hasModifier(f->params[0].modifiers, "moved") &&
          f->result && isUnit(f->result))
        return true;
    for (sema::FuncSig *f : set) {
      if (!f->isGeneric())
        continue;
      std::vector<const Node *> ps = valueParamsOf(*f);
      if (ps.size() != 1 || ps[0]->kids.empty() ||
          ps[0]->kids[0]->kind != NodeKind::Annot ||
          !sema::hasModifier(ps[0]->kids[0]->kids[0]->text, "moved"))
        continue;
      std::map<std::string, Type> bound;
      if (!types_.unify(*ps[0]->kids[0], t, f->typeParams, bound))
        continue;
      if (genericMeeting(*f, {t}, {ps[0]->kids[0]->kids[0]->text},
                         types_.unitType()))
        return true;
    }
    return false;
  }

  bool needsDrop(const BindingPtr &b) {
    // A ref's `drop` only ends its loan where the reader can see it, so it
    // is called only when written: an implicit one at the end of its scope
    // would keep the loan alive to there.
    return !contract_ && !ghost_ && b->name.find('#') == std::string::npos &&
           b->type != dropping_ && !isRefType(b->type) && b->refMode.empty() &&
           !b->borrowedPart && (hasDrop(b->type) || dropsFields(b->type));
  }

  // Whether a `t` with no drop of its own holds a field that has one, in
  // it or in a record field of it: such a value is dropped by dropping
  // those fields (ADR 0072, section 3), so it owns them as a value with a
  // drop does (#1241). A @linear value is consumed instead, and a variant
  // is taken apart by `match`.
  bool dropsFields(Type t) {
    auto rt = mlir::dyn_cast_or_null<RecordType>(t);
    if (!rt || types_.isVariant(rt) || copied(t) || hasDrop(t) || isLinear(t) ||
        isRefType(t))
      return false;
    for (auto [j, ft] : llvm::enumerate(rt.getFieldTypes()))
      if (!rt.isSpecField(j) && (hasDrop(ft) || dropsFields(ft)))
        return true;
    return false;
  }

  // The paths of the fields `dropsFields` finds in `t`, in declaration
  // order, depth first, as the drop walk visits them (ADR 0072).
  void droppedFields(Type t, std::vector<std::string> &path,
                     std::vector<std::vector<std::string>> &out) {
    auto rt = mlir::cast<RecordType>(t);
    for (auto [j, name] : llvm::enumerate(rt.getFieldNames())) {
      Type ft = rt.getFieldTypes()[j];
      if (rt.isSpecField(j))
        continue;
      path.push_back(name.getValue().str());
      if (hasDrop(ft))
        out.push_back(path);
      else if (dropsFields(ft))
        droppedFields(ft, path, out);
      path.pop_back();
    }
  }

  const Node *keep(syntax::NodePtr n) {
    const Node *p = n.get();
    matchTrees_.push_back(std::move(n));  // diagnostics may point into it
    return p;
  }

  // `#region n`, the memory of a `with_arena`: n fresh, zeroed bytes. The
  // arena's `mem` holds a view of them, which is what a value allocated
  // in the arena borrows.
  // Regions live on the stack, so they are kept small; larger ones wait
  // for pages over mmap.
  static constexpr uint64_t kMaxRegion = 1 << 20;
  R genRegion(const Node &n, Type expected) {
    auto sl = mlir::dyn_cast_or_null<SliceType>(expected);
    if (!sl) return fail(n, "internal error: a region needs a slice type");
    auto lit = sema::parseIntLiteral(n.kids[1]->text);
    if (!lit || !lit->suffix.empty() || lit->value.getActiveBits() > 63)
      return fail(*n.kids[1], "an arena's size must be an integer literal "
                              "without a suffix, as in 'with_arena 256 ...'");
    uint64_t size = lit->value.getZExtValue();
    if (size > kMaxRegion)
      return fail(*n.kids[1], "an arena lives on the stack, so it can hold "
                              "at most " + std::to_string(kMaxRegion) +
                              " bytes for now");
    lentTypes_.insert(sl.getAsOpaquePointer());
    auto t = ArrayType::get(&ctx_, size, sl.getElementType());
    return TV{create<RegionOp>(loc(n), t), t};
  }

  // `drop x`, marked so that it runs only where `x` is not consumed. A
  // record with no drop of its own drops each field that has one instead,
  // `drop x.b; drop x.c.d`, each where it was not moved out (#1241).
  const Node &dropNode(const BindingPtr &b, syntax::SourceLoc at) {
    const std::string &name = b->name;
    if (!hasDrop(b->type)) {
      std::vector<std::string> path;
      std::vector<std::vector<std::string>> fields;
      droppedFields(b->type, path, fields);
      auto seq = syntax::makeNode(NodeKind::Sequence, at);
      for (const std::vector<std::string> &f : fields) {
        auto place = syntax::makeNode(NodeKind::Name, at, name);
        Type ft = b->type;
        for (const std::string &x : f) {
          auto rt = mlir::cast<RecordType>(ft);
          ft = rt.getFieldTypes()[*rt.fieldIndex(x)];
          auto fld = syntax::makeNode(NodeKind::Field, at, x);
          fld->add(std::move(place));
          place = std::move(fld);
        }
        auto call = syntax::makeNode(NodeKind::Apply, at);
        call->flags = "drop";
        call->add(syntax::makeNode(NodeKind::Name, at, dropFor(ft)));
        call->add(std::move(place));
        seq->add(std::move(call));
      }
      if (seq->kids.size() == 1)
        return *keep(std::move(seq->kids[0]));
      return *keep(std::move(seq));
    }
    auto call = syntax::makeNode(NodeKind::Apply, at);
    call->flags = "drop";
    call->add(syntax::makeNode(NodeKind::Name, at, dropFor(b->type)));
    call->add(syntax::makeNode(NodeKind::Name, at, name));
    return *keep(std::move(call));
  }

  // An exit's drop: nothing where the value was consumed on the way, the
  // call where it was not.
  R genDrop(const Node &n) {
    const Node &arg = *n.kids[1];
    if (arg.kind == NodeKind::Field)
      return genFieldDrop(n);
    BindingPtr b = lookup(arg.text);
    if (!b) return unit();
    auto m = moved_.find(b);
    // A box over a concept that `take` or `consume` may have emptied is
    // dropped through its descriptor, which does nothing when it is empty.
    if (m != moved_.end() && !(m->second.maybe && m->second.emptied)) {
      if (!m->second.maybe) return unit();
      return fail(n, "'" + arg.text + "' is consumed on only some paths to "
                     "here, so whether to drop it at the end of its scope "
                     "is unknown; consume it on every path, or on none");
    }
    auto call = syntax::clone(n);
    call->flags.clear();
    const Node &c = *keep(std::move(call));
    if (m == moved_.end())
      return genApply(c, Type());
    Move was = m->second;
    moved_.erase(m);
    R r = genApply(c, Type());
    moved_[b] = was;
    return r;
  }

  // An exit's drop of a field, `drop x.b`, for a record with no drop of
  // its own (#1241): nothing where `x`, `x.b`, or what holds it, was moved
  // on the way, the call where none was.
  R genFieldDrop(const Node &n) {
    const Node &arg = *n.kids[1];
    std::vector<std::string> path;
    BindingPtr b = placeOf(arg, path);
    if (!b)
      return unit();
    std::optional<std::pair<BindingPtr, Move>> part;
    if (auto m = moved_.find(b); m != moved_.end())
      part = std::make_pair(b, m->second);
    else
      part = movedPart(b, path, true);
    std::string field = spellPath(b->name, path);
    if (part) {
      // Moved whole, or with what holds it: there is nothing to drop.
      if (!part->second.maybe &&
          (part->first == b || part->first->name.size() <= field.size()))
        return unit();
      return fail(n, "'" + field + "' has a 'drop', but " +
                         (part->second.maybe
                              ? "'" + part->first->name +
                                    "' is moved on only some paths to here, "
                                    "so whether to drop it at the end of '" +
                                    b->name +
                                    "''s scope is unknown; move it "
                                    "on every path, or on none"
                              : "'" + part->first->name +
                                    "' was moved out of it, so it cannot be "
                                    "dropped whole; move '" +
                                    field + "' out too, or put the part back"));
    }
    auto call = syntax::clone(n);
    call->flags.clear();
    const Node &c = *keep(std::move(call));
    // The drop runs at an exit, which the code after it does not follow.
    std::map<BindingPtr, Move> saved = moved_;
    R r = genApply(c, Type());
    moved_ = std::move(saved);
    return r;
  }

  // --- Borrows (#70) ----------------------------------------------------

  // " inout mutable" from "borrowed inout mutable".
  static std::string withoutBorrowed(llvm::StringRef mods) {
    std::string out;
    llvm::SmallVector<llvm::StringRef> words;
    mods.split(words, ' ', -1, false);
    for (llvm::StringRef w : words)
      if (w != "borrowed") out += " " + w.str();
    return out;
  }

  using Lenders = std::vector<BindingPtr>;

  static void addLenders(Lenders &to, const Lenders &from) {
    for (const BindingPtr &b : from)
      if (llvm::find(to, b) == to.end()) to.push_back(b);
  }

  // "regions:r,s" (Regions.cpp) -> {r, s}.
  static std::vector<std::string> regionsOfFlags(llvm::StringRef flags) {
    std::vector<std::string> out;
    flags.consume_front("keeps;");
    if (!flags.consume_front("regions:")) return out;
    llvm::SmallVector<llvm::StringRef> names;
    flags.split(names, ',', -1, false);
    for (llvm::StringRef n : names) out.push_back(n.str());
    return out;
  }

  // The binding that stands for the region `r` in the current function.
  BindingPtr regionBinding(const std::string &r, const std::string &of = "") {
    BindingPtr &b = regionBindings_[r];
    if (!b) {
      b = std::make_shared<Binding>();
      b->name = r;
      b->region = true;
      b->regionOf = of;
    }
    return b;
  }

  // Whether a value of type `t` holds a field that borrows from a region,
  // as `vec<u8>` holds `buf`. Each such field's type then may borrow.
  bool holdsRegionField(Type t, unsigned depth = 0) {
    auto rt = mlir::dyn_cast_or_null<RecordType>(t);
    if (!rt || depth > 8) return false;
    std::string base = rt.getName().split('<').first.str();
    bool any = false;
    for (auto [f, ft] : llvm::zip(rt.getFieldNames(), rt.getFieldTypes())) {
      if (regionInfo_.lentFields.count(base + "." + f.str())) {
        lentTypes_.insert(ft.getAsOpaquePointer());
        any = true;
      }
      any |= holdsRegionField(ft, depth + 1);
    }
    return any;
  }

  // What the arguments for the regions `regions` of `sig` borrow from.
  Lenders regionLenders(const sema::FuncSig &sig,
                        const std::vector<std::string> &regions,
                        const std::vector<const Node *> &args) {
    Lenders out;
    for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i)
      for (const std::string &r : sig.params[i].regions)
        if (llvm::is_contained(regions, r)) {
          Lenders from = lendersOf(*args[i]);
          // An inout field, such as the allocator in `take t.alloc n`, is
          // a place, not a slice read from `t`: what the call hands out
          // is lent from the region, as for a whole local allocator, not
          // from the record that holds it (#1067).
          if (sema::hasModifier(sig.params[i].modifiers, "inout"))
            if (BindingPtr root = fieldRoot(*args[i]))
              llvm::erase_if(from,
                             [&](const BindingPtr &x) { return x == root; });
          addLenders(out, from);
          break;
        }
    return out;
  }

  // The local a field path such as `t.a.b` starts from, if it is one.
  BindingPtr fieldRoot(const Node &n) {
    if (n.kind != NodeKind::Field)
      return nullptr;
    const Node *root = &n;
    while (root->kind == NodeKind::Field && !root->kids.empty())
      root = root->kids[0].get();
    if (root->kind != NodeKind::Name || !root->flags.empty())
      return nullptr;
    return lookup(root->text);
  }

  Lenders lendersOf(const Node &n) {
    auto it = lent_.find(&n);
    if (it != lent_.end()) return it->second;
    // A name read without `genExpr`, such as the hidden scrutinee of
    // `#payload #match0 Ok`.
    if (n.kind == NodeKind::Name && !contract_ && !ghost_)
      if (BindingPtr b = lookup(n.text)) return b->lenders;
    return {};
  }

  // The local array whose own storage `n` names, if it does: a slice of
  // it points into the function's frame (#960).
  BindingPtr frameArray(const Node &n) {
    if (contract_ || ghost_ || n.kind != NodeKind::Name || !n.flags.empty())
      return nullptr;
    BindingPtr b = lookup(n.text);
    return b && b->frame ? b : nullptr;
  }

  // The local arrays whose own storage `n`'s value points into. An
  // element written with it holds a loan of this frame (#960).
  Lenders frameLenders(const Node &n) {
    Lenders out;
    for (const BindingPtr &l : lendersOf(n))
      if (l->frame)
        out.push_back(l);
    return out;
  }

  // Whether `n`'s value is a buffer borrowed as writable.
  bool writable(const Node &n) {
    if (writable_.count(&n)) return true;
    if (n.kind == NodeKind::Name && !contract_ && !ghost_)
      if (BindingPtr b = lookup(n.text)) return writableValue(*b);
    return false;
  }

  // Whether the buffers `b` holds may be written: a borrow that may, or an
  // `out` or `inout` parameter, whose fields' buffers may be too. A
  // `moved mutable` parameter is the callee's alone, so it may be too, as
  // a box's `drop` moves its value out of its slot.
  static bool writableValue(const Binding &b) {
    if (b.writable)
      return true;
    if (!b.isParam)
      return false;
    return sema::hasModifier(b.modifiers, "out") ||
           sema::hasModifier(b.modifiers, "inout") ||
           (sema::hasModifier(b.modifiers, "moved") &&
            sema::hasModifier(b.modifiers, "mutable"));
  }

  // `n` was generated as `other`, a tree made from it.
  void passLenders(const Node &n, const Node &other) {
    if (writable(other)) writable_.insert(&n);
    Lenders l = lendersOf(other);
    if (l.empty()) lent_.erase(&n);
    else lent_[&n] = std::move(l);
  }

  // What `n`'s value, just generated, is borrowed from: a local that holds
  // a borrow, a part of one, or either branch's. A call records its own.
  // A copied value, such as an integer read from a borrowed slice, borrows
  // nothing.
  void noteLenders(const Node &n, const TV &r) {
    // A record built with a field that holds a buffer holds the storage
    // that field names, so that `{ data = x }` and `x`, or two such
    // records, are not apart (#677). Storage, not a borrow: the record
    // may outlive a local it was built from, as a copy.
    if (!contract_ && !ghost_ && n.kind == NodeKind::RecordLit)
      if (auto rt = mlir::dyn_cast<RecordType>(r.type)) {
        std::vector<BindingPtr> held;
        for (const syntax::NodePtr &f : n.kids) {
          std::optional<unsigned> i = rt.fieldIndex(f->text);
          if (!f->kids.empty() && i && holdsBuffer(rt.getFieldTypes()[*i]))
            addLenders(held, heldBy(*f->kids[0]));
        }
        if (!held.empty())
          held_[&n] = std::move(held);
        // A value that owns its slices, such as a lease built from a slice
        // a `match` took out of one, takes the local slices it is built
        // from: they cannot be used once it is given back (ADR 0100,
        // section 2).
        if (ownsSlices(r.type))
          for (const syntax::NodePtr &f : n.kids) {
            if (f->kids.empty() || f->kids[0]->kind != NodeKind::Name ||
                !f->kids[0]->flags.empty())
              continue;
            BindingPtr b = lookup(f->kids[0]->text);
            if (!b || b->isParam || !mlir::isa<SliceType>(b->type))
              continue;
            Move m{f->kids[0]->loc, "moved into a lease"};
            m.node = f->kids[0].get();
            m.depth = loopDepth_;
            moved_[b] = m;
          }
      }
    // An element of a writable buffer that owns its slices, such as a box,
    // may be written through (ADR 0048): ownership keeps the elements'
    // slices apart.
    if (!contract_ && !ghost_ && n.kind == NodeKind::Index &&
        n.kids[1]->kind != NodeKind::Range && ownsSlices(r.type) &&
        (writable(*n.kids[0]) || writablePath(*n.kids[0]))) {
      writable_.insert(&n);
      // What it holds is lent from the buffer, or the record whose field
      // holds it, while it is live, so the element cannot be replaced
      // under it.
      const Node *root = n.kids[0].get();
      while (root->kind == NodeKind::Field && !root->kids.empty())
        root = root->kids[0].get();
      if (root->kind == NodeKind::Name && root->flags.empty())
        if (BindingPtr b = lookup(root->text)) {
          Lenders l = b->lenders;
          // Read as a value, the element is moved out (ADR 0048, section
          // 6): the buffer keeps an empty slot, so what the element holds
          // is lent only from the buffer's regions, not from the buffer
          // (#961). A borrow of it, `keepElement`, lends the buffer too.
          if (movedOut_.count(&n))
            elementRoots_[&n] = b;
          else
            addLenders(l, {b});
          lent_[&n] = std::move(l);
          lentTypes_.insert(r.type.getAsOpaquePointer());
          return;
        }
    }
    if (!contract_ && !ghost_ && n.kind == NodeKind::Field &&
        n.kids[0]->kind == NodeKind::Index && writable_.count(n.kids[0].get()))
      writable_.insert(&n);
    // A slice of a local array's own storage is lent from the array
    // (#960), so its type may borrow.
    if (n.kind == NodeKind::Index && n.kids[1]->kind == NodeKind::Range &&
        frameArray(*n.kids[0]))
      lentTypes_.insert(r.type.getAsOpaquePointer());
    if (contract_ || ghost_ || lent_.count(&n) || !mayBorrow(r.type)) return;
    Lenders l;
    bool w = false;
    switch (n.kind) {
      case NodeKind::Name:
        if (n.flags.empty())
          if (BindingPtr b = lookup(n.text)) {
            l = b->lenders;
            w = writableValue(*b);
          }
        break;
      case NodeKind::Apply:
        // Not a call, which records its own: a constructor, `Ok (lend p)`,
        // or `#payload x Ok` from a match or a `?`. Either holds what its
        // arguments borrow.
        for (size_t i = 1; i < n.kids.size(); ++i) {
          addLenders(l, lendersOf(*n.kids[i]));
          w |= writable(*n.kids[i]);
        }
        break;
      case NodeKind::Field:
        l = lendersOf(*n.kids[0]);
        w = writable(*n.kids[0]);
        // A field of a record taken apart by a match is the arm's own, lent
        // from no local, only from its regions: the fields are apart from
        // each other, so an allocator and a lease it handed out pass to one
        // call.
        if (n.kids[0]->kind == NodeKind::Name && n.kids[0]->flags.empty())
          if (BindingPtr b = lookup(n.kids[0]->text); b && b->taken)
            llvm::erase_if(l, [](const BindingPtr &x) { return !x->region; });
        // A slice read from a local that owns its slices, such as an
        // allocator's lease, is lent from that local: it cannot be given
        // back, freeing the slice, while the slice is used (ADR 0100).
        if (n.kids[0]->kind == NodeKind::Name && n.kids[0]->flags.empty())
          if (BindingPtr b = lookup(n.kids[0]->text))
            if (ownsSlices(b->type) && !b->taken)
              addLenders(l, {b});
        break;
      case NodeKind::Index:
        if (n.kids[1]->kind == NodeKind::Range) {
          l = lendersOf(*n.kids[0]);
          w = writable(*n.kids[0]);
          if (BindingPtr b = frameArray(*n.kids[0]))
            addLenders(l, {b});
        }
        break;
      case NodeKind::Sequence:
        l = lendersOf(*n.kids.back());
        w = writable(*n.kids.back());
        break;
      case NodeKind::Cleanup:
        l = lendersOf(*n.kids[0]);
        w = writable(*n.kids[0]);
        break;
      case NodeKind::If:
        w = n.kids.size() > 2;
        for (size_t i = 1; i < n.kids.size(); ++i) {
          addLenders(l, lendersOf(*n.kids[i]));
          w &= writable(*n.kids[i]);
        }
        break;
      case NodeKind::RecordLit:
        for (const syntax::NodePtr &f : n.kids)
          if (!f->kids.empty()) addLenders(l, lendersOf(*f->kids[0]));
        break;
      default:
        break;
    }
    if (w) writable_.insert(&n);
    if (!l.empty()) lent_[&n] = std::move(l);
  }

  // Whether a value of type `t` can hold a borrow: it is, or holds, a type
  // that some call's result borrows, such as the `[u8]` of `result
  // (borrowed(m) [u8]) e`. So the error of that result, a copy of a
  // field, or a length borrows nothing. With `inCode`, only what code
  // keeps counts: a record's spec fields are erased with it.
  bool mayBorrow(Type t, unsigned depth = 0, bool inCode = false) {
    if (!t || copied(t) || depth > 8) return false;
    if (lentTypes_.count(t.getAsOpaquePointer())) return true;
    if (auto rt = mlir::dyn_cast<RecordType>(t)) {
      if (holdsRegionField(rt)) return true;
      for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
        if (!(inCode && rt.isSpecField(i)) && mayBorrow(f, depth + 1, inCode))
          return true;
    }
    if (Type e = elementType(t))
      return mayBorrow(e, depth + 1, inCode);
    return false;
  }

  // Whether the buffer `n` reaches may be written: one a writable name
  // holds, a field of an `out` or `inout` record, or a field of an element
  // that owns its slices of a writable buffer (ADR 0048).
  bool writablePath(const Node &n) {
    if (writable_.count(&n)) return true;
    if (n.kind == NodeKind::Name && n.flags.empty() && !contract_ && !ghost_)
      if (BindingPtr b = lookup(n.text))
        return writableBuffer(*b) || writableValue(*b);
    if (n.kind == NodeKind::Field && !n.kids.empty())
      return writablePath(*n.kids[0]);
    return false;
  }

  // Whether the buffer argument `n` may be written by the callee: a
  // writable buffer, as `writablePath` says; a range of one,
  // `m.[lo .. hi]`; a `mutable` parameter, which its caller lends for
  // writing (`borrowed mutable`); or a field of a `mutable` record. A
  // read-only parameter, a local array that is not `mutable` and a 'cast'
  // view are not (#1166).
  bool writableArgument(const Node &n) {
    if (writable(n) || writablePath(n))
      return true;
    if (n.kind == NodeKind::Index && n.kids.size() > 1 &&
        n.kids[1]->kind == NodeKind::Range)
      return writableArgument(*n.kids[0]);
    const Node *root = &n;
    while (root->kind == NodeKind::Field && !root->kids.empty())
      root = root->kids[0].get();
    if (root->kind != NodeKind::Name || !root->flags.empty())
      return false;
    BindingPtr b = lookup(root->text);
    if (!b)
      return false;
    if (b->isParam && sema::hasModifier(b->modifiers, "mutable"))
      return true;
    return root != &n && b->isMutable;
  }

  // Whether the buffer `b` names may be written: an `out` or `inout`
  // parameter, or a local holding a borrow whose result type lets it be
  // written, as `alloc`'s does.
  static bool writableBuffer(const Binding &b) {
    if (b.isParam)
      return sema::hasModifier(b.modifiers, "out") ||
             sema::hasModifier(b.modifiers, "inout");
    return b.writable;
  }

  // A use of the local `x` after `at`, which keeps its loans alive there
  // (ADR 0042): a mention of it later in its scope, in evaluation order,
  // which follows the source except around loops. In a loop opened after
  // `x` was bound, every use is later, so `at` itself is returned.
  // The last source offset in `n`.
  static size_t endOffset(const Node &n) {
    size_t end = n.loc.offset;
    syntax::preorder(n, [&](const Node &k) {
      end = std::max<size_t>(end, k.loc.offset);
      return true;
    });
    return end;
  }

  const Node *usedAfter(const BindingPtr &x, const Node &at) {
    if (!x->scope || x->loopDepth < loopDepth_) return &at;
    std::set<const Node *> inside;
    syntax::preorder(at, [&](const Node &k) {
      inside.insert(&k);
      return true;
    });
    // A cleanup, such as a `defer` or a drop, runs after the exit it is
    // attached to, wherever its source is, so a use in one is later unless
    // `at` is in that cleanup itself.
    auto holdsAt = [&](const Node &root) {
      return syntax::containsNode(root,
                                  [&](const Node &k) { return &k == &at; });
    };
    auto holdsCopyOfAt = [&](const Node &root) {
      return syntax::containsNode(root, [&](const Node &k) {
        return &k == &at ||
               (k.kind == at.kind && k.loc.offset == at.loc.offset);
      });
    };
    // When `at` is in a cleanup, which runs at an exit of `x`'s scope,
    // everything in the scope has run by then but the cleanups after it,
    // wherever their source is: `defer free b; let s = peek b in let y =
    // s.[0] in y` moves `b` after `s`'s last use (#952, #1009).
    // A `defer` is generated from a copy of its scope, so `at` may be in
    // a copy of the cleanup found here.
    auto cleanupHoldsAt = [&](const Node &root) {
      return syntax::containsNode(root, [&](const Node &k) {
        if (k.kind != NodeKind::Cleanup)
          return false;
        for (size_t i = 1; i < k.kids.size(); ++i)
          if (holdsCopyOfAt(*k.kids[i]))
            return true;
        return false;
      });
    };
    bool atInCleanup = cleanupHoldsAt(*x->scope);
    const Node *use = nullptr;
    std::function<void(const Node &, bool)> find = [&](const Node &k,
                                                       bool later) {
      if (use || inside.count(&k)) return;
      if (k.kind == NodeKind::Name && k.text == x->name &&
          (later || (!atInCleanup && k.loc.offset > at.loc.offset))) {
        use = &k;
        return;
      }
      // A `defer` in the source is generated from a copy of its scope, so
      // `at` may be a copy of a node here: it is the same node if it has
      // the same kind and place.
      // A `defer` whose whole sequence ends before `at` has run by then,
      // as an `inout` binder's write back has after its last use.
      if (!later && k.kind == NodeKind::Sequence && k.kids.size() == 2 &&
          k.kids[0]->kind == NodeKind::Defer && !holdsCopyOfAt(k) &&
          endOffset(k) < at.loc.offset) {
        for (const syntax::NodePtr &d : k.kids[0]->kids)
          find(*d, false);
        find(*k.kids[1], false);
        return;
      }
      // A `defer` inside the scope of the one whose cleanup holds `at` is
      // registered later, so its cleanup runs before `at` does.
      if (atInCleanup && k.kind == NodeKind::Sequence && k.kids.size() == 2 &&
          k.kids[0]->kind == NodeKind::Defer && cleanupHoldsAt(*k.kids[1])) {
        find(*k.kids[1], later);
        return;
      }
      if (k.kind == NodeKind::Defer && !holdsCopyOfAt(k)) later = true;
      // What the cleanup that holds `at` follows, inner cleanups included,
      // has run by then.
      size_t first = 0;
      if (k.kind == NodeKind::Cleanup)
        for (size_t i = 1; i < k.kids.size(); ++i)
          if (holdsCopyOfAt(*k.kids[i]))
            first = i;
      for (size_t i = first; i < k.kids.size(); ++i) {
        bool cleanup = k.kind == NodeKind::Cleanup && i > 0 &&
                       !holdsAt(*k.kids[i]);
        find(*k.kids[i], later || cleanup);
      }
    };
    find(*x->scope, false);
    return use;
  }

  // A closure that captures `b` as `inout`, is in scope, and is used after
  // `at`, if any, with that use (ADR 0044, section 6).
  std::pair<BindingPtr, const Node *> writerOf(const BindingPtr &b,
                                               const Node &at) {
    for (const auto &scope : scopes_)
      for (const auto &[name, x] : scope)
        if (x != b && name.find('#') == std::string::npos &&
            (std::any_of(x->refs.begin(), x->refs.end(),
                         [&](const auto &r) { return r.second == b; }) ||
             (!x->refMode.empty() && x->refMode == "inout" &&
              llvm::is_contained(x->lenders, b))))
          if (const Node *use = usedAfter(x, at)) return {x, use};
    return {nullptr, nullptr};
  }

  // A named local that borrows from `b`, is in scope, and is used after
  // `at`, if any, with that use.
  std::pair<BindingPtr, const Node *> borrowerOf(const BindingPtr &b,
                                                 const Node &at) {
    for (const auto &scope : scopes_)
      for (const auto &[name, x] : scope)
        if (x != b && name.find('#') == std::string::npos &&
            llvm::find(x->lenders, b) != x->lenders.end())
          if (const Node *use = usedAfter(x, at)) return {x, use};
    return {nullptr, nullptr};
  }

  // Why `x`'s loan is still alive at `at`.
  std::string stillUsed(const BindingPtr &x, const Node &at, const Node *use) {
    if (use == &at)
      return "'" + x->name + "' was bound outside this loop, so its borrow "
             "lasts through the loop";
    return "'" + x->name + "' is used later, at " + where(*use);
  }

  // `b` is about to change: not while something that borrows from it is
  // used later.
  // Every buffer held by a value that borrows from `lender`, directly or
  // through another borrower, takes unknown elements: `lender` was passed
  // to a `@keeps` parameter, which kept their storage but may have written
  // it (ADR 0103, step 2).
  void forgetLoans(Location l, const BindingPtr &lender,
                   const std::set<Binding *> &rebound) {
    std::vector<BindingPtr> work = {lender};
    std::set<Binding *> seen = {lender.get()};
    while (!work.empty()) {
      BindingPtr from = work.back();
      work.pop_back();
      for (const auto &scope : scopes_)
        for (const auto &[name, x] : scope) {
          if (!x || seen.count(x.get()) ||
              !llvm::is_contained(x->lenders, from))
            continue;
          seen.insert(x.get());
          work.push_back(x);
          if (!rebound.count(x.get()))
            forgetBuffers(l, x->value, x->type);
        }
    }
  }

  void forgetBuffers(Location l, Value v, Type t, Type elem = Type(),
                     llvm::ArrayRef<Value> except = {}) {
    if (!v || !t)
      return;
    if (auto st = mlir::dyn_cast<SliceType>(t)) {
      if (elem && st.getElementType() != elem)
        return;
      StorageKey self = storageKey(v);
      if (llvm::any_of(except,
                       [&](Value e) { return e && storageKey(e) == self; }))
        return;
      auto h = create<contract::HavocOthersOp>(l, v, v, Value());
      h->setAttr("pia.lent", b_.getUnitAttr());
      return;
    }
    auto rt = mlir::dyn_cast<RecordType>(t);
    if (!rt || !holdsSlice(rt))
      return;
    for (auto [j, name] : llvm::enumerate(rt.getFieldNames())) {
      Type ft = rt.getFieldTypes()[j];
      if (rt.isSpecField(j) || !holdsSlice(ft))
        continue;
      forgetBuffers(l, create<FieldOp>(l, ft, v, name).getResult(), ft, elem,
                    except);
    }
  }

  // The storage of each slice `v`, of type `t`, holds: itself, or every
  // slice among its fields.
  void sliceLeaves(Location l, Value v, Type t,
                   llvm::SmallVectorImpl<Value> &out,
                   llvm::SmallVectorImpl<mlir::Operation *> &made) {
    if (!v || !t)
      return;
    if (mlir::isa<SliceType>(t)) {
      out.push_back(fieldSource(bufferOf(v)));
      return;
    }
    auto rt = mlir::dyn_cast<RecordType>(t);
    if (!rt || !holdsSlice(rt))
      return;
    for (auto [j, name] : llvm::enumerate(rt.getFieldNames())) {
      Type ft = rt.getFieldTypes()[j];
      if (rt.isSpecField(j) || !holdsSlice(ft))
        continue;
      auto f = create<FieldOp>(l, ft, v, name);
      made.push_back(f);
      sliceLeaves(l, f.getResult(), ft, out, made);
    }
  }

  // Whether every buffer in `self` is one of the buffers `x` holds.
  bool holdsEach(Location l, const Binding &x, llvm::ArrayRef<Value> self) {
    if (self.empty() || !x.value || !x.type)
      return false;
    llvm::SmallVector<Value> held;
    llvm::SmallVector<mlir::Operation *> made;
    sliceLeaves(l, x.value, x.type, held, made);
    std::vector<StorageKey> keys;
    for (Value h : held)
      keys.push_back(storageKey(h));
    eraseDeadFields(made);
    return llvm::all_of(self, [&](Value v) {
      return v && llvm::is_contained(keys, storageKey(v));
    });
  }

  // Erases the ops in `made` that nothing uses, last made first.
  static void eraseDeadFields(llvm::ArrayRef<mlir::Operation *> made) {
    for (mlir::Operation *op : llvm::reverse(made))
      if (op->use_empty())
        op->erase();
  }

  // Whether `b` borrows, directly or through another borrower, from a
  // value whose storage a write through `b` could reach: not a region or
  // an arena, whose loans are fresh memory.
  static bool lendsStorage(const BindingPtr &b) {
    std::vector<BindingPtr> work(b->lenders.begin(), b->lenders.end());
    std::set<Binding *> seen = {b.get()};
    while (!work.empty()) {
      BindingPtr x = work.back();
      work.pop_back();
      if (!x || !seen.insert(x.get()).second || x->region || x->arena)
        continue;
      return true;
    }
    return false;
  }

  // An element of `lender`'s storage was just written, of type `elem`, so
  // what a live loan of it knew of that storage is stale: each borrower's
  // buffers of that element type take unknown elements, and every buffer
  // of a borrower of a plain slice, which may view it as another type
  // (`cast`, ADR 0100). Before this, a read through the loan could prove
  // the value it held before the write.
  void forgetBorrowers(Location l, const BindingPtr &lender, Type elem) {
    if (contract_ || ghost_ || !lender)
      return;
    bool bytes = mlir::isa<SliceType>(lender->type);
    std::vector<BindingPtr> work = {lender};
    std::set<Binding *> seen = {lender.get()};
    while (!work.empty()) {
      BindingPtr from = work.back();
      work.pop_back();
      for (const auto &scope : scopes_)
        for (const auto &[name, x] : scope) {
          if (!x || seen.count(x.get()) || x->closure ||
              !llvm::is_contained(x->lenders, from))
            continue;
          seen.insert(x.get());
          work.push_back(x);
          forgetBuffers(l, x->value, x->type, bytes ? Type() : elem);
        }
    }
  }

  // `b` is a view lent from its lenders, and `at` just wrote `buffer`
  // through it, so it wrote their storage too (#824). A lender a caller
  // lent read-only may not be written. Views are not yet modelled as
  // their lender and an offset (ADR 0103, section 3), so each lender's
  // buffers of the written element type take unknown elements, all but
  // the written buffer itself.
  bool wroteThrough(const Node &at, const BindingPtr &b, Value buffer,
                    Type elem) {
    Value self = fieldSource(bufferOf(buffer));
    return wroteThrough(at, b, llvm::ArrayRef<Value>(self), elem);
  }

  // The same, for a write of every buffer in `written` (their storage, as
  // fieldSource(bufferOf(.)) gives it); a null `elem` is any element type.
  bool wroteThrough(const Node &at, const BindingPtr &b,
                    llvm::ArrayRef<Value> self, Type elem) {
    if (!b || contract_ || ghost_ || b->lenders.empty())
      return true;
    std::vector<BindingPtr> work(b->lenders.begin(), b->lenders.end());
    std::set<Binding *> seen = {b.get()};
    while (!work.empty()) {
      BindingPtr x = work.back();
      work.pop_back();
      if (!x || !seen.insert(x.get()).second || x->region || x->arena)
        continue;
      if (x->isParam && !writableValue(*x)) {
        fail(at, "'" + b->name + "' is lent from '" + x->name + "', which " +
                     "this function borrows read-only, so it cannot be " +
                     "written through; take '" + x->name + "' 'inout'");
        return false;
      }
      work.insert(work.end(), x->lenders.begin(), x->lenders.end());
      // A loan that is one of the lender's own buffers, as `let vs = m.vals`
      // is, wrote that buffer and no other: the verifier sees the write
      // in the lender already.
      if (holdsEach(loc(at), *x, self))
        continue;
      // A plain slice may be viewed as another type (`cast`), so all of
      // it is forgotten, not only buffers of the written element type.
      forgetBuffers(loc(at), x->value, x->type,
                    mlir::isa<SliceType>(x->type) ? Type() : elem, self);
    }
    return true;
  }

  // `place`, of type `t`, is about to be replaced. When it is, or is part
  // of, a `@keeps` parameter and holds a buffer, that is an error: the
  // caller's loans from the parameter view those buffers (ADR 0103). Its
  // elements may still be written in place.
  bool keepsStorage(const Node &place, Type t, const std::string &how) {
    if (contract_ || ghost_ || !t || !holdsSlice(t))
      return true;
    BindingPtr r = rootOf(place);
    if (!r || !r->keeps)
      return true;
    fail(place, "'" + r->name + "' is '@keeps', so " + how + ": that may " +
                    "move a buffer its caller's loans view; write the " +
                    "buffer's elements instead (ADR 0103)");
    return false;
  }

  bool notLent(const BindingPtr &b, const Node &at, const std::string &how) {
    if (contract_ || ghost_ || writingBack_)
      return true;
    auto [x, use] = borrowerOf(b, at);
    if (!x) return true;
    fail(at, "'" + b->name + "' is lent to '" + x->name + "', so it cannot "
             "be " + how + " here; " + stillUsed(x, at, use) +
             ", and a borrow lasts until its last use");
    return false;
  }

  // At the end of `b`'s scope, the 'let' `n` with body `body`: its value
  // cannot outlive `b` by being borrowed from it, and none of `b`'s own
  // lenders may have been moved while `b` was in scope.
  bool borrowsEnd(const BindingPtr &b, const Node &n, const Node &body) {
    if (contract_ || ghost_) return true;
    Lenders out = lendersOf(body);
    if (b->arena) {
      if (llvm::is_contained(out, b)) {
        fail(*n.kids[4], "this value is in the arena '" + b->name + "', or "
                         "borrowed from it, so it cannot leave the "
                         "'with_arena', which frees the arena here");
        return false;
      }
      if (auto m = moved_.find(b); m != moved_.end()) {
        fail(m->second.node ? *m->second.node : n,
             "the arena '" + b->name + "' cannot be " + m->second.what +
                 ", since its memory is freed when its 'with_arena' ends");
        return false;
      }
      lent_[&n] = std::move(out);
      b->lenders.clear();  // it lent itself; break the cycle
      return true;
    }
    // A slice local that only holds a loan from regions, as bytes mapped
    // from a page space do, owns nothing that ends with its scope: what is
    // borrowed from it is borrowed from those regions after it (#1018),
    // as a `cast` of the whole local is. Two such views that leave
    // together in a record or tuple were proved apart when it was built.
    if (llvm::is_contained(out, b) && mlir::isa<SliceType>(b->type) &&
        !b->isParam && !b->isMutable && !b->lenders.empty() &&
        llvm::all_of(b->lenders,
                     [](const BindingPtr &x) { return x && x->region; })) {
      out.erase(std::remove(out.begin(), out.end(), b), out.end());
      addLenders(out, b->lenders);
    }
    if (llvm::find(out, b) != out.end()) {
      fail(*n.kids[4], "this value is borrowed from '" + b->name +
                           "', so it cannot outlive '" + b->name +
                           "', whose scope ends here");
      return false;
    }
    for (const BindingPtr &l : b->lenders) {
      auto m = moved_.find(l);
      if (m == moved_.end()) continue;
      const Node &at = m->second.node ? *m->second.node : n;
      const Node *use = m->second.node ? usedAfter(b, at) : &at;
      if (!use) continue;  // moved after `b`'s last use
      fail(at, "'" + l->name + "' is lent to '" + b->name + "', so it cannot "
               "be " + m->second.what + " here; " + stillUsed(b, at, use) +
               ", and a borrow lasts until its last use");
      return false;
    }
    lent_[&n] = std::move(out);
    if (writable(body)) writable_.insert(&n);
    return true;
  }

  // A use of a linear local, or of one with a drop, as a value consumes
  // it, unless the use turns out to be a borrow (`unconsume`).
  void consumeValue(const BindingPtr &b, const Node &n) {
    if (contract_ || ghost_ || n.text.find('#') != std::string::npos)
      return;
    // An atomic cell is a place: copying one would not be atomic, so a use
    // as a value moves it (ADR 0052, section 1).
    if (mlir::isa<AtomicType>(b->type)) {
      moved_[b] = Move{n.loc,
                       "moved by its use as a value (an atomic cell "
                       "is not copyable; borrow it instead)",
                       false, &n};
      return;
    }
    // A ref is a handle on its container's value, read through where it
    // is used: only `drop r` moves it (ADR 0103).
    if (!(isLinear(b->type) || hasDrop(b->type) || dropsFields(b->type)) ||
        isRefType(b->type))
      return;
    moved_[b] = Move{
        n.loc, "consumed by its use as a value", false, &n, false, loopDepth_};
  }

  // A field of a local read as a value, `x.b`, where the field is @linear
  // or has a drop: it moves the field out of `x`, as a use of a local as
  // a value moves the local, so a second use of `x.b`, or of `x` whole,
  // is refused (#1225). `unconsume` takes the move back when the read
  // turns out to be a borrow.
  void consumeField(const Node &n, Type ft) {
    if (contract_ || ghost_ || specPlace_ || writingBack_)
      return;
    if (!(isLinear(ft) || hasDrop(ft) || dropsFields(ft)) || isRefType(ft))
      return;
    std::vector<std::string> path;
    BindingPtr b = placeOf(n, path);
    if (!b || path.empty() || !b->refMode.empty())
      return;
    moved_[part(b, path)] = Move{
        n.loc, "moved out by its use as a value", false, &n, false, loopDepth_};
  }

  // `n` was only borrowed: a field read, `len`, or an argument of a
  // borrowed parameter.
  void unconsume(const Node &n) {
    if (n.kind == NodeKind::Index)
      keepElement(n);
    if (n.kind == NodeKind::Field && !parts_.empty()) {
      std::vector<std::string> path;
      BindingPtr b = placeOf(n, path);
      if (!b || path.empty())
        return;
      auto it = parts_.find({b.get(), llvm::join(path, ".")});
      if (it == parts_.end())
        return;
      auto m = moved_.find(it->second);
      if (m != moved_.end() && m->second.node == &n)
        moved_.erase(m);
      return;
    }
    if (n.kind != NodeKind::Name || !n.flags.empty()) return;
    BindingPtr b = lookup(n.text);
    if (!b) return;
    auto m = moved_.find(b);
    if (m != moved_.end() && m->second.node == &n) moved_.erase(m);
  }

  // At the end of `b`'s scope: a linear value must have been consumed on
  // every path.
  bool consumed(const BindingPtr &b, syntax::SourceLoc at) {
    // Contracts and ghost code describe values; they consume nothing.
    if (contract_ || ghost_ || b->name.find('#') != std::string::npos)
      return true;
    // A ref binder refers to its lender's element, which the lender still
    // owns.
    if (!b->refMode.empty()) {
      auto m = moved_.find(b);
      if (m == moved_.end())
        return true;
      diags_.error(m->second.at,
                   "'" + b->name + "' is bound '" + b->refMode +
                       "', a ref to an element its lender still owns, so it "
                       "cannot be " +
                       m->second.what +
                       "; bind the element by value or 'moved' to own it");
      return false;
    }
    if (!isLinear(b->type))
      return true;
    auto m = moved_.find(b);
    if (m != moved_.end() && !m->second.maybe) return true;
    if (m == moved_.end() && partsConsumed(b, b->type, {}))
      return true;
    diags_.error(at, "'" + b->name + "' has the @linear type " +
                         typeName(b->type) + ", so it must be consumed on "
                         "every path out of its scope, by passing it as "
                         "'moved' or returning it" +
                         (m != moved_.end()
                              ? "; it is consumed on only some paths"
                              : "; nothing consumes it"));
    return false;
  }

  // After a loop body: nothing bound outside the loop was moved in it.
  bool checkLoopMoves() {
    for (auto &[b, m] : moved_)
      if (b->loopDepth < loopDepth_ &&
          (m.depth == ~0u || m.depth >= loopDepth_)) {
        diags_.error(m.at, "'" + b->name + "' is moved inside a loop, so the "
                           "next iteration would use it after the move; "
                           "bind it inside the loop, or move it after the "
                           "loop");
        return false;
      }
    return true;
  }

  // After an `if`: a local moved on either branch is moved, or maybe
  // moved, after it. `moved_` holds the else branch's moves.
  // A linear local moved whole on one branch and destructured on the
  // other, with every linear part moved out, is consumed on both.
  void mergeMoves(const std::map<BindingPtr, Move> &thenMoves) {
    std::map<BindingPtr, Move> elseMoves = std::move(moved_);
    auto partsGone = [&](const BindingPtr &b,
                         const std::map<BindingPtr, Move> &moves) {
      if (!isLinear(b->type))
        return false;
      moved_ = moves;
      bool gone = partsConsumed(b, b->type, {});
      moved_.clear();
      return gone;
    };
    std::map<BindingPtr, Move> out;
    for (auto &[b, m] : thenMoves) {
      auto e = elseMoves.find(b);
      Move merged = m;
      merged.maybe = m.maybe || e == elseMoves.end() || e->second.maybe;
      if (e == elseMoves.end() && !m.maybe && partsGone(b, elseMoves))
        merged.maybe = false;
      merged.emptied = m.emptied && (e == elseMoves.end() || e->second.emptied);
      out[b] = merged;
    }
    for (auto &[b, m] : elseMoves)
      if (!thenMoves.count(b)) {
        Move merged = m;
        merged.maybe = m.maybe || !partsGone(b, thenMoves);
        out[b] = merged;
      }
    moved_ = std::move(out);
  }

  R genIf(const Node &n, Type expected) {
    Location l = loc(n);
    R c = genExpr(*n.kids[0], boolType());
    if (!c) return c;
    if (!isBool(c->type))
      return fail(*n.kids[0], "an 'if' condition must be a bool, found " +
                                  typeName(c->type));
    const Node &thenNode = *n.kids[1];
    const Node *elseNode = n.kids.size() > 2 &&
                                   n.kids[2]->kind != NodeKind::None
                               ? n.kids[2].get()
                               : nullptr;
    std::vector<BindingPtr> vars = carried({&thenNode, elseNode});
    llvm::SmallVector<Value> before = values(vars);

    auto thenBlock = std::make_unique<Block>();
    auto elseBlock = std::make_unique<Block>();
    TV tv, ev = unit();
    llvm::SmallVector<Value> thenVars, elseVars;
    {
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointToEnd(thenBlock.get());
      std::map<BindingPtr, Move> movedBefore = moved_;
      pushScope();
      R t = genExpr(thenNode, expected);
      popScope();
      if (!t) return t;
      tv = *t;
      thenVars = values(vars);
      setValues(vars, before);
      std::map<BindingPtr, Move> movedThen = std::move(moved_);
      moved_ = std::move(movedBefore);
      if (elseNode) {
        b_.setInsertionPointToEnd(elseBlock.get());
        pushScope();
        R e = genExpr(*elseNode, expected ? expected : tv.type);
        popScope();
        if (!e) return e;
        ev = *e;
      }
      elseVars = values(vars);
      setValues(vars, before);
      mergeMoves(movedThen);
    }

    Type rt;
    if (!elseNode) {
      if (!isUnit(tv.type))
        return fail(thenNode, "an 'if' without 'else' must have type unit, "
                              "found " + typeName(tv.type));
      rt = unitType();
    } else if (tv.type == ev.type) {
      rt = tv.type;
    } else if (mlir::isa<IntType>(tv.type) && mlir::isa<IntType>(ev.type)) {
      rt = join(mlir::cast<IntType>(tv.type), mlir::cast<IntType>(ev.type));
    } else {
      return fail(n, "the branches of 'if' have different types: " +
                         typeName(tv.type) + " and " + typeName(ev.type));
    }

    auto finish = [&](Block *block, TV v, const Node &at,
                      llvm::SmallVector<Value> &vs) -> bool {
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointToEnd(block);
      llvm::SmallVector<Value> yields;
      if (!isUnit(rt)) {
        R cv = coerce(v, rt, at);
        if (!cv) return false;
        yields.push_back(cv->value);
      }
      yields.append(vs.begin(), vs.end());
      create<mlir::scf::YieldOp>(l, yields);
      return true;
    };
    if (!finish(thenBlock.get(), tv, thenNode, thenVars)) return std::nullopt;
    if (!finish(elseBlock.get(), ev, elseNode ? *elseNode : n, elseVars))
      return std::nullopt;

    llvm::SmallVector<Type> types;
    if (!isUnit(rt)) types.push_back(rt);
    for (const BindingPtr &b : vars) types.push_back(b->type);
    auto ifOp = makeIf(l, types, c->value, std::move(thenBlock),
                       std::move(elseBlock));
    size_t first = isUnit(rt) ? 0 : 1;
    setValues(vars, ifOp.getResults().drop_front(first));
    if (isUnit(rt)) return unit();
    return TV{ifOp.getResult(0), rt};
  }

  // The bounds of `lo..hi`, joined to one range type. Two literals count
  // as usize, the type loops and quantifiers most often range over.
  std::optional<std::pair<TV, TV>> genRange(const Node &range) {
    const Node &lo = *range.kids[0], &hi = *range.kids[1];
    Type expected = isLiteral(lo) && isLiteral(hi) ? types_.usize() : Type();
    std::optional<std::pair<TV, TV>> ops;
    // An integer literal beside a bound of range type joins it rather than
    // taking its type, so `0 .. n` with `n : int{1..31}` ranges over
    // int{0..31} (#491).
    if (std::optional<llvm::APInt> v = unsuffixedInt(lo); v && !isLiteral(hi))
      ops = genLiteralBound(lo, *v, hi, true);
    else if (std::optional<llvm::APInt> w = unsuffixedInt(hi);
             w && !isLiteral(lo))
      ops = genLiteralBound(hi, *w, lo, false);
    else
      ops = genOperands(lo, hi, expected);
    if (!ops) return std::nullopt;
    auto at = mlir::dyn_cast<IntType>(ops->first.type);
    auto ct = mlir::dyn_cast<IntType>(ops->second.type);
    if (!at || !ct) {
      fail(range, "a range needs integer bounds, found " +
                      typeName(ops->first.type) + " and " +
                      typeName(ops->second.type));
      return std::nullopt;
    }
    IntType j = join(at, ct);
    R a = coerce(ops->first, j, lo);
    R c = coerce(ops->second, j, hi);
    if (!a || !c) return std::nullopt;
    return std::make_pair(*a, *c);
  }

  // The value of `n` if it is an integer literal with no suffix, such as
  // `0` or `-1`.
  static std::optional<llvm::APInt> unsuffixedInt(const Node &n) {
    bool neg = n.kind == NodeKind::Neg && n.kids.size() == 1;
    const Node &k = neg ? *n.kids[0] : n;
    if (k.kind != NodeKind::IntLit)
      return std::nullopt;
    std::optional<sema::IntLiteral> lit = sema::parseIntLiteral(k.text);
    if (!lit || !lit->suffix.empty())
      return std::nullopt;
    llvm::APInt v = widen(lit->value);
    return neg ? -v : v;
  }

  // A range's bounds where `lit`, of value `v`, is a literal and `other`
  // is not: other is lowered first, and the literal takes other's type
  // widened to hold v, so neither bound has to fit the other's range.
  // `litFirst` says which side the literal is on.
  std::optional<std::pair<TV, TV>> genLiteralBound(const Node &lit,
                                                   const llvm::APInt &v,
                                                   const Node &other,
                                                   bool litFirst) {
    R o = genExpr(other, Type());
    if (!o)
      return std::nullopt;
    o = throughRef(other, *o);
    if (!o)
      return std::nullopt;
    Type want = o->type;
    if (auto ot = mlir::dyn_cast<IntType>(o->type))
      want = join(ot, IntType::get(&ctx_, v, v));
    R l = genExpr(lit, want);
    if (!l)
      return std::nullopt;
    return litFirst ? std::make_pair(*l, *o) : std::make_pair(*o, *l);
  }

  bool genLoopAnnots(const Node &annots) {
    for (const syntax::NodePtr &a : annots.kids) {
      if (a->kind == NodeKind::Invariant) {
        bool savedOk = spentOk_;
        spentOk_ = true;
        R p = genPredicate(*a->kids[0]);
        spentOk_ = savedOk;
        if (!p) return false;
        create<contract::InvariantOp>(loc(*a), p->value);
      } else if (a->kind == NodeKind::Decreases) {
        R m = genContractExpr(*a->kids[0], Type());
        if (!m) return false;
        create<contract::DecreasesOp>(loc(*a), m->value);
      }
    }
    return true;
  }

  // `for e in m do body done`, or `for e in all m`, over a container that
  // is Iterable (ADR 0105, section 2): the module that defines m's type
  // gives a cursor's `begin m`, `more m c`, `item m c`, `advance m c` and
  // `left m c`, and the spec `cursor m c` its invariant. The walk is a
  // `while` over a hidden cursor:
  //
  //   let #walkN : mutable = begin m in
  //   while more m #walkN
  //     invariant cursor m #walkN && <the loop's own invariants>
  //     decreases left m #walkN
  //   do (let e = item m #walkN in body); #walkN <- advance m #walkN done
  // The number of the set operation `a & b`, `a - b`, `a | b` or `a ^ b`
  // that `n` is, 0 to 3, or -1: the prelude spells them `band`, `sub`,
  // `bor` and `bxor` (ADR 0008), and a container's walk and `extend` take
  // the number (ADR 0105, section 4).
  static int setOpOf(const Node &n) {
    if (n.kind != NodeKind::Apply || n.kids.size() != 3 ||
        n.kids[0]->kind != NodeKind::Name || n.kids[0]->flags != "prelude")
      return -1;
    static const std::pair<const char *, int> ops[] = {
        {"band", 0}, {"sub", 1}, {"bor", 2}, {"bxor", 3}};
    for (auto [text, code] : ops)
      if (n.kids[0]->text == text)
        return code;
    return -1;
  }

  // A function that takes a key range view, `m.[lo .. hi]`, apart into
  // its map and bounds: `splice` and `move` (`~>`), qualified or not.
  static bool isRangeMove(llvm::StringRef f) {
    return f == "splice" || f == "move" || f.ends_with(".splice") ||
           f.ends_with(".move");
  }

  // A pipeline stage of a walk's source, `filter p v` or `map g v` (`v |>
  // filter p` in the prelude): its kind and function, or null for any
  // other expression. `next` is set to the view it adapts.
  struct Stage {
    bool keep; // filter, else map
    const Node *fn;
  };
  static std::optional<Stage> stageOf(const Node &n, const Node *&next) {
    if (n.kind != NodeKind::Apply)
      return std::nullopt;
    // `filter p v`, or `(filter p) v` as the prelude's `$b $a` may build.
    const Node *head = nullptr, *fn = nullptr;
    if (n.kids.size() == 3) {
      head = n.kids[0].get();
      fn = n.kids[1].get();
      next = n.kids[2].get();
    } else if (n.kids.size() == 2 && n.kids[0]->kind == NodeKind::Apply &&
               n.kids[0]->kids.size() == 2) {
      head = n.kids[0]->kids[0].get();
      fn = n.kids[0]->kids[1].get();
      next = n.kids[1].get();
    } else {
      return std::nullopt;
    }
    if (head->kind != NodeKind::Name || !head->flags.empty())
      return std::nullopt;
    llvm::StringRef f = head->text;
    if (f == "filter" || f == "Pia.Range.filter")
      return Stage{true, fn};
    if (f == "map" || f == "Pia.Range.map")
      return Stage{false, fn};
    return std::nullopt;
  }

  // `f x` as syntax: a lambda `let (y) => e` is applied by binding y to x
  // in e, so the stage inlines into the walk; any other function is
  // called.
  syntax::NodePtr applyStage(const Node &f, const std::string &x,
                             syntax::SourceLoc at) {
    if (f.kind == NodeKind::Lambda && !f.kids.empty()) {
      const Node *param = nullptr, *ret = nullptr;
      size_t params = 0;
      for (const syntax::NodePtr &k : f.kids) {
        if (k->kind == NodeKind::LParam) {
          param = k.get();
          ++params;
        } else if (k->kind == NodeKind::RetAnnot) {
          ret = k.get();
        } else if (k->kind == NodeKind::Contracts &&
                   k.get() != f.kids.back().get()) {
          // Inlined, a lambda's requires and ensures would be checked by
          // nothing: name a function with them instead.
          return nullptr;
        }
      }
      if (params == 1 && param->kids.size() == 2 &&
          param->kids[0]->kind == NodeKind::PVar) {
        // `let y : t = x in body`, and `let #r : u = body in #r` for a
        // result type, so the stage's value has the type it says.
        auto bindAs = [&](const std::string &v, const Node &type,
                          syntax::NodePtr value, syntax::NodePtr in) {
          syntax::NodePtr let = syntax::makeNode(NodeKind::LetIn, at, v);
          madeLets_.insert(let.get());
          let->add(syntax::makeNode(NodeKind::Params, at));
          if (type.kind == NodeKind::Annot) {
            syntax::NodePtr r = syntax::makeNode(NodeKind::RetAnnot, at);
            r->add(syntax::clone(type));
            r->add(syntax::makeNode(NodeKind::Attrs, at));
            let->add(std::move(r));
          } else {
            let->add(syntax::clone(type));
          }
          let->add(syntax::makeNode(NodeKind::Contracts, at));
          let->add(std::move(value));
          let->add(std::move(in));
          return let;
        };
        syntax::NodePtr bodyExpr = syntax::clone(*f.kids.back());
        if (ret) {
          std::string r = x + "r";
          bodyExpr = bindAs(r, *ret, std::move(bodyExpr),
                            syntax::makeNode(NodeKind::Name, at, r));
        }
        return bindAs(param->kids[0]->text, *param->kids[1],
                      syntax::makeNode(NodeKind::Name, at, x),
                      std::move(bodyExpr));
      }
    }
    syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, at);
    c->add(syntax::clone(f));
    c->add(syntax::makeNode(NodeKind::Name, at, x));
    return c;
  }

  R genWalk(const Node &n) {
    const Node &pattern = *n.kids[0];
    const Node *src = n.kids[1].get();
    const Node &annots = *n.kids[3];
    const Node &body = *n.kids[4];
    // `v |> filter p |> map g` walks v, and each entry passes through the
    // stages in order inside the loop: a filter skips the rest of the body
    // when p says no, a map binds g's result for the next stage. A
    // pipeline written where it is walked is one loop with no view value
    // (ADR 0105, section 5, amended 2026-12-11).
    std::vector<Stage> stages;
    for (;;) {
      const Node *next = nullptr;
      std::optional<Stage> st = stageOf(*src, next);
      if (!st)
        break;
      stages.push_back(*st);
      src = next;
    }
    std::reverse(stages.begin(), stages.end());
    for (const Stage &st : stages)
      if (st.fn->kind == NodeKind::Lambda)
        for (const syntax::NodePtr &k : st.fn->kids)
          if (k->kind == NodeKind::Contracts && k != st.fn->kids.back())
            return fail(*k, "a lambda in a pipeline is inlined into the "
                            "walk, where its requires and ensures would be "
                            "checked by nothing; name a function with them");
    // `m.[lo .. hi]` walks the keys from lo up to hi of an ordered
    // container: the same functions, with the bounds after m, each
    // evaluated once (ADR 0105, section 1).
    // An open end is the container's own: `m.[lo ..]` and `m.[.. hi]`
    // pass one bound, marked `from lo` or `until hi` by m's module so the
    // two overload apart, and `m.[..]` is m itself.
    const Node *range = nullptr;
    const char *half = nullptr;
    if (src->kind == NodeKind::Index && src->kids.size() == 2 &&
        src->kids[1]->kind == NodeKind::Range) {
      range = src->kids[1].get();
      src = src->kids[0].get();
      if (range->kids.size() != 2)
        return fail(*range, "a walk over a key range takes 'm.[lo .. hi]'");
      bool openLo = range->kids[0]->kind == NodeKind::None;
      bool openHi = range->kids[1]->kind == NodeKind::None;
      if (openLo && openHi)
        range = nullptr;
      else if (openLo)
        half = "until";
      else if (openHi)
        half = "from";
    }
    // `all m` is m's every entry, which is m itself (ADR 0105, section 1).
    if (!range && src->kind == NodeKind::Apply && src->kids.size() == 2) {
      llvm::StringRef f = src->kids[0]->text;
      if (src->kids[0]->flags.empty() && (f == "all" || f.ends_with(".all")))
        src = src->kids[1].get();
    }
    // `a & b`, `a - b`, `a | b` and `a ^ b` walk the set operation over
    // both containers: the same functions, with the second container
    // and the operator's number, 0 to 3, after the first (ADR 0105,
    // section 4). Nothing is allocated.
    const Node *other = nullptr;
    int setOp = -1;
    if (!range)
      setOp = setOpOf(*src);
    if (setOp >= 0) {
      other = src->kids[2].get();
      src = src->kids[1].get();
      if (other->kind != NodeKind::Name || !other->flags.empty())
        return fail(*other, "a walk of a set operation takes two "
                            "containers by name, as in 'for x in a & b'");
    }
    if (src->kind != NodeKind::Name || !src->flags.empty())
      return fail(*src, "a for loop walks a range 'lo..hi', or a container "
                        "by name, as in 'for e in m' or 'for e in all m'");
    BindingPtr b = lookup(src->text);
    if (!b)
      return fail(*src, "unknown name '" + src->text + "'");
    auto rt = mlir::dyn_cast<RecordType>(b->type);
    if (!rt)
      return fail(*src, "a for loop walks a range 'lo..hi' or an Iterable "
                        "container, not " +
                            typeName(b->type));
    if (other) {
      BindingPtr ob = lookup(other->text);
      if (!ob)
        return fail(*other, "unknown name '" + other->text + "'");
      if (ob->type != b->type)
        return fail(*other, "a set operation walks two containers of one "
                            "type, and '" +
                                other->text + "' is " + typeName(ob->type) +
                                ", not " + typeName(b->type));
    }
    std::string from = moduleOf(rt);
    auto fn = [&](const char *what) {
      return from.empty() ? std::string(what) : from + "." + what;
    };
    for (const char *what : {"begin", "more", "item", "advance", "left"})
      if (overloadSet(fn(what)).empty())
        return fail(*src, typeName(rt) + " cannot be walked: '" + fn(what) +
                              "' is not defined, which the Iterable concept "
                              "needs (ADR 0105)");
    std::string cursor = "#walk" + std::to_string(walkCount_++);
    std::string lo = cursor + "lo", hi = cursor + "hi";
    syntax::SourceLoc at = n.loc;
    auto name = [&](const std::string &text) {
      return syntax::makeNode(NodeKind::Name, at, text);
    };
    // m, then a range's bounds, then the cursor unless this is `begin`.
    auto args = [&](syntax::NodePtr &c) {
      c->add(syntax::clone(*src));
      if (other) {
        c->add(syntax::clone(*other));
        c->add(syntax::makeNode(NodeKind::IntLit, at, std::to_string(setOp)));
      }
      if (range) {
        c->add(name(lo));
        if (!half)
          c->add(name(hi));
      }
    };
    auto call = [&](const std::string &f) {
      syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, at);
      c->add(name(f));
      args(c);
      c->add(name(cursor));
      return c;
    };
    syntax::NodePtr loopAnnots = syntax::makeNode(NodeKind::LoopAnnots, at);
    {
      syntax::NodePtr inv = syntax::makeNode(NodeKind::Invariant, at);
      inv->add(call(fn("cursor")));
      loopAnnots->add(std::move(inv));
    }
    for (const syntax::NodePtr &a : annots.kids) {
      if (a->kind != NodeKind::Invariant)
        return fail(*a, "a walk ends when its container's cursor does, so "
                        "it takes invariants only");
      loopAnnots->add(syntax::clone(*a));
    }
    {
      syntax::NodePtr dec = syntax::makeNode(NodeKind::Decreases, at);
      dec->add(call(fn("left")));
      loopAnnots->add(std::move(dec));
    }
    // The entry's name, bound to `item`, or with stages, to the last
    // stage's value; each stage binds the name the next one reads.
    std::string entry = stages.empty() ? pattern.text : cursor + "e0";
    syntax::NodePtr let = syntax::makeNode(NodeKind::LetIn, at, entry);
    madeLets_.insert(let.get());
    let->loc = pattern.loc;
    let->add(syntax::makeNode(NodeKind::Params, at));
    let->add(syntax::makeNode(NodeKind::None, at));
    let->add(syntax::makeNode(NodeKind::Contracts, at));
    let->add(call(fn("item")));
    {
      std::function<syntax::NodePtr(size_t, const std::string &)> through =
          [&](size_t i, const std::string &x) -> syntax::NodePtr {
        if (i == stages.size()) {
          if (stages.empty())
            return syntax::clone(body);
          syntax::NodePtr last =
              syntax::makeNode(NodeKind::LetIn, at, pattern.text);
          madeLets_.insert(last.get());
          last->loc = pattern.loc;
          last->add(syntax::makeNode(NodeKind::Params, at));
          last->add(syntax::makeNode(NodeKind::None, at));
          last->add(syntax::makeNode(NodeKind::Contracts, at));
          last->add(name(x));
          last->add(syntax::clone(body));
          return last;
        }
        const Stage &st = stages[i];
        if (st.keep) {
          syntax::NodePtr cond = syntax::makeNode(NodeKind::If, at);
          cond->add(applyStage(*st.fn, x, at));
          cond->add(through(i + 1, x));
          cond->add(syntax::makeNode(NodeKind::Unit, at));
          return cond;
        }
        std::string y = cursor + "e" + std::to_string(i + 1);
        syntax::NodePtr m = syntax::makeNode(NodeKind::LetIn, at, y);
        madeLets_.insert(m.get());
        m->add(syntax::makeNode(NodeKind::Params, at));
        m->add(syntax::makeNode(NodeKind::None, at));
        m->add(syntax::makeNode(NodeKind::Contracts, at));
        m->add(applyStage(*st.fn, x, at));
        m->add(through(i + 1, y));
        return m;
      };
      let->add(through(0, entry));
    }
    syntax::NodePtr step = syntax::makeNode(NodeKind::Assign, at);
    step->add(name(cursor));
    step->add(call(fn("advance")));
    syntax::NodePtr seq = syntax::makeNode(NodeKind::Sequence, at);
    seq->add(std::move(let));
    seq->add(std::move(step));
    syntax::NodePtr loop = syntax::makeNode(NodeKind::While, at);
    loop->add(call(fn("more")));
    loop->add(std::move(loopAnnots));
    loop->add(std::move(seq));
    const Node &whileNode = *keep(std::move(loop));

    pushScope();
    if (range) {
      // The bounds are keys: of the container's first type argument.
      const sema::Instance *inst = types_.instanceOf(rt);
      Type key = inst && !inst->args.empty() ? inst->args[0] : Type();
      if (half) {
        if (!types_.generic(fn(half)) || !key) {
          popScope();
          return fail(*range, typeName(rt) +
                                  " cannot be walked from one bound: '" +
                                  fn(half) + "' is not defined");
        }
        const Node *bound = range->kids[half[0] == 'f' ? 0 : 1].get();
        Type marked = types_.instantiate(fn(half), {key}, bound->loc);
        if (!marked) {
          popScope();
          return std::nullopt;
        }
        syntax::NodePtr lit = syntax::makeNode(NodeKind::RecordLit, at);
        syntax::NodePtr field = syntax::makeNode(NodeKind::FieldInit, at, "at");
        field->add(syntax::clone(*bound));
        lit->add(std::move(field));
        R v = genExpr(*keep(std::move(lit)), marked);
        if (!v) {
          popScope();
          return v;
        }
        bind(lo, v->value, v->type, false);
      }
      for (auto [bound, hidden] : {std::pair(range->kids[0].get(), lo),
                                   std::pair(range->kids[1].get(), hi)}) {
        if (half)
          break;
        R v = genExpr(*bound, key);
        if (v && key)
          v = coerce(*v, key, *bound);
        if (!v) {
          popScope();
          return v;
        }
        bind(hidden, v->value, v->type, false);
      }
    }
    syntax::NodePtr begin = syntax::makeNode(NodeKind::Apply, at);
    begin->add(name(fn("begin")));
    args(begin);
    R c = genExpr(*keep(std::move(begin)), Type());
    if (!c) {
      popScope();
      return c;
    }
    bind(cursor, c->value, c->type, true);
    R w = genExpr(whileNode, Type());
    popScope();
    return w;
  }

  R genFor(const Node &n) {
    Location l = loc(n);
    const Node &pattern = *n.kids[0];
    const Node &iterable = *n.kids[1];
    const Node &stepNode = *n.kids[2];
    const Node &annots = *n.kids[3];
    const Node &body = *n.kids[4];
    if (pattern.kind != NodeKind::PVar)
      return fail(pattern, "a for loop binds a single name for now");
    // `@place(gpu)` makes the loop a placed sequence (ADR 0068, section 9):
    // its spreads become dispatches of one command buffer, and the loop
    // evaluates to `result unit gpu_error`.
    bool onGpu = false;
    if (n.kids.size() > 5)
      for (const syntax::NodePtr &a : n.kids[5]->kids) {
        if (a->text != "place")
          return fail(*a, "the attribute @" + a->text +
                              " is not supported on a for loop");
        if (a->kids.size() != 1 || a->kids[0]->kind != NodeKind::Name ||
            a->kids[0]->text != "gpu")
          return fail(*a, "@place takes one device, and only @place(gpu) is "
                          "supported yet");
        onGpu = true;
      }
    if (iterable.kind != NodeKind::Range) {
      if (onGpu || stepNode.kind != NodeKind::None)
        return fail(iterable, "a walk over a container takes no step and "
                              "no @place");
      return genWalk(n);
    }
    auto bounds = genRange(iterable);
    if (!bounds) return std::nullopt;
    Type t = bounds->first.type;
    // The bounds may be negative, as in `for i in -3 .. n`: scf.for compares
    // them signed, and `i` reads back in t, so they need no proof that they
    // are not negative (#888).
    Value lb = loopBound(l, bounds->first.value);
    Value ub = loopBound(l, bounds->second.value);
    Value step;
    if (stepNode.kind != NodeKind::None) {
      R s = genExpr(stepNode, t);
      if (!s) return s;
      if (!mlir::isa<IntType>(s->type))
        return fail(stepNode, "a step must be an integer, found " +
                                  typeName(s->type));
      step = toIndex(loc(stepNode), s->value);
    } else {
      step = create<mlir::arith::ConstantIndexOp>(l, 1);
    }

    std::vector<BindingPtr> vars = carried({&annots, &body});
    // The host runs a placed sequence's body while it encodes the
    // dispatches, before any of them runs, so nothing it computes can be
    // carried from one iteration to the next.
    if (onGpu && !vars.empty())
      return fail(n, "a for loop placed on the GPU cannot assign '" +
                         vars[0]->name +
                         "', which is declared outside it: its body runs on "
                         "the host before the GPU runs (ADR 0068, section 9)");
    if (onGpu && stepNode.kind != NodeKind::None)
      return fail(stepNode, "a for loop placed on the GPU steps by one");
    auto forOp = create<mlir::scf::ForOp>(l, lb, ub, step, values(vars));
    if (onGpu) {
      forOp->setAttr("pia.place", b_.getStringAttr("gpu"));
      forOp->setAttr("pia.sequence", b_.getUnitAttr());
    }
    Block *block = forOp.getBody();
    {
      OpBuilder::InsertionGuard guard(b_);
      // Without iteration arguments the builder adds an empty yield; it is
      // rebuilt below with the loop-carried values.
      if (!block->empty() && block->back().hasTrait<mlir::OpTrait::IsTerminator>())
        block->back().erase();
      b_.setInsertionPointToEnd(block);
      pushScope();
      setValues(vars, forOp.getRegionIterArgs());
      Value i = create<FromIndexOp>(loc(pattern), t, forOp.getInductionVar());
      if (!checkFresh(pattern.text, pattern.loc)) {
        popScope();
        return std::nullopt;
      }
      bind(pattern.text, i, t, false);
      debugName(i, pattern.text, t);
      debugIndex(mlir::cast<mlir::BlockArgument>(forOp.getInductionVar()), i);
      bool ok = genLoopAnnots(annots);
      if (ok)
        countIteration(l);
      LoopScope inLoop(frames_);
      Deeper deeper(loopDepth_);
      R r = ok ? genExpr(body, Type()) : std::nullopt;
      if (r && !checkLoopMoves()) r = std::nullopt;
      if (r && !mustUse(*r, body)) r = std::nullopt;
      if (r) create<mlir::scf::YieldOp>(l, values(vars));
      popScope();
      if (!r) return r;
    }
    setValues(vars, forOp.getResults());
    if (!onGpu)
      return unit();
    // The loop is proved as written, so its invariants hold after it on the
    // CPU. On the GPU they hold only if the run succeeded: a failed run may
    // leave every buffer the loop writes part written (ADR 0068, section 5),
    // so each of those is forgotten unless the status is 0.
    pushScope();
    Value gpuOk = gpuStatus(n);
    if (!gpuOk) {
      popScope();
      return std::nullopt;
    }
    std::set<std::string> written;
    collectWrittenBuffers(body, written);
    for (const std::string &name : written) {
      BindingPtr wb = lookup(name);
      if (!wb || !elementType(wb->type))
        continue;
      auto h = create<contract::HavocOthersOp>(l, wb->value, gpuOk, Value());
      h->setAttr("pia.unless_ok", b_.getUnitAttr());
    }
    R r = gpuItem(n, "__pia_gpu_result", true);
    popScope();
    return r;
  }

  // --- spread (ADR 0060) --------------------------------------------------

  // The innermost `spread` being generated: its loop variable, and for each
  // buffer the body writes, the owner array that says which of its cells an
  // iteration owns (none: the identity, iteration i owns cell i).
  struct SpreadScope {
    std::string var;
    Value iv;                          // the loop variable, at its range type
    std::set<const Binding *> outside; // the bindings in scope before it
    std::set<std::string> written;     // the buffers the body writes
    std::map<std::string, BindingPtr> owners;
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
  };
  std::optional<SpreadScope> spread_;

  // The names of buffers the body writes: element by element, or by
  // passing them to a call's `out` or `inout` parameter.
  void collectWrittenBuffers(const Node &n, std::set<std::string> &out) {
    if (n.kind == NodeKind::Assign && n.kids[0]->kind == NodeKind::Index &&
        n.kids[0]->kids[0]->kind == NodeKind::Name)
      out.insert(n.kids[0]->kids[0]->text);
    if (n.kind == NodeKind::Apply && n.kids[0]->kind == NodeKind::Name)
      if (auto it = sigs_.find(n.kids[0]->text); it != sigs_.end()) {
        const sema::FuncSig &sig = it->second;
        for (size_t k = 1; k < n.kids.size() && k - 1 < sig.params.size(); ++k)
          if (n.kids[k]->kind == NodeKind::Name &&
              (sema::hasModifier(sig.params[k - 1].modifiers, "out") ||
               sema::hasModifier(sig.params[k - 1].modifiers, "inout")))
            out.insert(n.kids[k]->text);
      }
    for (const syntax::NodePtr &k : n.kids)
      if (k)
        collectWrittenBuffers(*k, out);
  }

  // A written buffer may only be indexed, or measured with `len`, in a
  // spread body: anything else could reach a cell the iteration does not
  // own (ADR 0060, section 1).
  const Node *strayUse(const Node &n, const Node *parent,
                       const std::set<std::string> &written) {
    if (n.kind == NodeKind::Name && written.count(n.text)) {
      bool indexed = parent && parent->kind == NodeKind::Index &&
                     parent->kids[0].get() == &n;
      // `len xs`, or `old xs`, which only contracts and lemmas can use.
      bool measured =
          parent && parent->kind == NodeKind::Apply &&
          parent->kids.size() == 2 && parent->kids[1].get() == &n &&
          parent->kids[0]->kind == NodeKind::Name &&
          (parent->kids[0]->text == "len" || parent->kids[0]->text == "old");
      // An argument of a call to a function with a footprint for it, or
      // of a lemma, which is erased; checked at the call.
      bool passed = false;
      if (parent && parent->kind == NodeKind::Apply &&
          parent->kids[0]->kind == NodeKind::Name &&
          parent->kids[0].get() != &n)
        if (auto it = sigs_.find(parent->kids[0]->text); it != sigs_.end()) {
          const sema::FuncSig &sig = it->second;
          size_t at = 0;
          for (size_t k = 1; k < parent->kids.size(); ++k)
            if (parent->kids[k].get() == &n)
              at = k - 1;
          // A lemma is erased, and a spec function is only for contracts
          // and lemmas: neither runs.
          bool lemma = sig.item && (hasFlag(*sig.item, "lemma") ||
                                    hasFlag(*sig.item, "spec"));
          passed =
              lemma || llvm::any_of(footprintsOf(sig), [&](const Footprint &f) {
                return f.buf == at;
              });
        }
      // A read-only argument, which is checked at the call: the buffer
      // must be published there (ADR 0086).
      if (!passed && parent && parent->kind == NodeKind::Apply &&
          parent->kids[0]->kind == NodeKind::Name &&
          parent->kids[0].get() != &n) {
        size_t at = 0;
        for (size_t k = 1; k < parent->kids.size(); ++k)
          if (parent->kids[k].get() == &n)
            at = k - 1;
        auto set = overloadSet(parent->kids[0]->text);
        passed = !set.empty() && llvm::all_of(set, [&](const sema::FuncSig *f) {
          return !f->isGeneric() && at < f->params.size() &&
                 readOnlyParam(f->params[at]);
        });
      }
      // A collective's argument, which publishes the buffer: a collective
      // takes no out or inout parameter, so it reads the buffer once every
      // iteration has written its cells (ADR 0086).
      bool exchanged =
          parent && isCollective(*parent) && parent->kids[0].get() != &n;
      if (!indexed && !measured && !passed && !exchanged)
        return &n;
    }
    // Contracts are erased, so what they read cannot race.
    if (n.kind == NodeKind::Assert || n.kind == NodeKind::Assume)
      return nullptr;
    for (const syntax::NodePtr &k : n.kids)
      if (k)
        if (const Node *bad = strayUse(*k, &n, written))
          return bad;
    return nullptr;
  }

  // The goal that iteration `i` owns cell `idx` of `buf`, at an access in a
  // spread body: `idx = i`, or `owner.[idx] = i` under `@owns(buf, owner)`.
  bool ownedHere(const Node &at, const BindingPtr &buf, Value idx, bool write) {
    if (!spread_ || contract_ || ghost_)
      return true;
    if (!spread_->outside.count(buf.get()) ||
        !spread_->written.count(buf->name))
      return true;
    // After a collective that takes `buf`, every cell is readable and none
    // writable until the next collective (ADR 0086, section 4).
    if (spread_->halo.count(buf->name)) {
      if (!write)
        return true;
      fail(at, "'" + buf->name +
                   "' was passed to a collective, which published it: "
                   "every iteration may read any of its cells and none may "
                   "write it until the next collective (ADR 0086)");
      return false;
    }
    Location l = loc(at);
    Value cell;
    std::string by;
    auto owner = spread_->owners.find(buf->name);
    if (owner != spread_->owners.end()) {
      Type et = elementType(owner->second->type);
      cell = create<LoadOp>(l, et, owner->second->value, idx);
      by = owner->second->name + ".[c] = " + spread_->var;
    } else {
      cell = create<FromIndexOp>(l, types_.usize(), idx);
      by = "c = " + spread_->var;
    }
    Value ok = cmp(l, CmpPredicate::eq, cell, spread_->iv);
    auto a = create<contract::AssertOp>(l, ok);
    a->setAttr("pia.claim",
               b_.getStringAttr("the iteration owns the cell it " +
                                std::string(write ? "writes" : "reads") +
                                " in '" + buf->name + "' (" + by + ")"));
    return true;
  }

  // The `@owns` attributes of the function being generated.
  std::vector<const Node *> owns_;

  // Sets up the footprint checks of a function with `@owns` (ADR 0060):
  // its owned buffers can only be indexed, measured, or passed to a call
  // with a footprint of its own, and every access is a goal.
  bool footprintScope(const Node &item) {
    SpreadScope sc;
    const Node *bNode = nullptr;
    for (const Node *a : owns_) {
      BindingPtr buf = lookup(a->kids[0]->text);
      BindingPtr owner = lookup(a->kids[1]->text);
      BindingPtr b = lookup(a->kids[2]->text);
      if (!buf || !buf->isParam || !elementType(buf->type)) {
        fail(*a->kids[0], "@owns names a buffer parameter first");
        return false;
      }
      if (!owner || !owner->isParam || !elementType(owner->type) ||
          !mlir::isa<IntType>(elementType(owner->type))) {
        fail(*a->kids[1], "@owns names an owner array parameter second");
        return false;
      }
      if (!b || !b->isParam || !mlir::isa<IntType>(b->type)) {
        fail(*a->kids[2], "@owns names an integer parameter third, the owner "
                          "of the cells it may touch");
        return false;
      }
      if (bNode && bNode->text != a->kids[2]->text) {
        fail(*a->kids[2], "every @owns of a function names the same owner");
        return false;
      }
      bNode = a->kids[2].get();
      sc.var = b->name;
      sc.iv = b->value;
      sc.written.insert(buf->name);
      sc.owners[buf->name] = owner;
      sc.outside.insert(buf.get());
    }
    const Node &body = *item.kids.back();
    if (const Node *bad = strayUse(body, nullptr, sc.written)) {
      fail(*bad,
           "'" + bad->text +
               "' has a footprint (@owns), so it can only "
               "be indexed here, or passed to a function with a footprint");
      return false;
    }
    sc.footprint = true;
    spread_ = std::move(sc);
    return true;
  }

  // Where a callee's `@owns(buf, owner, b)` puts its buffer, owner and
  // owner value among its parameters.
  struct Footprint {
    size_t buf, owner, b;
  };
  std::vector<Footprint> footprintsOf(const sema::FuncSig &sig) {
    std::vector<Footprint> out;
    if (!sig.item)
      return out;
    const Node &ret = *sig.item->kids[1];
    if (ret.kind != NodeKind::RetAnnot || ret.kids.size() < 2)
      return out;
    auto index = [&](const std::string &name) -> std::optional<size_t> {
      for (size_t i = 0; i < sig.params.size(); ++i)
        if (sig.params[i].name == name)
          return i;
      return std::nullopt;
    };
    for (const syntax::NodePtr &a : ret.kids[1]->kids) {
      if (a->text != "owns" || a->kids.size() != 3)
        continue;
      auto x = index(a->kids[0]->text), o = index(a->kids[1]->text),
           b = index(a->kids[2]->text);
      if (x && o && b)
        out.push_back({*x, *o, *b});
    }
    return out;
  }

  // A buffer that a spread writes, or that a function owns, passed to a
  // call: the callee must own it by the same owner array, and the goal is
  // that it touches the iteration's cells, `b = i` (ADR 0060).
  // Whether a call reads a buffer parameter and never writes it.
  static bool readOnlyParam(const sema::Param &p) {
    return !sema::hasModifier(p.modifiers, "mutable") &&
           !sema::hasModifier(p.modifiers, "out") &&
           !sema::hasModifier(p.modifiers, "inout") &&
           !sema::hasModifier(p.modifiers, "moved");
  }

  bool checkFootprintCall(const Node &n, const sema::FuncSig &sig,
                          const std::vector<const Node *> &args) {
    // A collective's buffer arguments are published, not written: it takes
    // no out or inout parameter (ADR 0086).
    if (!spread_ || contract_ || ghost_ || &n == inCollective_)
      return true;
    std::vector<Footprint> fps = footprintsOf(sig);
    for (size_t i = 0; i < args.size(); ++i) {
      const Node &arg = *args[i];
      if (arg.kind != NodeKind::Name || !spread_->written.count(arg.text))
        continue;
      BindingPtr buf = lookup(arg.text);
      if (!buf || !spread_->outside.count(buf.get()))
        continue;
      if (spread_->halo.count(arg.text)) {
        // A published buffer may be read by every iteration, so it may be
        // passed where the callee only reads it (ADR 0086).
        if (i < sig.params.size() && readOnlyParam(sig.params[i]))
          continue;
        return fail(arg, "'" + arg.text +
                             "' was published by a collective, so no "
                             "iteration may write it until the next "
                             "collective (ADR 0086)"),
               false;
      }
      auto fp =
          llvm::find_if(fps, [&](const Footprint &f) { return f.buf == i; });
      auto owner = spread_->owners.find(arg.text);
      if (fp == fps.end() && i < sig.params.size() &&
          readOnlyParam(sig.params[i]))
        return fail(arg, "'" + arg.text + "' is written in this spread, so '" +
                             sig.name +
                             "' could read a cell another iteration is "
                             "writing: pass it after a collective publishes "
                             "it (ADR 0086), or give '" +
                             sig.name + "' a footprint, @owns (ADR 0060)"),
               false;
      if (fp == fps.end())
        return fail(arg, "'" + arg.text + "' is passed to '" + sig.name +
                             "', which has no footprint for it: give it "
                             "@owns(" +
                             sig.params[i].name +
                             ", owner, b) "
                             "(ADR 0060)"),
               false;
      if (owner == spread_->owners.end())
        return fail(arg, "'" + arg.text +
                             "' has no owner array here, so it "
                             "cannot be passed to a call with a footprint: "
                             "give the spread @owns(" +
                             arg.text + ", owner) (ADR 0060)"),
               false;
      const Node &ownerArg = *args[fp->owner];
      if (ownerArg.kind != NodeKind::Name ||
          lookup(ownerArg.text) != owner->second)
        return fail(ownerArg, "the footprint's owner must be '" +
                                  owner->second->name + "', the owner of '" +
                                  arg.text + "' here"),
               false;
      R bv = genExpr(*args[fp->b], Type());
      if (!bv)
        return false;
      Location l = loc(*args[fp->b]);
      auto as = create<contract::AssertOp>(
          l, cmp(l, CmpPredicate::eq, bv->value, spread_->iv));
      as->setAttr("pia.claim",
                  b_.getStringAttr("the call touches only the cells the "
                                   "iteration owns in '" +
                                   arg.text + "' (its '" +
                                   sig.params[fp->b].name + "' is '" +
                                   spread_->var + "')"));
    }
    return true;
  }

  R genSpread(const Node &n) {
    Location l = loc(n);
    const Node &pattern = *n.kids[0];
    const Node &iterable = *n.kids[1];
    const Node &attrs = *n.kids[2];
    const Node &annots = *n.kids[3];
    const Node &body = *n.kids[4];
    if (spread_)
      return fail(n, spread_->footprint
                         ? "a spread in a function with @owns is not "
                           "supported yet"
                         : "a spread inside a spread is not supported yet");
    if (pattern.kind != NodeKind::PVar)
      return fail(pattern, "a spread binds a single name for now");
    if (iterable.kind != NodeKind::Range)
      return fail(iterable,
                  "a spread runs over a range 'lo..hi' for now (ADR 0060)");
    for (const syntax::NodePtr &a : annots.kids)
      if (a->kind != NodeKind::Ensures)
        return fail(*a, "a spread takes 'ensures', not a loop invariant or a "
                        "measure: its iterations are not in sequence");
    if (!costs_.empty())
      return fail(n, "a spread in a function with a cost clause is not "
                     "supported yet (ADR 0062)");
    std::vector<BindingPtr> vars = carried({&body});
    if (!vars.empty())
      return fail(n, "a spread body cannot assign '" + vars[0]->name +
                         "', which is declared outside it: iterations run at "
                         "the same time (ADR 0060)");
    SpreadScope sc;
    sc.var = pattern.text;
    sc.range = &iterable;
    collectWrittenBuffers(body, sc.written);
    for (const auto &scope : scopes_)
      for (const auto &[name, b] : scope)
        sc.outside.insert(b.get());
    if (const Node *bad = strayUse(body, nullptr, sc.written))
      return fail(*bad,
                  "'" + bad->text +
                      "' is written in this spread, so it "
                      "can only be indexed here: passing it on could reach "
                      "a cell another iteration writes (ADR 0060)");
    // Every iteration must reach the same collectives in the same order
    // (ADR 0086, section 2).
    if (!checkProtocol(body, sc))
      return std::nullopt;
    bool onGpu = false;
    for (const syntax::NodePtr &a : attrs.kids) {
      if (a->text == "place") {
        if (a->kids.size() != 1 || a->kids[0]->kind != NodeKind::Name ||
            a->kids[0]->text != "gpu")
          return fail(*a, "@place takes one device, and only @place(gpu) is "
                          "supported yet; a spread runs on the CPU without it");
        onGpu = true;
        continue;
      }
      if (a->text != "owns")
        return fail(*a, "the attribute @" + a->text +
                            " is not supported on a spread yet");
      if (a->kids.size() != 2 || a->kids[0]->kind != NodeKind::Name ||
          a->kids[1]->kind != NodeKind::Name)
        return fail(*a, "@owns takes a buffer and an owner array: "
                        "@owns(buf, owner)");
      BindingPtr owner = lookup(a->kids[1]->text);
      if (!owner || !elementType(owner->type) ||
          !mlir::isa<IntType>(elementType(owner->type)))
        return fail(*a->kids[1], "an owner must be an array of integers");
      if (sc.written.count(owner->name))
        return fail(*a->kids[1], "the owner array '" + owner->name +
                                     "' must not be written in the spread");
      sc.owners[a->kids[0]->text] = owner;
    }
    // On the GPU an owner array is only a proof fact: the kernel writes
    // where the body says (ADR 0068, section 9).
    if (onGpu && sc.collectives)
      return fail(n, "a spread with collectives runs on the CPU only for "
                     "now (ADR 0086)");
    auto bounds = genRange(iterable);
    if (!bounds)
      return std::nullopt;
    Type t = bounds->first.type;
    sc.lo = bounds->first.value;
    sc.hi = bounds->second.value;
    Value lb = toIndex(l, bounds->first.value);
    Value ub = toIndex(l, bounds->second.value);
    Value step = create<mlir::arith::ConstantIndexOp>(l, 1);
    auto forOp = create<mlir::scf::ForOp>(l, lb, ub, step, mlir::ValueRange{});
    forOp->setAttr("pia.spread", b_.getUnitAttr());
    // Codegen splits the body into phases at its collectives (ADR 0086,
    // section 4).
    if (sc.collectives)
      forOp->setAttr("pia.collectives", b_.getUnitAttr());
    if (onGpu)
      forOp->setAttr("pia.place", b_.getStringAttr("gpu"));
    Block *block = forOp.getBody();
    {
      OpBuilder::InsertionGuard guard(b_);
      if (!block->empty() &&
          block->back().hasTrait<mlir::OpTrait::IsTerminator>())
        block->back().erase();
      b_.setInsertionPointToEnd(block);
      pushScope();
      Value i = create<FromIndexOp>(loc(pattern), t, forOp.getInductionVar());
      if (!checkFresh(pattern.text, pattern.loc)) {
        popScope();
        return std::nullopt;
      }
      bind(pattern.text, i, t, false);
      debugName(i, pattern.text, t);
      debugIndex(mlir::cast<mlir::BlockArgument>(forOp.getInductionVar()), i);
      sc.iv = i;
      // The iteration starts with its own cells as they were before the
      // loop: no other iteration writes them (ADR 0060).
      for (const std::string &name : sc.written) {
        BindingPtr wb = lookup(name);
        if (!wb || !sc.outside.count(wb.get()))
          continue;
        auto owner = sc.owners.find(name);
        Value ov = owner != sc.owners.end() ? owner->second->value : Value();
        auto h = create<contract::HavocOthersOp>(l, wb->value, i, ov);
        h->setAttr("pia.from_start", b_.getUnitAttr());
      }
      spread_ = std::move(sc);
      LoopScope inLoop(frames_);
      Deeper deeper(loopDepth_);
      R r = genExpr(body, Type());
      if (r && !checkLoopMoves())
        r = std::nullopt;
      if (r && !mustUse(*r, body))
        r = std::nullopt;
      // Each `ensures` is proved at the end of one iteration, with every
      // cell of a written buffer that another iteration owns forgotten,
      // so it holds whatever the others write (ADR 0060). A buffer the
      // last collective published is written by no iteration after it.
      if (r && !annots.kids.empty()) {
        for (const std::string &name : spread_->written) {
          if (spread_->halo.count(name))
            continue;
          BindingPtr wb = lookup(name);
          if (!wb || !spread_->outside.count(wb.get()))
            continue;
          auto owner = spread_->owners.find(name);
          Value ov =
              owner != spread_->owners.end() ? owner->second->value : Value();
          create<contract::HavocOthersOp>(l, wb->value, spread_->iv, ov);
        }
        for (const syntax::NodePtr &a : annots.kids) {
          SpreadScope saved = *spread_;
          spread_.reset();
          R p = genPredicate(*a->kids[0]);
          spread_ = std::move(saved);
          if (!p) {
            r = std::nullopt;
            break;
          }
          auto as = create<contract::AssertOp>(loc(*a), p->value);
          as->setAttr("pia.claim",
                      b_.getStringAttr("the spread's postcondition holds for "
                                       "an iteration, whatever the others "
                                       "write"));
        }
      }
      spread_.reset();
      if (r)
        create<mlir::scf::YieldOp>(l);
      popScope();
      if (!r)
        return r;
    }
    // After the loop, every iteration's `ensures` holds:
    // `forall (i in lo .. hi). p`. On the GPU, only if the run succeeded:
    // a failed run may leave the buffers part written (ADR 0068, section 5).
    Value gpuOk;
    if (onGpu) {
      pushScope();
      gpuOk = gpuStatus(n);
      if (!gpuOk) {
        popScope();
        return std::nullopt;
      }
    }
    for (const syntax::NodePtr &a : annots.kids) {
      auto q = std::make_unique<Node>();
      q->kind = NodeKind::Quantifier;
      q->text = "forall";
      q->loc = a->loc;
      auto binder = std::make_unique<Node>();
      binder->kind = NodeKind::RangeBinder;
      binder->text = pattern.text;
      binder->loc = pattern.loc;
      binder->kids.push_back(syntax::clone(iterable));
      q->kids.push_back(std::move(binder));
      q->kids.push_back(syntax::clone(*a->kids[0]));
      R all = genPredicate(*q);
      if (!all) {
        if (onGpu)
          popScope();
        return all;
      }
      derivedAssume(loc(*a),
                    gpuOk ? implies(loc(*a), gpuOk, all->value) : all->value);
    }
    if (onGpu) {
      R r = gpuItem(n, "__pia_gpu_result", true);
      popScope();
      return r;
    }
    return unit();
  }

  // --- collectives (ADR 0086) ---------------------------------------------

  // The if, for or while being generated as a barrier, so that the hook in
  // genExprOf lets it through the second time.
  const Node *inCompound_ = nullptr;

  // The call being generated as a collective's, so that genApply's hook
  // lets it through to overload resolution.
  const Node *inCollective_ = nullptr;

  // `@collective` or `@collective(xs, ...)` after a function's return type
  // (ADR 0086, section 1), or null.
  static const Node *collectiveAttrOf(const Node *item) {
    if (!item || item->kids.size() < 2)
      return nullptr;
    const Node &ret = *item->kids[1];
    if (ret.kind != NodeKind::RetAnnot || ret.kids.size() < 2 || !ret.kids[1])
      return nullptr;
    for (const syntax::NodePtr &a : ret.kids[1]->kids)
      if (a && a->text == "collective")
        return a.get();
    return nullptr;
  }

  // The positions, among its value parameters, of the parameters a
  // collective gathers.
  std::vector<size_t> gatheredOf(const sema::FuncSig &sig) {
    std::vector<size_t> out;
    const Node *a = collectiveAttrOf(sig.item);
    if (!a)
      return out;
    std::vector<std::string> names;
    if (sig.isGeneric())
      for (const Node *p : valueParamsOf(sig))
        names.push_back(p->text);
    else
      for (const sema::Param &p : sig.params)
        names.push_back(p.name);
    for (const syntax::NodePtr &k : a->kids)
      for (size_t i = 0; i < names.size(); ++i)
        if (k->kind == NodeKind::Name && names[i] == k->text)
          out.push_back(i);
    return out;
  }

  // Which of a collective's value parameters are ranges, which its call
  // does not pass: the call gets the spread's range there (ADR 0086).
  std::vector<bool> rangeParamsOf(const sema::FuncSig &sig) {
    std::vector<bool> out;
    if (sig.isGeneric()) {
      for (const Node *p : valueParamsOf(sig))
        out.push_back(!p->kids.empty() && p->kids[0]->kind == NodeKind::Annot &&
                      p->kids[0]->kids[1]->kind == NodeKind::TypeName &&
                      p->kids[0]->kids[1]->text == "range");
      return out;
    }
    for (const sema::Param &p : sig.params)
      out.push_back(p.type == types_.rangeType());
    return out;
  }

  // The positions, among a call's written arguments, of those a
  // collective gathers.
  std::vector<size_t> gatheredArgsOf(const sema::FuncSig &sig) {
    std::vector<bool> range = rangeParamsOf(sig);
    std::vector<size_t> gathered = gatheredOf(sig), out;
    size_t arg = 0;
    for (size_t i = 0; i < range.size(); ++i) {
      if (range[i])
        continue;
      if (llvm::is_contained(gathered, i))
        out.push_back(arg);
      ++arg;
    }
    return out;
  }

  // A function that `name` may call and that is a collective, or null.
  const sema::FuncSig *collectiveSig(const std::string &name) {
    if (lookup(name))
      return nullptr;
    for (const sema::FuncSig *s : overloadSet(name))
      if (collectiveAttrOf(s->item))
        return s;
    return nullptr;
  }

  // Whether `n` calls a collective. The compiler knows none by name: a
  // collective is any function marked `@collective` (ADR 0086).
  bool isCollective(const Node &n) {
    if (n.kind != NodeKind::Apply || n.kids.empty())
      return false;
    const Node *f = n.kids[0].get();
    if (f->kind == NodeKind::Instantiate && !f->kids.empty())
      f = f->kids[0].get();
    return f->kind == NodeKind::Name && f->flags != "prelude" &&
           collectiveSig(f->text);
  }

  // Checks `@collective` on the function being generated and marks it, so
  // codegen calls it once for the whole spread (ADR 0086, section 1).
  bool markCollective(const Node &attr, const sema::FuncSig &sig,
                      mlir::func::FuncOp fn, bool isExtern) {
    if (isExtern || hasFlag(*sig.item, "spec") || hasFlag(*sig.item, "lemma"))
      return fail(attr, "@collective is for a function with a Pia body, "
                        "which codegen runs once for the whole spread: "
                        "not an extern, a spec function or a lemma"),
             false;
    for (const sema::Param &p : sig.params)
      if (writes(p) || sema::hasModifier(p.modifiers, "mutable"))
        return fail(attr, "a collective takes no out, inout or mutable "
                          "parameter: it runs once for every iteration, so "
                          "what it writes would be no iteration's (ADR "
                          "0086); '" +
                              p.name + "' is one"),
               false;
    std::set<std::string> seen;
    for (const syntax::NodePtr &k : attr.kids) {
      auto p = llvm::find_if(sig.params, [&](const sema::Param &q) {
        return k->kind == NodeKind::Name && q.name == k->text;
      });
      if (p == sig.params.end())
        return fail(*k, "@collective names the parameters it gathers, as "
                        "in @collective(xs)"),
               false;
      BindingPtr pb = lookup(p->name);
      if (!mlir::isa<SliceType>(p->type) || !pb || !pb->over)
        return fail(*k, "a gathered parameter is an array over a range "
                        "parameter, '(r : range) (" +
                            p->name +
                            " : [t; r])', which holds every iteration's "
                            "argument at its position (ADR 0086)"),
               false;
      if (!seen.insert(p->name).second)
        return fail(*k, "'" + p->name + "' is gathered twice"), false;
    }
    fn->setAttr("pia.collective", b_.getUnitAttr());
    return true;
  }

  // At a collective, and around an if, for or while that holds one, the
  // other iterations may have written their cells: forget them, and close
  // the halo window (ADR 0086, section 3). A buffer the last collective
  // published was written by no iteration since, so it keeps its cells.
  bool spreadBarrier(Location l) {
    std::set<std::string> published = std::move(spread_->halo);
    spread_->halo.clear();
    for (const std::string &name : spread_->written) {
      if (published.count(name))
        continue;
      BindingPtr wb = lookup(name);
      if (!wb || !spread_->outside.count(wb.get()))
        continue;
      auto owner = spread_->owners.find(name);
      Value ov =
          owner != spread_->owners.end() ? owner->second->value : Value();
      create<contract::HavocOthersOp>(l, wb->value, spread_->iv, ov);
    }
    for (const Node *inv : std::vector<const Node *>(spread_->shared))
      if (!shareInvariant(l, *inv))
        return false;
    return true;
  }

  // Whether a gathered argument is the same function of the iteration in
  // every iteration (ADR 0086, amended): it names only what an invariant shared
  // at a collective may (ownValueIn), reads only buffers the spread does not
  // write or that a collective published, and is made of reads,
  // comparisons, `&&`, `||` and `if`, with no other call and no arithmetic, so
  // the spec reading of it is the value the code computes.
  bool sharedArgument(const Node &arg) {
    if (ownValueIn(arg, {}))
      return false;
    std::function<bool(const Node &)> ok = [&](const Node &n) -> bool {
      switch (n.kind) {
      case NodeKind::Name:
      case NodeKind::IntLit:
      case NodeKind::BoolLit:
        return true;
      case NodeKind::Index: {
        const Node &base = *n.kids[0];
        if (base.kind != NodeKind::Name)
          return false;
        if (spread_->written.count(base.text) &&
            !spread_->halo.count(base.text))
          return false;
        return ok(*n.kids[1]);
      }
      case NodeKind::Binary: {
        static const std::set<std::string> ops = {"&&", "||"};
        return ops.count(n.text) && ok(*n.kids[0]) && ok(*n.kids[1]);
      }
      // A comparison, which expansion makes a call of the prelude's.
      case NodeKind::Apply: {
        static const std::set<std::string> ops = {"eq", "ne", "lt",  "gt",
                                                  "le", "ge", "and", "or"};
        const Node &head = *n.kids[0];
        if (head.kind != NodeKind::Name || head.flags != "prelude" ||
            !ops.count(head.text))
          return false;
        for (size_t k = 1; k < n.kids.size(); ++k)
          if (!ok(*n.kids[k]))
            return false;
        return true;
      }
      case NodeKind::If:
        for (const syntax::NodePtr &k : n.kids)
          if (!k || !ok(*k))
            return false;
        return true;
      default:
        return false;
      }
    };
    return ok(arg);
  }

  // Every cell of the gathered array `tmp` is that argument as the
  // iteration at its position computes it: `forall (i' in lo .. hi).
  // tmp.[i' - lo] = arg[i := i']`. Every iteration evaluates it in the
  // same phase, over buffers no iteration writes in it, so this holds
  // with the other iterations' cells forgotten (ADR 0086, amended).
  bool shareGathered(Location l, const Node &arg, const std::string &tmp) {
    std::string var = spread_->var;
    std::string all = "$every_" + var;
    std::function<void(Node &)> rename = [&](Node &k) {
      if (k.kind == NodeKind::Name && k.text == var)
        k.text = all;
      for (syntax::NodePtr &c : k.kids)
        if (c)
          rename(*c);
    };
    const Node &range = *spread_->range;
    auto at = syntax::makeNode(NodeKind::Binary, arg.loc, "-");
    at->add(syntax::makeNode(NodeKind::Name, arg.loc, all));
    at->add(syntax::clone(*range.kids[0]));
    auto cell = syntax::makeNode(NodeKind::Index, arg.loc, "");
    cell->add(syntax::makeNode(NodeKind::Name, arg.loc, tmp));
    cell->add(std::move(at));
    syntax::NodePtr value = syntax::clone(arg);
    rename(*value);
    auto eq = syntax::makeNode(NodeKind::Binary, arg.loc, "=");
    eq->add(std::move(cell));
    eq->add(std::move(value));
    auto q = std::make_unique<Node>();
    q->kind = NodeKind::Quantifier;
    q->text = "forall";
    q->loc = arg.loc;
    auto binder = std::make_unique<Node>();
    binder->kind = NodeKind::RangeBinder;
    binder->text = all;
    binder->loc = arg.loc;
    binder->kids.push_back(syntax::clone(range));
    q->kids.push_back(std::move(binder));
    q->kids.push_back(std::move(eq));
    SpreadScope saved = *spread_;
    spread_.reset();
    struct Restore {
      std::optional<SpreadScope> &to;
      SpreadScope &from;
      ~Restore() { to = from; }
    } restore{spread_, saved};
    R every = genPredicate(*keep(std::move(q)));
    if (!every)
      return false;
    derivedAssume(l, every->value);
    return true;
  }

  // An invariant of a loop that holds a collective, at one of its
  // collectives (ADR 0089): with the other iterations' cells forgotten,
  // this iteration proves its own instance, which so holds whatever they
  // wrote, and then learns every iteration's, `forall (i in lo .. hi). p`.
  bool shareInvariant(Location l, const Node &inv) {
    SpreadScope saved = *spread_;
    std::string var = saved.var;
    spread_.reset();
    struct Restore {
      std::optional<SpreadScope> &to;
      SpreadScope &from;
      ~Restore() { to = from; }
    } restore{spread_, saved};
    R own = genPredicate(inv);
    if (!own)
      return false;
    auto as = create<contract::AssertOp>(loc(inv), own->value);
    as->setAttr("pia.claim",
                b_.getStringAttr("the loop invariant holds for this "
                                 "iteration at the collective, whatever the "
                                 "others write"));
    std::string all = "$every_" + var;
    std::function<void(Node &)> rename = [&](Node &k) {
      if (k.kind == NodeKind::Name && k.text == var)
        k.text = all;
      for (syntax::NodePtr &c : k.kids)
        if (c)
          rename(*c);
    };
    auto q = std::make_unique<Node>();
    q->kind = NodeKind::Quantifier;
    q->text = "forall";
    q->loc = inv.loc;
    auto binder = std::make_unique<Node>();
    binder->kind = NodeKind::RangeBinder;
    binder->text = all;
    binder->loc = inv.loc;
    binder->kids.push_back(syntax::clone(*saved.range));
    q->kids.push_back(std::move(binder));
    syntax::NodePtr body = syntax::clone(inv);
    rename(*body);
    q->kids.push_back(std::move(body));
    R every = genPredicate(*keep(std::move(q)));
    if (!every)
      return false;
    derivedAssume(l, every->value);
    return true;
  }

  // What an invariant shared at a collective may name: the spread's
  // variable, the variables of the loops around it and names bound
  // before the spread, but no value of this iteration's own, which would
  // mean something else in another iteration (ADR 0089).
  const Node *ownValueIn(const Node &n, const std::set<std::string> &bound) {
    if (n.kind == NodeKind::Name && n.text != spread_->var &&
        !spread_->loopVars.count(n.text) && !bound.count(n.text))
      if (BindingPtr b = lookup(n.text); b && !spread_->outside.count(b.get()))
        return &n;
    std::set<std::string> inner = bound;
    for (const syntax::NodePtr &k : n.kids)
      if (k && (k->kind == NodeKind::RangeBinder || k->kind == NodeKind::PVar))
        inner.insert(k->text);
    for (const syntax::NodePtr &k : n.kids)
      if (k)
        if (const Node *bad = ownValueIn(*k, inner))
          return bad;
    return nullptr;
  }

  R genCollectiveCompound(const Node &n, Type expected) {
    Location l = loc(n);
    if (!spreadBarrier(l))
      return std::nullopt;
    // A loop's invariants are shared at the collectives in its body.
    size_t mark = spread_->shared.size();
    std::set<std::string> vars = spread_->loopVars;
    if (n.kind == NodeKind::For) {
      spread_->loopVars.insert(n.kids[0]->text);
      for (const syntax::NodePtr &a : n.kids[3]->kids) {
        if (a->kind != NodeKind::Invariant)
          continue;
        if (const Node *bad = ownValueIn(*a->kids[0], {}))
          return fail(*bad, "'" + bad->text +
                                "' is this iteration's own value, but every "
                                "iteration learns this invariant at the "
                                "collectives in the loop: name only cells, "
                                "the loop's variables and names bound before "
                                "the spread (ADR 0089)");
        spread_->shared.push_back(a->kids[0].get());
      }
    }
    const Node *saved = inCompound_;
    inCompound_ = &n;
    R r = genExprOf(n, expected);
    inCompound_ = saved;
    if (spread_) {
      spread_->shared.resize(mark);
      spread_->loopVars = vars;
    }
    if (r && spread_ && !spreadBarrier(l))
      return std::nullopt;
    return r;
  }

  // A call of a collective in a spread body (ADR 0086, sections 1 and 4).
  // Each gathered argument becomes the slice of every iteration's
  // argument, a fresh buffer of which the iteration knows its length and
  // its own cell, and the call is generated as any other, after a barrier.
  // Codegen gathers the buffer and runs the call once.
  R genCollectiveApply(const Node &n, const std::string &name, Type expected) {
    Location l = loc(n);
    if (!spread_ || spread_->footprint || contract_ || ghost_)
      return fail(n, "'" + name +
                         "' is a collective (@collective), which every "
                         "iteration of a spread joins: it can only be "
                         "called in a spread's body (ADR 0086)");
    const sema::FuncSig *first = collectiveSig(name);
    std::vector<size_t> gathered = gatheredOf(*first);
    std::vector<bool> ranges = rangeParamsOf(*first);
    for (const sema::FuncSig *s : overloadSet(name))
      if (!collectiveAttrOf(s->item) || gatheredOf(*s) != gathered ||
          rangeParamsOf(*s) != ranges)
        return fail(n, "every overload of the collective '" + name +
                           "' must be a collective with the same range and "
                           "gathered parameters (ADR 0086)");
    size_t written = llvm::count(ranges, false);
    // `barrier ()`: a collective with no parameters, called with unit.
    bool unitCall =
        written == 0 && n.kids.size() == 2 && n.kids[1]->kind == NodeKind::Unit;
    if (n.kids.size() - 1 != written && !unitCall)
      return fail(n, "'" + name + "' takes " + plural(written, "argument") +
                         ", given " + std::to_string(n.kids.size() - 1) +
                         "; its range is the spread's, which the call "
                         "passes itself (ADR 0086)");
    auto call = syntax::makeNode(NodeKind::Apply, n.loc);
    call->flags = n.flags;
    call->add(syntax::clone(*n.kids[0]));
    pushScope();
    std::vector<std::string> published;
    Type usize = types_.usize();
    Type intT = UnboundedIntType::get(&ctx_);
    auto set = overloadSet(name);
    const sema::FuncSig *lone =
        set.size() == 1 && !set[0]->isGeneric() ? set[0] : nullptr;
    size_t k = 1;
    for (size_t p = 0; p < ranges.size(); ++p) {
      // The spread's range, `lo .. hi`, where the collective takes one.
      if (ranges[p]) {
        Type bt = spread_->lo.getType();
        R lo = coerce(TV{spread_->lo, bt}, usize, n);
        R hi = lo ? coerce(TV{spread_->hi, bt}, usize, n) : R();
        if (!hi) {
          popScope();
          return fail(n, "a collective with a range runs in a spread over "
                         "usize positions, as in 'spread i in 0 .. len xs' "
                         "(ADR 0086)");
        }
        Type rt = types_.rangeType();
        Value rv =
            create<RecordOp>(l, rt, mlir::ValueRange{lo->value, hi->value});
        std::string tmp = "$range" + std::to_string(p);
        bind(tmp, rv, rt, false);
        call->add(syntax::makeNode(NodeKind::Name, n.loc, tmp));
        continue;
      }
      const Node &arg = *n.kids[k++];
      if (!llvm::is_contained(gathered, p)) {
        if (arg.kind == NodeKind::Name && spread_->written.count(arg.text))
          if (BindingPtr b = lookup(arg.text);
              b && spread_->outside.count(b.get()))
            published.push_back(arg.text);
        call->add(syntax::clone(arg));
        continue;
      }
      // The overloads' element types say what the argument is gathered
      // as: a lone one's, so that a u8 is gathered into its [u32; r], or
      // among several, the narrowest that holds the argument's type, of
      // its signedness first, as `sum` has a u32 and an i32 overload.
      Type elem;
      if (lone && p < lone->params.size())
        if (auto sl = mlir::dyn_cast<SliceType>(lone->params[p].type))
          elem = sl.getElementType();
      R x = genExpr(arg, elem);
      Type argType = x ? x->type : Type();
      if (x && !elem)
        if (auto xt = mlir::dyn_cast<IntType>(x->type)) {
          IntType best;
          auto lo = [](IntType t) { return t.getLo().sextOrTrunc(kWidth); };
          auto hi = [](IntType t) { return t.getHi().sextOrTrunc(kWidth); };
          auto width = [&](IntType t) {
            return (hi(t) - lo(t)).getActiveBits();
          };
          for (const sema::FuncSig *s : set) {
            if (s->isGeneric() || p >= s->params.size())
              continue;
            auto sl = mlir::dyn_cast<SliceType>(s->params[p].type);
            auto et =
                sl ? mlir::dyn_cast<IntType>(sl.getElementType()) : IntType();
            if (!et || lo(et).sgt(lo(xt)) || hi(et).slt(hi(xt)))
              continue;
            bool same = et.isSigned() == xt.isSigned();
            bool bestSame = best && best.isSigned() == xt.isSigned();
            if (!best || (same && !bestSame) ||
                (same == bestSame && width(et) < width(best)))
              best = et;
          }
          if (best)
            elem = best;
        }
      if (x && elem)
        x = coerce(*x, elem, arg);
      if (!x) {
        popScope();
        return x;
      }
      if (!mlir::isa<IntType>(x->type) && !isBool(x->type)) {
        popScope();
        return fail(arg, "a gathered argument is an integer or a bool for "
                         "now, found " +
                             typeName(x->type) + " (ADR 0086)");
      }
      Type st = SliceType::get(&ctx_, x->type);
      auto g = create<ForeignOp>(l, mlir::TypeRange{st},
                                 b_.getStringAttr("pia$par$gather"),
                                 mlir::ValueRange{x->value});
      g->setAttr("pia.gather", b_.getUnitAttr());
      Value xs = g.getResult(0);
      // How the argument binds: the array holds a cell per position of
      // the spread's range, and the iteration's own argument is at its
      // position, cell `i - lo`.
      Value len = create<FromIndexOp>(l, usize,
                                      create<LenOp>(l, b_.getIndexType(), xs));
      Value count = create<ExactSubOp>(
          l, intT, create<ExactConvertOp>(l, intT, spread_->hi),
          create<ExactConvertOp>(l, intT, spread_->lo));
      derivedAssume(
          l, create<ExactCmpOp>(l, b_.getI1Type(),
                                CmpPredicateAttr::get(&ctx_, CmpPredicate::eq),
                                create<ExactConvertOp>(l, intT, len), count));
      Value at =
          create<SubOp>(l, spread_->iv.getType(), spread_->iv, spread_->lo);
      Value own = create<LoadOp>(l, x->type, xs, toIndex(l, at));
      Value same = isBool(x->type)
                       ? create<mlir::arith::XOrIOp>(
                             l, create<mlir::arith::XOrIOp>(l, own, x->value),
                             boolConst(l, true))
                             .getResult()
                       : cmp(l, CmpPredicate::eq, own, x->value);
      derivedAssume(l, same);
      std::string tmp = "$gathered" + std::to_string(p);
      bind(tmp, xs, st, false);
      if (argType == x->type && sharedArgument(arg) &&
          !shareGathered(l, arg, tmp)) {
        popScope();
        return std::nullopt;
      }
      call->add(syntax::makeNode(NodeKind::Name, arg.loc, tmp));
    }
    if (unitCall)
      call->add(syntax::clone(*n.kids[1]));
    if (!spreadBarrier(l)) {
      popScope();
      return std::nullopt;
    }
    const Node &c = *keep(std::move(call));
    const Node *saved = inCollective_;
    inCollective_ = &c;
    R r = genApply(c, expected);
    inCollective_ = saved;
    popScope();
    if (r)
      spread_->halo.insert(published.begin(), published.end());
    return r;
  }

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

  bool holdsCollective(const Node &n, Protocol &p) {
    if (auto it = p.holds.find(&n); it != p.holds.end())
      return it->second;
    bool h = isCollective(n);
    for (const syntax::NodePtr &k : n.kids)
      if (k && holdsCollective(*k, p))
        h = true;
    p.holds[&n] = h;
    return h;
  }

  // Whether `n` is the same in every iteration: it reads only names bound
  // before the spread, uniform locals and collectives' results, and no
  // buffer the spread writes.
  bool uniformExpr(const Node &n, const SpreadScope &sc, const Protocol &p) {
    if (isCollective(n))
      return true;
    if (n.kind == NodeKind::Name) {
      if (n.text == sc.var)
        return false;
      if (auto it = p.locals.find(n.text); it != p.locals.end())
        return it->second.uniform;
      return !sc.written.count(n.text);
    }
    for (const syntax::NodePtr &k : n.kids)
      if (k && !uniformExpr(*k, sc, p))
        return false;
    return true;
  }

  bool checkProtocol(const Node &body, SpreadScope &sc) {
    Protocol p;
    if (!holdsCollective(body, p))
      return true;
    sc.collectives = true;
    if (const Node *t = findKind(body, NodeKind::Try))
      return fail(*t, "'?' could leave the spread in one iteration while "
                      "the others wait at a collective: handle the error "
                      "inside the iteration (ADR 0086)"),
             false;
    collectAssigned(body, p.assigned);
    return walkProtocol(body, sc, p, "");
  }

  // `why` is empty under uniform control flow, and otherwise names the
  // condition that is not.
  bool walkProtocol(const Node &n, SpreadScope &sc, Protocol &p,
                    const std::string &why) {
    auto all = [&](size_t from, const std::string &w) {
      for (size_t k = from; k < n.kids.size(); ++k)
        if (n.kids[k] && !walkProtocol(*n.kids[k], sc, p, w))
          return false;
      return true;
    };
    if (isCollective(n)) {
      const Node *f = n.kids[0].get();
      if (f->kind == NodeKind::Instantiate)
        f = f->kids[0].get();
      const std::string &name = f->text;
      if (!why.empty())
        return fail(n, "every iteration must reach this call of the "
                       "collective '" +
                           name +
                           "' in the same order, but it is reached "
                           "only when " +
                           why +
                           " holds, and that depends on the iteration "
                           "(ADR 0086)"),
               false;
      // The call runs once for every iteration, so what it does not
      // gather must be the same in each. A buffer outside the spread is
      // the same buffer, whatever its cells hold.
      std::vector<size_t> gathered = gatheredArgsOf(*collectiveSig(name));
      for (size_t k = 1; k < n.kids.size(); ++k) {
        const Node &arg = *n.kids[k];
        if (llvm::is_contained(gathered, k - 1))
          continue;
        bool buffer = arg.kind == NodeKind::Name && arg.text != sc.var &&
                      !p.locals.count(arg.text);
        if (!buffer && !uniformExpr(arg, sc, p))
          return fail(arg, "'" + name +
                               "' runs once for every iteration, so this "
                               "argument must be the same in each, and it "
                               "depends on the iteration; gather it with "
                               "@collective(...) to pass one per iteration "
                               "(ADR 0086)"),
                 false;
      }
      if (!all(1, why))
        return false;
      ++p.phase;
      return true;
    }
    switch (n.kind) {
    case NodeKind::Name: {
      auto it = p.locals.find(n.text);
      if (it != p.locals.end() && !it->second.uniform &&
          it->second.phase != p.phase)
        return fail(n, "'" + n.text +
                           "' is computed by each iteration on one side of "
                           "a collective and used on the other: the code "
                           "between collectives runs as its own parallel "
                           "loop, so keep the value in a cell the iteration "
                           "owns, or compute it again (ADR 0086)"),
               false;
      return true;
    }
    case NodeKind::Assert:
    case NodeKind::Assume:
    case NodeKind::Quantifier:
      return true; // spec only: erased before the body is split
    case NodeKind::Lambda:
    case NodeKind::Match:
    case NodeKind::Handle:
      if (holdsCollective(n, p))
        return fail(n,
                    "a collective inside a " +
                        std::string(n.kind == NodeKind::Lambda  ? "lambda"
                                    : n.kind == NodeKind::Match ? "match"
                                                                : "handler") +
                        " is not supported yet: put it in the spread "
                        "body under if, for or while (ADR 0086)"),
               false;
      return all(0, why);
    case NodeKind::If: {
      const Node &c = *n.kids[0];
      if (!walkProtocol(c, sc, p, why))
        return false;
      bool has = holdsCollective(n, p);
      if (has && holdsCollective(c, p))
        return fail(c, "an if condition cannot hold a collective yet: bind "
                       "its result first (ADR 0086)"),
               false;
      std::string inner = why;
      if (has && inner.empty() && !uniformExpr(c, sc, p))
        inner = "the condition at " + where(c);
      if (has) {
        sc.compounds.insert(&n);
        ++p.phase;
      }
      if (!all(1, inner))
        return false;
      if (has)
        ++p.phase;
      return true;
    }
    case NodeKind::For: {
      const Node &pattern = *n.kids[0];
      const Node &range = *n.kids[1];
      const Node &stepNode = *n.kids[2];
      const Node &body = *n.kids[4];
      if (!walkProtocol(range, sc, p, why) ||
          !walkProtocol(stepNode, sc, p, why))
        return false;
      bool has = holdsCollective(body, p);
      if (has && (holdsCollective(range, p) || holdsCollective(stepNode, p)))
        return fail(range, "a for range cannot hold a collective yet: bind "
                           "its result first (ADR 0086)"),
               false;
      bool uni = uniformExpr(range, sc, p) && uniformExpr(stepNode, sc, p);
      std::string inner = why;
      if (has && inner.empty() && !uni)
        inner = "the range at " + where(range);
      if (has) {
        sc.compounds.insert(&n);
        ++p.phase;
      }
      if (pattern.kind == NodeKind::PVar)
        p.locals[pattern.text] = {uni, p.phase};
      if (!walkProtocol(body, sc, p, inner))
        return false;
      if (has)
        ++p.phase;
      return true;
    }
    case NodeKind::While:
      // Its condition would have to be uniform and change, and in v0 only
      // a collective's result is uniform and nothing can assign one.
      if (holdsCollective(n, p))
        return fail(n, "a while loop cannot hold a collective yet: use a "
                       "for loop over a uniform range (ADR 0086)"),
               false;
      return all(0, why);
    case NodeKind::LetIn: {
      const Node &value = *n.kids[3];
      if (holdsCollective(value, p) && !isCollective(value))
        return fail(value, "only a collective's call itself can be bound "
                           "here: code that holds a collective cannot "
                           "compute a value yet (ADR 0086)"),
               false;
      if (!walkProtocol(value, sc, p, why))
        return false;
      bool uni = uniformExpr(value, sc, p) && !p.assigned.count(n.text);
      p.locals[n.text] = {uni, p.phase};
      return walkProtocol(*n.kids[4], sc, p, why);
    }
    default:
      return all(0, why);
    }
  }

  // The function `name` of gpuPrelude_: its LetItem.
  const Node *gpuFunction(const std::string &name) {
    if (!gpuPrelude_)
      return nullptr;
    for (const syntax::NodePtr &k : gpuPrelude_->kids)
      if (k && k->kind == NodeKind::LetItem && k->text == name)
        return k.get();
    return nullptr;
  }

  // After a spread placed on the GPU: its run's status, which codegen
  // supplies (ADR 0068, step 3), bound to `__pia_gpu_s` in the current
  // scope. To the verifier the status is any i32, so either result may
  // come back. Returns whether it is 0, the run succeeded.
  Value gpuStatus(const Node &n) {
    const Node *ok = gpuFunction("__pia_gpu_ok");
    const Node *param = ok ? findKind(*ok, NodeKind::Annot) : nullptr;
    Type i32 = param ? types_.resolveAnnot(*param) : Type();
    if (!i32) {
      fail(n, "internal error: no gpu_error prelude");
      return Value();
    }
    auto status = create<ForeignOp>(loc(n), mlir::TypeRange{i32},
                                    b_.getStringAttr("pia$gpu$status"),
                                    mlir::ValueRange{});
    status->setAttr("pia.gpu_status", b_.getUnitAttr());
    bind("__pia_gpu_s", status.getResult(0), i32, false);
    R r = gpuItem(n, "__pia_gpu_ok", false);
    return r ? r->value : Value();
  }

  // The body of gpuPrelude_'s function `name`, over `__pia_gpu_s`: the
  // spread's value (`result unit gpu_error`) or whether it succeeded.
  R gpuItem(const Node &n, const std::string &name, bool isResult) {
    const Node *item = gpuFunction(name);
    const Node *ret = item ? findKind(*item, NodeKind::RetAnnot) : nullptr;
    if (!item || !ret || ret->kids.empty())
      return fail(n, "internal error: no gpu_error prelude");
    Type t = types_.resolveAnnot(*ret->kids[0]);
    if (!t)
      return fail(n, isResult ? "a spread on the GPU needs the type "
                                "gpu_error, which this program defines "
                                "differently"
                              : "internal error: no bool");
    return genExpr(*item->kids.back(), t);
  }

  R genWhile(const Node &n) {
    Location l = loc(n);
    const Node &cond = *n.kids[0];
    const Node &annots = *n.kids[1];
    const Node &body = *n.kids[2];
    std::vector<BindingPtr> vars = carried({&cond, &annots, &body});
    llvm::SmallVector<Type> types;
    for (const BindingPtr &b : vars) types.push_back(b->type);
    bool ok = true;
    auto whileOp = create<mlir::scf::WhileOp>(
        l, types, values(vars),
        [&](OpBuilder &ob, Location, mlir::ValueRange args) {
          OpBuilder::InsertionGuard guard(b_);
          b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
          pushScope();
          setValues(vars, args);
          R c;
          if (genLoopAnnots(annots)) c = genExpr(cond, boolType());
          if (c && !isBool(c->type)) {
            fail(cond, "a 'while' condition must be a bool, found " +
                           typeName(c->type));
            c = std::nullopt;
          }
          if (c)
            create<mlir::scf::ConditionOp>(l, c->value, values(vars));
          else
            ok = false;
          popScope();
        },
        [&](OpBuilder &ob, Location, mlir::ValueRange args) {
          if (!ok) return;
          OpBuilder::InsertionGuard guard(b_);
          b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
          pushScope();
          setValues(vars, args);
          countIteration(l);
          LoopScope inLoop(frames_);
          Deeper deeper(loopDepth_);
          R r = genExpr(body, Type());
          if (r && !checkLoopMoves()) r = std::nullopt;
          if (r && !mustUse(*r, body)) r = std::nullopt;
          if (r)
            create<mlir::scf::YieldOp>(l, values(vars));
          else
            ok = false;
          popScope();
        });
    if (!ok) return std::nullopt;
    setValues(vars, whileOp.getResults());
    return unit();
  }

  // --- `?` and `handle` (ADR 0028) -----------------------------------

  // The scopes a `?` can leave (ADR 0028): the function body, and each
  // `handle` inside it. A deque, so a frame stays put while inner ones come
  // and go.
  struct Frame {
    const Node *handle = nullptr;  // null for the function body
    Type result;                   // the function's result type, if written
    std::string function;
    // The nodes whose value is the scope's value: a `?` there can end the
    // scope, since nothing after it in the scope still needs a value.
    std::set<const Node *> tails;
    unsigned loops = 0;            // loops open inside the scope
    unsigned sites = 0;            // the `?`s that reach the handler
    std::set<const Node *> armsUsed;
    std::set<std::string> binds;   // the names the handled scope binds
    // The `defer`s registered so far in the scope, outermost first: a `?`
    // that leaves the scope runs them, innermost first, before its error
    // reaches the handler or the caller.
    std::vector<const Node *> defers;
  };

  // Each `with_arena n (let (a) => body)` in `n` becomes
  // `let a : mutable arena = { mem = #region n; used = 0 } in body`, a `let`
  // marked "arena": `#region n` is n fresh bytes, and the `let`'s end is
  // where they are freed, so nothing borrowed from `a` may outlive it.
  // A malformed one is left for genApply to report.
  static void desugarArenas(syntax::NodePtr &n) {
    for (syntax::NodePtr &k : n->kids) desugarArenas(k);
    if (n->kind != NodeKind::Apply || n->kids.size() != 3) return;
    const Node &f = *n->kids[0];
    const Node &lam = *n->kids[2];
    if (f.kind != NodeKind::Name || f.text != "with_arena" ||
        !f.flags.empty() || n->kids[1]->kind != NodeKind::IntLit ||
        lam.kind != NodeKind::Lambda || lam.kids.size() != 2 ||
        lam.kids[0]->kind != NodeKind::LParam ||
        lam.kids[0]->kids.empty() ||
        lam.kids[0]->kids[0]->kind != NodeKind::PVar ||
        (lam.kids[0]->kids.size() > 1 &&
         lam.kids[0]->kids[1]->kind != NodeKind::None))
      return;
    using syntax::makeNode;
    syntax::SourceLoc at = n->loc;
    auto let = makeNode(NodeKind::LetIn, lam.kids[0]->loc,
                        lam.kids[0]->kids[0]->text);
    let->flags = "arena";
    let->add(makeNode(NodeKind::Params, at));
    Node *ret = let->add(makeNode(NodeKind::RetAnnot, at));
    Node *annot = ret->add(makeNode(NodeKind::Annot, at));
    annot->add(makeNode(NodeKind::Modifiers, at, "mutable"));
    annot->add(makeNode(NodeKind::TypeName, at, "arena"));
    annot->add(makeNode(NodeKind::None, at));
    ret->add(makeNode(NodeKind::Attrs, at));
    let->add(makeNode(NodeKind::Contracts, at));
    Node *rec = let->add(makeNode(NodeKind::RecordLit, at));
    Node *mem = rec->add(makeNode(NodeKind::FieldInit, at, "mem"));
    Node *region = mem->add(makeNode(NodeKind::Apply, at));
    region->flags = "region";
    region->add(makeNode(NodeKind::Name, at, "#region"));
    region->add(std::move(n->kids[1]));
    Node *used = rec->add(makeNode(NodeKind::FieldInit, at, "used"));
    used->add(makeNode(NodeKind::IntLit, at, "0"));
    let->add(std::move(n->kids[2]->kids[1]));
    n = std::move(let);
  }

  // Whether every `old` in a cost bound reads no buffer's element: a
  // caller reads the bound after the call, where a buffer written in
  // place has only its new elements.
  // Whether the ops made just before `call`, after `prev` (or from the
  // block's start), use only values that exist before the call.
  static bool madeBeforeCall(mlir::Operation *prev, mlir::Operation *call) {
    mlir::Block *block = call->getBlock();
    mlir::Operation *op = prev ? prev->getNextNode() : &block->front();
    bool ok = true;
    for (; op && op != call; op = op->getNextNode())
      op->walk([&](mlir::Operation *inner) {
        for (Value v : inner->getOperands()) {
          mlir::Operation *def = v.getDefiningOp();
          if (def && def->getBlock() == block && !def->isBeforeInBlock(call))
            ok = false;
        }
      });
    return ok;
  }

  // Whether `name` is written in `root` other than inside an `old`.
  static bool mentionsOutsideOld(const Node &root, llvm::StringRef name) {
    if (root.kind == NodeKind::Apply && !root.kids.empty() &&
        root.kids[0]->kind == NodeKind::Name && root.kids[0]->text == "old")
      return false;
    if (root.kind == NodeKind::Name && root.text == name)
      return true;
    for (const syntax::NodePtr &k : root.kids)
      if (k && mentionsOutsideOld(*k, name))
        return true;
    return false;
  }

  static bool oldReadsNoBuffer(const Node &root) {
    return !syntax::containsNode(root, [&](const Node &n) {
      return n.kind == NodeKind::Apply && !n.kids.empty() &&
             n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == "old" &&
             n.kids.size() > 1 &&
             syntax::containsNode(*n.kids[1], [](const Node &m) {
               return m.kind == NodeKind::Index;
             });
    });
  }

  static bool mentions(const Node &root, llvm::StringRef name) {
    return syntax::containsNode(root, [&](const Node &n) {
      return n.kind == NodeKind::Name && n.text == name;
    });
  }

  // Whether a type named `name` is written somewhere in `n`.
  static bool namesType(const Node &root, llvm::StringRef name) {
    return syntax::containsNode(root, [&](const Node &n) {
      return n.kind == NodeKind::TypeName && n.text == name;
    });
  }

  // The arities of the tuples `program` writes: tuple types, values and
  // patterns (ADR 0112).
  static std::set<size_t> tupleArities(const Node &program) {
    std::set<size_t> arities;
    syntax::containsNode(program, [&](const Node &n) {
      if (n.kind == NodeKind::TypeName &&
          llvm::StringRef(n.text).starts_with("__pia_tuple")) {
        size_t a = 0;
        if (!llvm::StringRef(n.text).drop_front(11).getAsInteger(10, a))
          arities.insert(a);
      } else if ((n.kind == NodeKind::RecordLit ||
                  n.kind == NodeKind::PRecord) &&
                 n.flags == "tuple") {
        arities.insert(n.kids.size());
      }
      return false;
    });
    return arities;
  }

  static bool definesItem(const Node &program, llvm::StringRef name) {
    for (const syntax::NodePtr &k : program.kids)
      if (k->kind == NodeKind::LetItem && k->text == name) return true;
    return false;
  }

  // Whether some spread in the program has `@place(gpu)`.
  static bool placesOnGpu(const Node &root) {
    return firstNode(root, [](const Node &n) {
      return n.kind == NodeKind::Attribute && n.text == "place";
    });
  }
  // The nodes of gpuPrelude_'s one function: its parameter's type, its
  // result's type and its body.
  static const Node *findKind(const Node &root, NodeKind kind) {
    return firstNode(root, [&](const Node &n) { return n.kind == kind; });
  }
  static bool definesResult(const Node &root) {
    return syntax::containsNode(root, [](const Node &n) {
      return (n.kind == NodeKind::LetItem && n.text == "result") ||
             (n.kind == NodeKind::Ctor && (n.text == "Ok" || n.text == "Err"));
    });
  }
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
      if (!frames.empty()) ++frames.back().loops;
    }
    ~LoopScope() {
      if (!frames.empty()) --frames.back().loops;
    }
  };

  // Marks `n` and the nodes whose value is its value as tails of the
  // innermost scope.
  void addTails(const Node &root) {
    // Its own stack: a body can be thousands of `let`s long (#642).
    std::vector<const Node *> todo{&root};
    while (!todo.empty()) {
      const Node &n = *todo.back();
      todo.pop_back();
      frames_.back().tails.insert(&n);
      switch (n.kind) {
      case NodeKind::LetIn:
        todo.push_back(n.kids[4].get());
        break;
      case NodeKind::Sequence:
        todo.push_back(n.kids[1].get());
        break;
      case NodeKind::If:
        todo.push_back(n.kids[1].get());
        if (n.kids.size() > 2 && n.kids[2]->kind != NodeKind::None)
          todo.push_back(n.kids[2].get());
        break;
      case NodeKind::Match:
        for (size_t i = 1; i < n.kids.size(); ++i)
          todo.push_back(n.kids[i]->kids[1].get());
        break;
      default:
        break;
      }
    }
  }

  // The first `?` that `n` always evaluates before its tails, in
  // evaluation order, or null.
  static const Node *hoistable(const Node &root) {
    // A search in evaluation order with its own stack (#642). A `Try` entry
    // marked done is one whose operand held nothing to hoist, so it is the
    // answer itself.
    std::vector<std::pair<const Node *, bool>> todo{{&root, false}};
    while (!todo.empty()) {
      auto [np, tryDone] = todo.back();
      todo.pop_back();
      const Node &n = *np;
      if (tryDone)
        return &n;
      auto push = [&](const Node &k) { todo.push_back({&k, false}); };
      switch (n.kind) {
      case NodeKind::Try:
        todo.push_back({&n, true});
        push(*n.kids[0]);
        continue;
      case NodeKind::LetIn:
        if (n.kids[0]->kids.empty())
          push(*n.kids[3]);
        continue;
      case NodeKind::Sequence:
      case NodeKind::If:
      case NodeKind::Match:
        push(*n.kids[0]);
        continue;
      case NodeKind::For:
        push(*n.kids[2]);
        push(*n.kids[1]);
        continue;
      case NodeKind::Binary:
        if (n.text == "&&" || n.text == "||" || n.text == "==>") {
          push(*n.kids[0]);
          continue;
        }
        break;
      case NodeKind::While:
      case NodeKind::Handle:
      case NodeKind::Defer: // cleanup runs later, and cannot fail
      case NodeKind::Lambda:
      case NodeKind::Quantifier:
      case NodeKind::Assert:
      case NodeKind::Assume:
        continue;
      default:
        break;
      }
      for (auto k = n.kids.rbegin(); k != n.kids.rend(); ++k)
        push(**k);
    }
    return nullptr;
  }

  static bool hasTry(const Node &root) {
    return syntax::containsNode(
        root, [](const Node &n) { return n.kind == NodeKind::Try; });
  }

  // A copy of `n` with `target` replaced by `replacement`.
  static syntax::NodePtr cloneWith(const Node &n, const Node *target,
                                   syntax::NodePtr &replacement) {
    if (&n == target) return std::move(replacement);
    auto c = std::make_unique<Node>();
    c->kind = n.kind;
    c->text = n.text;
    c->flags = n.flags;
    c->loc = n.loc;
    for (const syntax::NodePtr &k : n.kids)
      c->kids.push_back(cloneWith(*k, target, replacement));
    for (const syntax::NodePtr &k : n.comments)
      c->comments.push_back(syntax::clone(*k));
    return c;
  }

  static const Node &corePattern(const Node &p) {
    return p.kind == NodeKind::PAs ? *p.kids[0] : p;
  }

  bool isResultType(Type t) const {
    const sema::Instance *i = t ? types_.instanceOf(t) : nullptr;
    return i && i->generic == "result" && i->args.size() == 2;
  }

  // A result may not be dropped unexamined (ADR 0028).
  bool mustUse(const TV &v, const Node &at) {
    if (!isResultType(v.type)) return true;
    fail(at, "this result is never used; pass its error on with '?', or "
             "'match' it");
    return false;
  }

  std::string tryMisplaced() const {
    if (!frames_.empty() && frames_.back().loops)
      return "a '?' in a loop body needs a 'handle' on that body for now, "
             "as in 'do step i? handle | e -> () done': its error cannot "
             "leave the loop yet";
    return "this '?' cannot end its scope from here: the scope still needs "
           "a value from the branch, arm or expression it is in; bind it "
           "with 'let' first, or give that part its own 'handle'";
  }

  static std::string where(const Node &n) {
    return std::to_string(n.loc.line) + ":" + std::to_string(n.loc.column);
  }

  // The names that `n` binds: what a handler's arms may not use unless it
  // is bound where the error is raised.
  void collectBinds(const Node &root, std::set<std::string> &out) const {
    syntax::preorder(root, [&](const Node &n) {
      if ((n.kind == NodeKind::LetIn || n.kind == NodeKind::PAs ||
           (n.kind == NodeKind::PVar && !types_.isCtorName(n.text))) &&
          n.text != "_")
        out.insert(n.text);
      return true;
    });
  }

  // A name in `n` that the handled scope binds but that is not bound here,
  // where the error is raised. `own` holds the names the arm binds itself.
  const Node *unboundHere(const Node &root, const Frame &f,
                          const std::set<std::string> &own) {
    return firstNode(root, [&](const Node &n) {
      return n.kind == NodeKind::Name && f.binds.count(n.text) &&
             !own.count(n.text) && !lookup(n.text);
    });
  }

  // The arms of `f`'s handler that take the errors of the `?` at `t`, in
  // order, ending at the first catch-all.
  std::optional<std::vector<const Node *>> armsFor(const Node &t, Type err,
                                                   Frame &f) {
    const Node &h = *f.handle;
    std::vector<const sema::Ctor *> ctors = types_.ctorsOf(err);
    std::vector<const Node *> take;
    std::set<std::string> covered;
    bool all = false;
    for (size_t i = 1; i < h.kids.size() && covered.size() < ctors.size();
         ++i) {
      const Node &arm = *h.kids[i];
      const Node &pat = corePattern(*arm.kids[0]);
      if (pat.kind == NodeKind::PVar && !types_.isCtorName(pat.text)) {
        take.push_back(&arm);
        all = true;
        break;
      }
      if ((pat.kind == NodeKind::PVar || pat.kind == NodeKind::PCtor) &&
          types_.ctorIn(pat.text, err)) {
        take.push_back(&arm);
        covered.insert(pat.text);
      }
    }
    if (!all && covered.size() < ctors.size()) {
      std::string missing;
      for (const sema::Ctor *c : ctors)
        if (!covered.count(c->name))
          missing += (missing.empty() ? "" : ", ") + c->name;
      fail(t, "this '?' can raise " + missing + ", which no arm of the "
              "handler at " + where(h) + " takes; add an arm for each, or "
              "a catch-all '| e -> ...'");
      return std::nullopt;
    }
    for (const Node *arm : take) {
      std::set<std::string> own;
      collectBinds(*arm, own);
      if (const Node *late = unboundHere(*arm->kids[1], f, own)) {
        fail(*late, "this arm is reached from the '?' at " + where(t) +
                        ", where '" + late->text + "' is not bound yet; an "
                        "arm may use only what is bound at every '?' that "
                        "reaches it (ADR 0028)");
        return std::nullopt;
      }
      f.armsUsed.insert(arm);
    }
    return take;
  }

  // `n`, a tail of the innermost scope, with `t` the first `?` it
  // evaluates.
  R genTry(const Node &n, const Node &t, Type expected) {
    R r = genExpr(*t.kids[0], Type());
    if (!r) return r;
    if (!isResultType(r->type))
      return fail(t, "'?' passes on the error of a result, but this is " +
                         typeName(r->type));
    const sema::Instance *inst = types_.instanceOf(r->type);
    Type ok = inst->args[0], err = inst->args[1];
    if (!types_.isVariant(err))
      return fail(t, "'?' needs an error type that is a variant, so a "
                     "handler can match it; this result's errors are " +
                         typeName(err));
    Frame &f = frames_.back();
    ++f.sites;
    std::string hidden = "#try" + std::to_string(tryCounter_++);
    tryNodes_[hidden] = &t;
    syntax::SourceLoc at = t.loc;
    auto name = [&](const std::string &text, const char *flags) {
      auto x = syntax::makeNode(NodeKind::Name, at, text);
      x->flags = flags;
      return x;
    };
    auto builtin = [&](const char *which, const char *ctor) {
      auto a = syntax::makeNode(NodeKind::Apply, at);
      a->add(name(which, "prelude"));
      a->add(name(hidden, ""));
      a->add(name(ctor, ""));
      return a;
    };

    syntax::NodePtr onErr;
    if (!f.handle) {
      Type fr = f.result;
      if (!fr)
        return fail(t, "'?' passes the error on to the caller, so '" +
                           f.function + "' needs its return type written, "
                           "as in ': result u8 " + typeName(err) + "'");
      if (!isResultType(fr))
        return fail(t, "'?' passes the error on to the caller, but '" +
                           f.function + "' returns " + typeName(fr) +
                           "; return a result, or give the scope a 'handle'");
      Type ferr = types_.instanceOf(fr)->args[1];
      if (ferr != err && !inErrorSet(err, ferr))
        return fail(t, "this '?' passes on errors of type " +
                           typeName(err) + ", but '" + f.function +
                           "' returns errors of type " + typeName(ferr) +
                           "; add them to its error set, as in '" +
                           typeName(ferr) + " | " + typeName(err) +
                           "', or give the scope a 'handle' that converts "
                           "them");
      onErr = syntax::makeNode(NodeKind::Apply, at);
      onErr->add(name("Err", ""));
      onErr->add(builtin("#payload", "Err"));
    } else {
      auto arms = armsFor(t, err, f);
      if (!arms) return std::nullopt;
      onErr = syntax::makeNode(NodeKind::Match, at);
      onErr->add(builtin("#payload", "Err"));
      for (const Node *arm : *arms) onErr->add(syntax::clone(*arm));
    }

    // Cleanup runs first, innermost first, on the way out (ADR 0028). The
    // error is the `?`'s own immutable payload, read after the cleanup, so
    // no cleanup can change or replace it.
    for (const Node *d : f.defers) {
      auto seq = syntax::makeNode(NodeKind::Sequence, at);
      seq->add(syntax::clone(*d));
      seq->add(std::move(onErr));
      onErr = std::move(seq);
    }

    syntax::NodePtr okValue = isUnit(ok)
                                  ? syntax::makeNode(NodeKind::Unit, at)
                                  : builtin("#payload", "Ok");
    auto ifNode = syntax::makeNode(NodeKind::If, at);
    ifNode->add(builtin("#is", "Ok"));
    ifNode->add(cloneWith(n, &t, okValue));
    ifNode->add(std::move(onErr));
    const Node &chain = *ifNode;
    matchTrees_.push_back(std::move(ifNode));  // diagnostics may point into it
    // What follows the `?` is still a tail: it may raise again.
    addTails(*chain.kids[1]);
    pushScope();
    {
      BindingPtr h = bind(hidden, r->value, r->type, false);
      h->lenders = lendersOf(*t.kids[0]);
      h->writable = writable(*t.kids[0]);
    }
    R out = genExpr(chain, expected);
    popScope();
    passLenders(n, chain);
    return out;
  }

  // `defer d; rest`: `d` runs at every exit from `rest` (ADR 0028). Each
  // normal exit, the nodes whose value is `rest`'s value, gets a copy of
  // `d` after it, and each `?` that leaves the scope runs it before its
  // error goes on, so every exit's cleanup is ordinary code there, which
  // the verifier walks like the rest.
  R genDefer(const Node &n, Type expected) {
    const Node &d = *n.kids[0]->kids[0];
    if (const Node *t = firstTry(d))
      return fail(*t, "cleanup cannot fail, so a 'defer' cannot pass an "
                      "error on with '?'; 'match' the result there");
    syntax::NodePtr rest = withCleanup(*n.kids[1], d);
    const Node &r = *rest;
    matchTrees_.push_back(std::move(rest));  // diagnostics may point into it
    if (frames_.empty()) {
      R out = genExpr(r, expected);
      passLenders(n, r);
      return out;
    }
    if (frames_.back().tails.count(&n)) addTails(r);
    frames_.back().defers.push_back(&d);
    R out = genExpr(r, expected);
    frames_.back().defers.pop_back();
    passLenders(n, r);
    return out;
  }

  static const Node *firstTry(const Node &root) {
    return firstNode(root,
                     [](const Node &n) { return n.kind == NodeKind::Try; });
  }

  // A copy of `n` with `d` run after each node whose value is `n`'s value.
  // An inner `defer`'s cleanup goes inside an outer one's, so they run in
  // reverse order of registration.
  static syntax::NodePtr withCleanup(const Node &n, const Node &d) {
    auto copy = [&](std::initializer_list<size_t> exits) {
      auto c = std::make_unique<Node>();
      c->kind = n.kind;
      c->text = n.text;
      c->flags = n.flags;
      c->loc = n.loc;
      for (size_t i = 0; i < n.kids.size(); ++i) {
        bool exit = false;
        for (size_t e : exits) exit |= e == i;
        c->kids.push_back(exit ? withCleanup(*n.kids[i], d)
                               : syntax::clone(*n.kids[i]));
      }
      for (const syntax::NodePtr &k : n.comments)
        c->comments.push_back(syntax::clone(*k));
      return c;
    };
    switch (n.kind) {
      case NodeKind::LetIn:
        return copy({4});
      case NodeKind::Sequence:
      case NodeKind::Arm:
        return copy({1});
      case NodeKind::Cleanup:
        return copy({0});
      case NodeKind::If:
        if (n.kids.size() > 2 && n.kids[2]->kind != NodeKind::None)
          return copy({1, 2});
        break;
      case NodeKind::Match: {
        auto c = copy({});
        for (size_t i = 1; i < n.kids.size(); ++i)
          c->kids[i] = withCleanup(*n.kids[i], d);
        return c;
      }
      default:
        break;
    }
    auto c = syntax::makeNode(NodeKind::Cleanup, n.loc);
    c->add(syntax::clone(n));
    c->add(syntax::clone(d));
    return c;
  }

  // An exit from a `defer`'s scope: its value, then the cleanup.
  R genCleanup(const Node &n, Type expected) {
    R v = genExpr(*n.kids[0], expected);
    if (!v) return v;
    for (size_t i = 1; i < n.kids.size(); ++i) {
      R c = genExpr(*n.kids[i], Type());
      if (!c) return c;
      if (!isUnit(c->type))
        return fail(*n.kids[i],
                    "a 'defer' runs only for its effect, so its expression "
                    "must have type unit, but this has type " +
                        typeName(c->type));
    }
    return v;
  }

  // `body handle | p -> e ...`: the body with its `?`s handled here.
  R genHandle(const Node &n, Type expected) {
    if (frames_.empty())
      return fail(n, "'handle' is only supported in a function body for now");
    for (size_t i = 1; i < n.kids.size(); ++i)
      if (hasTry(*n.kids[i]->kids[1]))
        return fail(*n.kids[i]->kids[1],
                    "a '?' inside a handler arm is not supported yet; "
                    "'match' the result there instead");
    Frame f;
    f.handle = &n;
    f.result = frames_.back().result;
    f.function = frames_.back().function;
    collectBinds(*n.kids[0], f.binds);
    frames_.push_back(std::move(f));
    addTails(*n.kids[0]);
    R r = genExpr(*n.kids[0], expected);
    Frame done = std::move(frames_.back());
    frames_.pop_back();
    if (!r) return r;
    if (!done.sites)
      return fail(n, "nothing in this scope passes an error on with '?', so "
                     "its handler is never used");
    for (size_t i = 1; i < n.kids.size(); ++i) {
      const Node &arm = *n.kids[i];
      if (done.armsUsed.count(&arm)) continue;
      const Node &pat = corePattern(*arm.kids[0]);
      if (pat.kind == NodeKind::PVar && !types_.isCtorName(pat.text))
        return fail(pat, "this arm is never reached: earlier arms take every "
                         "error the '?'s in its scope can raise");
      return fail(pat, "this arm is never reached: no '?' in its scope can "
                       "raise '" + pat.text + "' before an earlier arm "
                       "takes it");
    }
    return r;
  }

  // A `let` of a function type: the reference is a proxy for the function
  // (ADR 0071, section 1), so the body calls the function itself, through
  // the arrow's contract when it has one.
  R genReferenceLet(const Node &n, Type expected) {
    const Node &annot = *n.kids[1]->kids[0];
    const Node &value = *n.kids[3];
    const std::string &mods = annot.kids[0]->text;
    if (mods == "mutable")
      return genMutableReferenceLet(n, expected);
    if (!mods.empty())
      return fail(annot, "a function reference takes no modifiers");
    if (contract_ || ghost_)
      return fail(n, "a function reference is code, not part of a contract");
    if (!checkFresh(n.text, n.loc))
      return std::nullopt;
    Arrow arrow = arrowOf(*annot.kids[1]);
    std::optional<std::string> symbol;
    if (value.kind == NodeKind::Name && !lookup(value.text) &&
        !overloadSet(value.text).empty()) {
      symbol = functionArgument(value, arrow, "'" + n.text + "'",
                                /*reference=*/true);
    } else if (value.kind == NodeKind::Name && lookup(value.text)) {
      return fail(value, "'" + value.text +
                             "' is a local; a function "
                             "reference names a top-level function (ADR 0071)");
    } else {
      return fail(value, "a function reference is made from a top-level "
                         "function's name, as in 'let " +
                             n.text + " : u8 -> u8 = succ' (ADR 0071)");
    }
    if (!symbol)
      return std::nullopt;
    NodePtr body = syntax::clone(*n.kids[4]);
    std::map<std::string, std::string> rename{{n.text, *symbol}};
    if (body->kind == NodeKind::Name && body->text == n.text)
      body->text = *symbol;
    renameNames(*body, rename, nullptr);
    return genExpr(*keep(std::move(body)), expected);
  }

  // The function type a reference to `arrow` holds at run time, or null
  // with an error when its parameters or result are not yet ones a
  // reference can carry.
  mlir::FunctionType referenceType(const Arrow &arrow, const Node &at) {
    llvm::SmallVector<Type> inputs, results;
    auto scalar = [&](Type t) {
      return t && (mlir::isa<IntType>(t) || isBool(t) || isFloat(t));
    };
    for (const Node *d : arrow.domains) {
      if (!d->kids[0]->text.empty()) {
        fail(*d, "a parameter of a stored function reference takes no "
                 "modifiers yet (ADR 0071)");
        return {};
      }
      Type t = types_.resolve(*d->kids[1]);
      // A fixed array travels as its first element's address, as C passes
      // `const T *`, and a slice as that address and its length.
      auto array = mlir::dyn_cast_or_null<ArrayType>(t);
      auto slice = mlir::dyn_cast_or_null<SliceType>(t);
      if (!scalar(t) && !(array && scalar(array.getElementType())) &&
          !(slice && scalar(slice.getElementType()))) {
        fail(*d, "a stored function reference takes integers, bools, "
                 "floats, and fixed arrays and slices of them, for now "
                 "(ADR 0071)");
        return {};
      }
      inputs.push_back(t);
    }
    Type r = types_.resolve(*arrow.result);
    if (!scalar(r) && !(r && isUnit(r))) {
      fail(*arrow.result, "a stored function reference returns an integer, "
                          "a bool, a float or unit for now (ADR 0071)");
      return {};
    }
    if (!isUnit(r))
      results.push_back(r);
    return b_.getFunctionType(inputs, results);
  }

  // The function every call through a mutable reference to `arrow` goes
  // to: its first parameter is the reference, its contract is the arrow's,
  // and its body calls the reference. Every function the reference can
  // hold was checked against the arrow where it was bound, so the
  // verifier takes the contract as given and callers see only it.
  std::optional<std::string> referenceProxy(const std::string &name,
                                            const Arrow &arrow,
                                            mlir::FunctionType ft,
                                            const Node &at_) {
    std::string symbol = name + "@" + placeOf(at_);
    if (sigs_.count(symbol))
      return symbol;
    syntax::SourceLoc at = at_.loc;
    auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
    Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
    auto call = syntax::makeNode(NodeKind::Apply, at);
    const std::string self = "pia$reference";
    call->add(syntax::makeNode(NodeKind::Name, at, self));
    // The reference's own parameter is typed below: no type written in Pia
    // names a function's address.
    Node *first = params->add(syntax::makeNode(NodeKind::Param, at, self));
    first->add(annotOf(*syntax::makeNode(NodeKind::TypeName, at, "bool"), at));
    for (size_t i = 0; i < arrow.domains.size(); ++i) {
      const Node &d = *arrow.domains[i];
      std::string pname = d.text.empty() ? "pia$a" + std::to_string(i) : d.text;
      Node *p = params->add(syntax::makeNode(NodeKind::Param, at, pname));
      auto a = syntax::makeNode(NodeKind::Annot, at);
      for (const NodePtr &k : d.kids)
        a->add(syntax::clone(*k));
      p->add(std::move(a));
      call->add(syntax::makeNode(NodeKind::Name, at, pname));
    }
    item->add(retAnnotNode(annotOf(*arrow.result, at), at));
    Node *cs = item->add(syntax::makeNode(NodeKind::Contracts, at));
    arrowContracts(arrow, NodeKind::Requires, {}, *cs);
    arrowContracts(arrow, NodeKind::Ensures, {}, *cs, at);
    item->add(std::move(call));
    sema::FuncSig sig;
    sig.name = symbol;
    sig.item = item.get();
    synthesized_.push_back(std::move(item));
    if (!sema::resolveSignature(sig, types_, diags_))
      return std::nullopt;
    sig.params[0].type = ft;
    sigs_.emplace(symbol, std::move(sig));
    overloads_[symbol].push_back(symbol);
    pendingInstances_.push_back(symbol);
    proxies_.insert(symbol);
    return symbol;
  }

  // The reference a mutable function reference is bound or rebound to:
  // the address of `value`, a top-level function checked against `arrow`.
  R referenceValue(const Node &value, const Arrow &arrow, mlir::FunctionType ft,
                   const std::string &what) {
    if (value.kind != NodeKind::Name || !value.flags.empty() ||
        overloadSet(value.text).empty() || lookup(value.text)) {
      if (value.kind == NodeKind::Name && lookup(value.text))
        return fail(value, "'" + value.text +
                               "' is a local; a mutable "
                               "function reference is bound to a top-level "
                               "function by its name (ADR 0071)");
      return fail(value, "a function reference is made from a top-level "
                         "function's name, as in 'let h : mutable (u8 -> "
                         "u8) = succ' (ADR 0071)");
    }
    std::optional<std::string> symbol =
        functionArgument(value, arrow, what, /*reference=*/true);
    if (!symbol)
      return std::nullopt;
    auto c = create<mlir::func::ConstantOp>(
        loc(value), ft, mlir::FlatSymbolRefAttr::get(b_.getContext(), *symbol));
    return TV{c.getResult(), ft};
  }

  // `let h : mutable (u8 -> u8) = succ in ... h <- twice ...` (ADR 0071,
  // section 1): the reference is a value, the address of the function it
  // was last bound to, and a call through it is indirect.
  R genMutableReferenceLet(const Node &n, Type expected) {
    const Node &annot = *n.kids[1]->kids[0];
    const Node &arrowNode = *annot.kids[1];
    Arrow arrow = arrowOf(arrowNode);
    mlir::FunctionType ft = referenceType(arrow, arrowNode);
    if (!ft)
      return std::nullopt;
    if (!referenceProxy(n.text, arrow, ft, arrowNode))
      return std::nullopt;
    R v = referenceValue(*n.kids[3], arrow, ft, "'" + n.text + "'");
    if (!v)
      return std::nullopt;
    pushScope();
    BindingPtr b = bind(n.text, v->value, ft, /*isMutable=*/true);
    b->arrowType = &arrowNode;
    b->scope = n.kids[4].get();
    R body = genExpr(*n.kids[4], expected);
    popScope();
    return body;
  }

  // The value stored in the function reference field `i` of `rt` (ADR
  // 0071): a top-level function, checked against the field's arrow, or
  // the same field of another record, which holds one already checked.
  R referenceFieldValue(RecordType rt, unsigned i, const Node &value) {
    auto ft = mlir::cast<mlir::FunctionType>(rt.getFieldTypes()[i]);
    std::string field = rt.getFieldNames()[i].str();
    const Node *arrow = types_.fieldArrow(rt.getName().str(), field);
    if (!arrow)
      return fail(value, "the field '" + field + "' of " + typeName(rt) +
                             " holds a function reference of no known arrow");
    std::string takes = "the field '" + field + "' of " + typeName(rt) +
                        " takes a top-level function by its name, or the "
                        "same field of another " +
                        typeName(rt) + " (ADR 0071)";
    if (value.kind == NodeKind::Field) {
      R v = genField(value);
      if (!v)
        return v;
      if (auto from = fieldRecord(*v);
          from && types_.fieldArrow(from.getName().str(), value.text) == arrow)
        return v;
      return fail(value, takes);
    }
    if (value.kind != NodeKind::Name || !value.flags.empty() ||
        lookup(value.text) || overloadSet(value.text).empty())
      return fail(value, (value.kind == NodeKind::Name && lookup(value.text)
                              ? "'" + value.text + "' is a local; "
                              : std::string()) +
                             takes);
    return referenceValue(value, arrowOf(*arrow), ft,
                          "the field '" + field + "' of " + typeName(rt));
  }

  // The record a field read `v` came from.
  static RecordType fieldRecord(const TV &v) {
    auto read = v.value.getDefiningOp<FieldOp>();
    return read ? mlir::dyn_cast<RecordType>(read->getOperand(0).getType())
                : RecordType();
  }

  // Whether the arrow `a` has a contract on any of its levels.
  static bool hasContract(const Node &a) {
    for (const Node *n = &a; n->kind == NodeKind::ArrowType;
         n = n->kids[1].get())
      if (n->kids.size() > 2 && !n->kids[2]->kids.empty())
        return true;
    return false;
  }

  // Whether `at` makes a function reference known to have no contract: a
  // top-level function's name, which the context checked against a bare
  // arrow, a local bound to a bare arrow, or a payload of one, which only
  // such references fill.
  bool bareReference(const Node &at) {
    if (at.kind == NodeKind::Name && at.flags.empty()) {
      BindingPtr b = lookup(at.text);
      if (!b)
        return !overloadSet(at.text).empty();
      return b->arrowType && !hasContract(*b->arrowType);
    }
    return at.kind == NodeKind::Apply && !at.kids.empty() &&
           at.kids[0]->kind == NodeKind::Name &&
           at.kids[0]->flags == "prelude" && at.kids[0]->text == "#payload";
  }

  // Whether a value of `t` holds a function reference, in a field at any
  // depth.
  bool holdsReference(Type t) {
    if (mlir::isa<mlir::FunctionType>(t))
      return true;
    if (auto r = mlir::dyn_cast<RecordType>(t))
      return llvm::any_of(r.getFieldTypes(),
                          [&](Type f) { return holdsReference(f); });
    return false;
  }

  // The field of a distinct arrow type (ADR 0071, amendment of
  // 2026-11-28), a record whose one field holds a function reference, or
  // none for any other type.
  std::optional<std::string> arrowField(Type t) {
    auto rt = mlir::dyn_cast_or_null<RecordType>(t);
    if (!rt || types_.isVariant(rt) || rt.getFieldNames().size() != 1 ||
        !mlir::isa<mlir::FunctionType>(rt.getFieldTypes()[0]))
      return std::nullopt;
    std::string field = rt.getFieldNames()[0].str();
    if (!llvm::StringRef(field).starts_with("raw#") ||
        !types_.fieldArrow(rt.getName().str(), field))
      return std::nullopt;
    return field;
  }

  // `r.op x` through a function reference field: a call of the field's
  // proxy, which every record with this field shares. A field of a
  // distinct arrow type is called through that type's own field.
  R genFieldReferenceCall(const Node &n, Type expected = Type()) {
    const Node *fnp = n.kids[0].get();
    if (std::optional<std::string> resolved =
            resolveTheoryInstanceMember(*fnp)) {
      auto call = syntax::makeNode(NodeKind::Apply, n.loc);
      call->add(syntax::makeNode(NodeKind::Name, fnp->loc, *resolved));
      for (size_t i = 1; i < n.kids.size(); ++i)
        call->add(syntax::clone(*n.kids[i]));
      return genApply(*keep(std::move(call)), expected);
    }
    R f = genField(*fnp);
    if (!f)
      return f;
    if (std::optional<std::string> inner = arrowField(f->type)) {
      auto field = syntax::makeNode(NodeKind::Field, fnp->loc, *inner);
      field->add(syntax::clone(*fnp));
      fnp = keep(std::move(field));
      f = genField(*fnp);
      if (!f)
        return f;
    }
    const Node &fn = *fnp;
    auto ft = mlir::dyn_cast<mlir::FunctionType>(f->type);
    if (!ft)
      return fail(fn, "'." + fn.text + "' is " + typeName(f->type) +
                          ", not a function reference, so it cannot be "
                          "called");
    RecordType rt = fieldRecord(*f);
    const Node *arrowNode = types_.fieldArrow(rt.getName().str(), fn.text);
    if (!arrowNode)
      return fail(fn, "the field '" + fn.text + "' of " + typeName(rt) +
                          " holds a function reference of no known arrow");
    if (contract_ || ghost_)
      return fail(n, "a call through a function reference field is code, "
                     "not part of a contract");
    std::optional<std::string> proxy =
        referenceProxy(rt.getName().str() + "." + fn.text, arrowOf(*arrowNode),
                       ft, *arrowNode);
    if (!proxy)
      return std::nullopt;
    std::vector<const Node *> all{&fn};
    referenceSelf_.insert(&fn);
    for (size_t i = 1; i < n.kids.size(); ++i)
      all.push_back(n.kids[i].get());
    std::vector<std::optional<TV>> early(all.size());
    early[0] = *f;
    return genCall(n, sigs_.at(*proxy), all, &early);
  }

  // The parameters and call of a function with `arrow`'s parameters
  // after `first`, as a reference's proxy and adapter take them: each
  // parameter keeps its modifiers, and an unnamed one is `pia$a<i>`.
  static void arrowParams(const Arrow &arrow, Node &params, Node &call,
                          syntax::SourceLoc at) {
    for (size_t i = 0; i < arrow.domains.size(); ++i) {
      const Node &d = *arrow.domains[i];
      std::string pname = d.text.empty() ? "pia$a" + std::to_string(i) : d.text;
      Node *p = params.add(syntax::makeNode(NodeKind::Param, at, pname));
      auto a = syntax::makeNode(NodeKind::Annot, at);
      for (const NodePtr &k : d.kids)
        a->add(syntax::clone(*k));
      p->add(std::move(a));
      call.add(syntax::makeNode(NodeKind::Name, at, pname));
    }
  }

  // A generated function that the verifier and callers see only by its
  // contract, `arrow`'s, and whose first parameter, `first`, has the type
  // `firstType`. With `env`, the second parameter is `pia$env : usize`.
  std::optional<std::string>
  arrowFunction(const std::string &symbol, const Arrow &arrow, NodePtr call,
                const std::string &first, Type firstType, bool env,
                syntax::SourceLoc at, bool proxy, Node *argsTo = nullptr) {
    if (sigs_.count(symbol))
      return symbol;
    auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
    Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
    if (!first.empty()) {
      Node *p = params->add(syntax::makeNode(NodeKind::Param, at, first));
      // Typed below: no type written in Pia names a function's address.
      p->add(annotOf(*syntax::makeNode(NodeKind::TypeName, at, "bool"), at));
    }
    if (env) {
      Node *p = params->add(syntax::makeNode(NodeKind::Param, at, "pia$env"));
      p->add(annotOf(*syntax::makeNode(NodeKind::TypeName, at, "usize"), at));
    }
    // The arguments go to `call`, or to the call inside it at `argsTo`.
    arrowParams(arrow, *params, argsTo ? *argsTo : *call, at);
    item->add(retAnnotNode(annotOf(*arrow.result, at), at));
    Node *cs = item->add(syntax::makeNode(NodeKind::Contracts, at));
    arrowContracts(arrow, NodeKind::Requires, {}, *cs);
    arrowContracts(arrow, NodeKind::Ensures, {}, *cs, at);
    item->add(std::move(call));
    sema::FuncSig sig;
    sig.name = symbol;
    sig.item = item.get();
    synthesized_.push_back(std::move(item));
    if (!sema::resolveSignature(sig, types_, diags_))
      return std::nullopt;
    if (!first.empty())
      sig.params[0].type = firstType;
    sigs_.emplace(symbol, std::move(sig));
    overloads_[symbol].push_back(symbol);
    pendingInstances_.push_back(symbol);
    if (proxy)
      proxies_.insert(symbol);
    return symbol;
  }

  // `f x` through a borrowed reference: its proxy, whose contract is the
  // arrow's, calls its code with its closure's address and the arguments.
  R genBorrowedCall(const Node &n, const BindingPtr &h) {
    if (contract_ || ghost_)
      return fail(n, "a call through a borrowed function reference is code, "
                     "not part of a contract");
    auto rt = mlir::cast<RecordType>(h->type);
    Arrow arrow = arrowOf(*types_.borrowedArrow(rt));
    auto code = mlir::cast<mlir::FunctionType>(rt.getFieldTypes()[0]);
    Type usize = rt.getFieldTypes()[1];
    syntax::SourceLoc at = n.loc;
    auto call = syntax::makeNode(NodeKind::Apply, at);
    call->add(syntax::makeNode(NodeKind::Name, at, "pia$reference"));
    call->add(syntax::makeNode(NodeKind::Name, at, "pia$env"));
    std::optional<std::string> proxy =
        arrowFunction(rt.getName().str() + "@call", arrow, std::move(call),
                      "pia$reference", code, true, at, true);
    if (!proxy)
      return std::nullopt;
    Location l = loc(n);
    Value c = create<FieldOp>(l, code, h->value, b_.getStringAttr("code"));
    Value e = create<FieldOp>(l, usize, h->value, b_.getStringAttr("env"));
    std::vector<const Node *> all{
        keep(syntax::makeNode(NodeKind::Name, at, "pia$reference")),
        keep(syntax::makeNode(NodeKind::Name, at, "pia$env"))};
    referenceSelf_.insert(all[0]);
    for (size_t i = 1; i < n.kids.size(); ++i)
      all.push_back(n.kids[i].get());
    std::vector<std::optional<TV>> early(all.size());
    early[0] = TV{c, code};
    early[1] = TV{e, usize};
    return genCall(n, sigs_.at(*proxy), all, &early);
  }

  // The argument for a borrowed reference parameter (ADR 0071, section
  // 4): a function's name, a lambda, or another borrowed reference of the
  // same arrow. Its code is an adapter with the arrow's contract that
  // calls the function, after reading the closure at its address when
  // the lambda captures; for one that captures nothing the address is 0.
  R genBorrowedArgument(const Node &a, const sema::FuncSig &sig, size_t i) {
    Type t = sig.params[i].type;
    auto rt = mlir::cast<RecordType>(t);
    Arrow arrow = arrowOf(*types_.borrowedArrow(t));
    std::string what = "'" + sig.params[i].name + "' of '" + sig.source() + "'";
    if (a.kind == NodeKind::Name && a.flags.empty())
      if (BindingPtr b = lookup(a.text)) {
        if (b->type == t)
          return genExpr(a, t);
        if (mlir::isa<mlir::FunctionType>(b->type) && b->arrowType)
          return genStoredAsBorrowed(a, b->value, b->name, *b->arrowType, rt,
                                     arrow, what);
        // `let h : mutable op = op succ`: a distinct arrow type's record.
        if (std::optional<std::string> field = arrowField(b->type)) {
          auto br = mlir::cast<RecordType>(b->type);
          Value v =
              create<FieldOp>(loc(a), br.getFieldTypes()[0], b->value, *field)
                  .getResult();
          return genStoredAsBorrowed(
              a, v, br.getName().str() + "." + *field,
              *types_.fieldArrow(br.getName().str(), *field), rt, arrow, what);
        }
        return fail(a, what + " is a borrowed function reference: pass a "
                              "function's name, a lambda, a function "
                              "reference, or a borrowed reference of the "
                              "same arrow (ADR 0071)");
      }
    const Node *fn = &a;
    // `op succ`, of the distinct arrow type, names the function too; it
    // was expanded to `{ raw#op = succ }`.
    if (a.kind == NodeKind::RecordLit && a.kids.size() == 1 &&
        a.kids[0]->kind == NodeKind::FieldInit &&
        llvm::StringRef(a.kids[0]->text).starts_with("raw#") &&
        a.kids[0]->kids.size() == 1)
      fn = a.kids[0]->kids[0].get();
    std::optional<std::string> target;
    Type closureType;
    const Node *closureValue = nullptr;
    std::vector<std::pair<std::string, BindingPtr>> refs;
    if (fn->kind == NodeKind::Lambda) {
      std::optional<Captures> caps = capturesOf(*fn);
      if (!caps)
        return std::nullopt;
      if (caps->empty()) {
        target = liftLambda(*fn, &arrow, {}, what);
      } else {
        std::optional<Closure> c = closureOf(*fn, &arrow, {}, what, *caps);
        if (!c)
          return std::nullopt;
        target = c->apply;
        closureType = c->type;
        closureValue = c->value;
        refs = c->refs;
      }
    } else if (fn->kind == NodeKind::Name && fn->flags.empty() &&
               !overloadSet(fn->text).empty()) {
      target = functionArgument(*fn, arrow, what);
    } else {
      return fail(a, what + " is a borrowed function reference: pass a "
                            "function's name or a lambda (ADR 0071)");
    }
    if (!target)
      return std::nullopt;
    if (!overloads_.count(*target))
      overloads_[*target].push_back(*target);
    syntax::SourceLoc at = a.loc;
    auto call = syntax::makeNode(NodeKind::Apply, at);
    call->add(syntax::makeNode(NodeKind::Name, at, *target));
    Node *callNode = call.get();
    std::optional<std::string> unpack;
    if (closureType) {
      unpack = closureUnpack(closureType, at);
      if (!unpack)
        return std::nullopt;
      if (refs.empty()) {
        Node *read = call->add(syntax::makeNode(NodeKind::Apply, at));
        read->add(syntax::makeNode(NodeKind::Name, at, *unpack));
        read->add(syntax::makeNode(NodeKind::Name, at, "pia$env"));
      } else {
        call->add(syntax::makeNode(NodeKind::Name, at, "pia$closure"));
      }
    }
    // A lambda that writes what it captures takes its closure `inout`:
    //   let pia$closure : mutable c = unpack[c] pia$env in
    //   let pia$result = apply[c] pia$closure x in
    //   store[c] pia$env pia$closure; pia$result
    // so its maker reads the writes back after the call.
    if (!refs.empty()) {
      std::optional<std::string> store = closureStore(closureType, at);
      if (!store)
        return std::nullopt;
      auto letIn = [&](const std::string &name, NodePtr annot, NodePtr value,
                       NodePtr body) {
        auto let = syntax::makeNode(NodeKind::LetIn, at, name);
        madeLets_.insert(let.get());
        let->add(syntax::makeNode(NodeKind::Params, at));
        let->add(annot ? std::move(annot)
                       : syntax::makeNode(NodeKind::None, at));
        let->add(syntax::makeNode(NodeKind::Contracts, at));
        let->add(std::move(value));
        let->add(std::move(body));
        return let;
      };
      auto apply2 = [&](const std::string &f, std::vector<std::string> args) {
        auto n = syntax::makeNode(NodeKind::Apply, at);
        n->add(syntax::makeNode(NodeKind::Name, at, f));
        for (const std::string &x : args)
          n->add(syntax::makeNode(NodeKind::Name, at, x));
        return n;
      };
      NodePtr annot = retAnnotNode(
          annotOf(*syntax::makeNode(
                      NodeKind::TypeName, at,
                      mlir::cast<RecordType>(closureType).getName().str()),
                  at),
          at);
      annot->kids[0]->kids[0]->text = "mutable";
      NodePtr result = syntax::makeNode(NodeKind::Sequence, at);
      if (arrow.result->kind == NodeKind::UnitType ||
          (arrow.result->kind == NodeKind::TypeName &&
           arrow.result->text == "unit")) {
        // A call that returns unit is a statement.
        result->add(std::move(call));
        result->add(apply2(*store, {"pia$env", "pia$closure"}));
      } else {
        NodePtr stored = syntax::makeNode(NodeKind::Sequence, at);
        stored->add(apply2(*store, {"pia$env", "pia$closure"}));
        stored->add(syntax::makeNode(NodeKind::Name, at, "pia$result"));
        result =
            letIn("pia$result", nullptr, std::move(call), std::move(stored));
      }
      call = letIn("pia$closure", std::move(annot),
                   apply2(*unpack, {"pia$env"}), std::move(result));
    }
    std::optional<std::string> adapter =
        arrowFunction(*target + "$" + rt.getName().str(), arrow,
                      std::move(call), "", Type(), true, at, false, callNode);
    if (!adapter)
      return std::nullopt;
    Location l = loc(a);
    auto code = mlir::cast<mlir::FunctionType>(rt.getFieldTypes()[0]);
    Type usize = rt.getFieldTypes()[1];
    Value c = create<mlir::func::ConstantOp>(
        l, code, mlir::FlatSymbolRefAttr::get(&ctx_, *adapter));
    Value env;
    if (closureValue) {
      R v = genExpr(*closureValue, closureType);
      if (!v)
        return v;
      env = create<ClosureEnvOp>(l, usize, mlir::ValueRange{v->value});
      if (!refs.empty())
        borrowedWrites_.push_back({env, closureType, *unpack, refs});
    } else {
      env = create<ConstantOp>(
          l, usize,
          b_.getIntegerAttr(b_.getIntegerType(kWidth), llvm::APInt(kWidth, 0)));
    }
    return TV{create<RecordOp>(l, t, mlir::ValueRange{c, env}).getResult(), t};
  }

  // A stored function reference passed for a borrowed one: its address
  // is the borrowed reference's second word, and its code an adapter with
  // the borrowed arrow's contract that calls through the stored reference,
  // whose own arrow's contract the adapter is checked against.
  R genStoredAsBorrowed(const Node &a, Value ref, const std::string &name,
                        const Node &arrowNode, RecordType rt,
                        const Arrow &arrow, const std::string &what) {
    if (contract_ || ghost_)
      return fail(a, "a function reference is code, not part of a contract");
    auto ft = mlir::cast<mlir::FunctionType>(ref.getType());
    auto code = mlir::cast<mlir::FunctionType>(rt.getFieldTypes()[0]);
    auto spell = [&](llvm::ArrayRef<Type> in, llvm::ArrayRef<Type> out) {
      std::string s;
      for (Type t : in)
        s += typeName(t) + " -> ";
      return s + (out.empty() ? "unit" : typeName(out[0]));
    };
    if (code.getInputs().drop_front() != ft.getInputs() ||
        code.getResults() != ft.getResults())
      return fail(
          a, "'" + a.text + "' is a function reference of type '" +
                 spell(ft.getInputs(), ft.getResults()) + "', but " + what +
                 " takes '" +
                 spell(code.getInputs().drop_front(), code.getResults()) + "'");
    std::optional<std::string> proxy =
        referenceProxy(name, arrowOf(arrowNode), ft, arrowNode);
    if (!proxy)
      return std::nullopt;
    syntax::SourceLoc at = a.loc;
    std::string symbol = *proxy + "$" + rt.getName().str();
    if (!sigs_.count(symbol)) {
      // The body is made by genEnvReferenceCall; the arguments' names go
      // nowhere.
      auto body = syntax::makeNode(NodeKind::Unit, at);
      auto names = syntax::makeNode(NodeKind::Apply, at);
      std::optional<std::string> adapter =
          arrowFunction(symbol, arrow, std::move(body), "", Type(), true, at,
                        false, names.get());
      if (!adapter)
        return std::nullopt;
      envReferences_[symbol] = {*proxy, ft};
    }
    Location l = loc(a);
    Value c = create<mlir::func::ConstantOp>(
        l, code, mlir::FlatSymbolRefAttr::get(&ctx_, symbol));
    Value env = create<ReferenceEnvOp>(l, rt.getFieldTypes()[1], ref);
    return TV{create<RecordOp>(l, rt, mlir::ValueRange{c, env}).getResult(),
              rt};
  }

  // The body of that adapter: the call through the stored reference.
  R genEnvReferenceCall(const Node &body, const sema::FuncSig &sig,
                        Block *entry) {
    auto &[proxy, ft] = envReferences_.at(sig.name);
    Location l = loc(body);
    Value ref = create<EnvReferenceOp>(l, ft, entry->getArgument(0));
    syntax::SourceLoc at = body.loc;
    auto call = syntax::makeNode(NodeKind::Apply, at);
    call->add(syntax::makeNode(NodeKind::Name, at, proxy));
    Node *self =
        call->add(syntax::makeNode(NodeKind::Name, at, "pia$reference"));
    referenceSelf_.insert(self);
    std::vector<const Node *> all{self};
    for (size_t i = 1; i < sig.params.size(); ++i)
      all.push_back(
          call->add(syntax::makeNode(NodeKind::Name, at, sig.params[i].name)));
    std::vector<std::optional<TV>> early(all.size());
    early[0] = TV{ref, ft};
    const Node &n = *keep(std::move(call));
    return genCall(n, sigs_.at(proxy), all, &early);
  }

  // The function that reads a closure of `closureType` at an address,
  // `pia.closure_unpack`: a proxy, so the verifier takes its result as
  // any closure of the type.
  std::optional<std::string> closureUnpack(Type closureType,
                                           syntax::SourceLoc at) {
    auto rt = mlir::cast<RecordType>(closureType);
    std::string symbol = "unpack[" + rt.getName().str() + "]";
    if (sigs_.count(symbol))
      return symbol;
    auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
    Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
    Node *p = params->add(syntax::makeNode(NodeKind::Param, at, "pia$env"));
    p->add(annotOf(*syntax::makeNode(NodeKind::TypeName, at, "usize"), at));
    item->add(retAnnotNode(
        annotOf(*syntax::makeNode(NodeKind::TypeName, at, rt.getName().str()),
                at),
        at));
    item->add(syntax::makeNode(NodeKind::Contracts, at));
    item->add(syntax::makeNode(NodeKind::Name, at, "pia$env"));
    sema::FuncSig sig;
    sig.name = symbol;
    sig.item = item.get();
    synthesized_.push_back(std::move(item));
    if (!sema::resolveSignature(sig, types_, diags_))
      return std::nullopt;
    sigs_.emplace(symbol, std::move(sig));
    overloads_[symbol].push_back(symbol);
    pendingInstances_.push_back(symbol);
    proxies_.insert(symbol);
    closureUnpacks_.insert(symbol);
    return symbol;
  }

  R genClosureUnpack(const Node &body, const sema::FuncSig &sig, Block *entry) {
    auto op = create<ClosureUnpackOp>(loc(body), mlir::TypeRange{sig.result},
                                      entry->getArgument(0));
    return TV{op->getResult(0), sig.result};
  }

  // The function that stores a closure of `closureType` back at its
  // address, `pia.closure_store`: a proxy too, after a lambda that writes
  // what it captures.
  std::optional<std::string> closureStore(Type closureType,
                                          syntax::SourceLoc at) {
    auto rt = mlir::cast<RecordType>(closureType);
    std::string symbol = "store[" + rt.getName().str() + "]";
    if (sigs_.count(symbol))
      return symbol;
    auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
    Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
    Node *p = params->add(syntax::makeNode(NodeKind::Param, at, "pia$env"));
    p->add(annotOf(*syntax::makeNode(NodeKind::TypeName, at, "usize"), at));
    Node *c = params->add(syntax::makeNode(NodeKind::Param, at, "pia$closure"));
    c->add(annotOf(
        *syntax::makeNode(NodeKind::TypeName, at, rt.getName().str()), at));
    item->add(retAnnotNode(
        annotOf(*syntax::makeNode(NodeKind::TypeName, at, "unit"), at), at));
    item->add(syntax::makeNode(NodeKind::Contracts, at));
    item->add(syntax::makeNode(NodeKind::Unit, at));
    sema::FuncSig sig;
    sig.name = symbol;
    sig.item = item.get();
    synthesized_.push_back(std::move(item));
    if (!sema::resolveSignature(sig, types_, diags_))
      return std::nullopt;
    sigs_.emplace(symbol, std::move(sig));
    overloads_[symbol].push_back(symbol);
    pendingInstances_.push_back(symbol);
    proxies_.insert(symbol);
    closureStores_.insert(symbol);
    return symbol;
  }

  R genClosureStore(const Node &body, Block *entry) {
    create<ClosureStoreOp>(loc(body), entry->getArgument(0),
                           mlir::ValueRange{entry->getArgument(1)});
    return TV{Value(), unitType()};
  }

  // `h x` through a mutable function reference: a call of its proxy, or,
  // in the proxy itself, the indirect call.
  R genReferenceCall(const Node &n, const BindingPtr &h, Type expected) {
    std::vector<const Node *> args;
    for (size_t i = 1; i < n.kids.size(); ++i)
      args.push_back(n.kids[i].get());
    auto ft = mlir::cast<mlir::FunctionType>(h->type);
    if (!h->arrowType && !(h->isParam && h->name == "pia$reference"))
      return fail(n, "'" + h->name +
                         "' is a copy of a mutable function "
                         "reference; call the reference itself, as copies come "
                         "later (ADR 0071)");
    if (!h->arrowType) {
      // The proxy's own parameter.
      if (args.size() != ft.getNumInputs())
        return fail(n, "the reference takes " +
                           plural(ft.getNumInputs(), "argument"));
      llvm::SmallVector<Value> operands;
      for (size_t i = 0; i < args.size(); ++i) {
        R a = genExpr(*args[i], ft.getInput(i));
        R c = a ? coerce(*a, ft.getInput(i), *args[i]) : std::nullopt;
        if (!c)
          return std::nullopt;
        operands.push_back(c->value);
      }
      auto call =
          create<mlir::func::CallIndirectOp>(loc(n), h->value, operands);
      if (ft.getNumResults() == 0)
        return unit();
      return TV{call.getResult(0), ft.getResult(0)};
    }
    if (contract_ || ghost_)
      return fail(n, "a call through a mutable function reference is code, "
                     "not part of a contract");
    Arrow arrow = arrowOf(*h->arrowType);
    std::optional<std::string> proxy =
        referenceProxy(h->name, arrow, ft, *h->arrowType);
    if (!proxy)
      return std::nullopt;
    auto self = syntax::makeNode(NodeKind::Name, n.kids[0]->loc, h->name);
    std::vector<const Node *> all{keep(std::move(self))};
    referenceSelf_.insert(all[0]);
    all.insert(all.end(), args.begin(), args.end());
    std::vector<std::optional<TV>> early(all.size());
    early[0] = TV{h->value, ft};
    R r = genCall(n, sigs_.at(*proxy), all, &early);
    (void)expected;
    return r;
  }

  R genLetIn(const Node &n, Type expected) {
    const Node &params = *n.kids[0];
    const Node &ret = *n.kids[1];
    const Node &contracts = *n.kids[2];
    if (!params.kids.empty())
      return fail(n, "local functions are not supported yet; define '" +
                         n.text + "' at the top level");
    if (!contracts.kids.empty())
      return fail(*contracts.kids[0],
                  "contracts on a local 'let' are not supported yet");
    // `let sq = let (x : i32) : i32 => x * x in sq 3` (ADR 0044): the
    // lambda is a function, and `sq` its name in the body.
    std::optional<Captures> letCaps;
    if (n.kids[3]->kind == NodeKind::Lambda && ret.kind == NodeKind::None &&
        !contract_ && !ghost_) {
      letCaps = capturesOf(*n.kids[3]);
      if (!letCaps) return std::nullopt;
    }
    if (letCaps && letCaps->empty()) {
      if (!checkFresh(n.text, n.loc)) return std::nullopt;
      std::optional<std::string> symbol =
          liftLambda(*n.kids[3], nullptr, {}, "");
      if (!symbol) return std::nullopt;
      NodePtr body = syntax::clone(*n.kids[4]);
      std::map<std::string, std::string> rename{{n.text, *symbol}};
      if (body->kind == NodeKind::Name && body->text == n.text)
        body->text = *symbol;
      renameNames(*body, rename, nullptr);
      return genExpr(*keep(std::move(body)), expected);
    }
    // `let h : (x : u8) -> u8 requires x < 100 = succ in h y`: a local
    // reference to a function (ADR 0071). It is fixed, so every call
    // through it reaches the function it was bound to, and is a direct
    // call of that function, or of a wrapper with the arrow's contract,
    // which checks the function against the arrow once, here.
    if (ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
        ret.kids[0]->kind == NodeKind::Annot &&
        ret.kids[0]->kids[1]->kind == NodeKind::ArrowType)
      return genReferenceLet(n, expected);
    // `let spec ref : mutable [u8; 4096] = zeros`: spec state (ADR 0058).
    bool isSpecLet = hasFlag(n, "spec");
    Type declared;
    std::string modifiers;
    if (ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
        ret.kids[0]->kind == NodeKind::Annot) {
      modifiers = ret.kids[0]->kids[0]->text;
    }
    // `let x : mutable = e` deduces its type from `e`, as a plain `let`
    // does (#453).
    bool deduced = ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
                   ret.kids[0]->kind == NodeKind::Annot &&
                   ret.kids[0]->kids[1]->kind == NodeKind::None;
    if (deduced && ret.kids.size() > 1 && !ret.kids[1]->kids.empty())
      return fail(*ret.kids[1]->kids[0],
                  "attributes on a local 'let' are not supported yet");
    if (!deduced && ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
        ret.kids[0]->kind == NodeKind::Annot) {
      declared = types_.resolveAnnot(*ret.kids[0]);
      if (!declared) return std::nullopt;
      if (!contract_ && !ghost_ && !isSpecLet)
        if (specInBuffer(declared))
          return fail(*ret.kids[0], "'" + n.text + "' has " +
                                        specInBufferMessage(declared));
      if (ret.kids.size() > 1 && !ret.kids[1]->kids.empty())
        return fail(*ret.kids[1]->kids[0],
                    "attributes on a local 'let' are not supported yet");
    }
    const Node &valueNode = *n.kids[3];
    if (isSpecLet) {
      if (contract_ || ghost_)
        return fail(n, "'let spec' makes spec state in code; in a contract, "
                       "spec function or lemma everything is already spec, "
                       "so drop 'spec'");
      if (!declared)
        return fail(n, "a spec local needs its type, as in 'let spec " +
                           n.text + " : mutable [u8; 4096] = zeros'");
      if (!mlir::isa<ArrayType>(declared) && !isSpecScalar(declared))
        return fail(*ret.kids[0],
                    "a spec local is a fixed array, as in 'let spec " + n.text +
                        " : mutable [u8; 4096] = zeros', for now; "
                        "a spec number is an 'int' (ADR 0058)");
    }
    // A local array that is `mutable`, or whose literal computes its
    // elements, has storage of its own: a fresh array, filled from the
    // literal's elements or copied from the value. Arrays are values, so
    // a write through it reaches nothing else. So does a spec array, and
    // one made with `zeros`.
    auto localArray = mlir::dyn_cast_or_null<ArrayType>(declared);
    bool ownStorage = false;
    if (localArray && !contract_ && !ghost_) {
      bool isMut = sema::hasModifier(modifiers, "mutable");
      bool computed = valueNode.kind == NodeKind::ListLit &&
                      !constantElements(valueNode);
      ownStorage = isMut || computed || isSpecLet || isZeros(valueNode);
    }
    R v;
    if (ownStorage && isSpecLet) {
      // Its value is specification, which may read other spec state, and
      // its storage is marked for codegen to erase.
      contract_ = true;
      v = genLocalArray(valueNode, localArray);
      contract_ = false;
      if (v)
        v->value.getDefiningOp()->setAttr(PiaDialect::getSpecStateAttrName(),
                                          b_.getUnitAttr());
    } else if (ownStorage) {
      v = genLocalArray(valueNode, localArray);
    } else if (isSpecLet) {
      contract_ = true;
      v = genExpr(valueNode, declared);
      contract_ = false;
    } else {
      // `let r = m.[k]` binds the ref itself (ADR 0103).
      const Node *savedRefLet = refLet_;
      if (valueNode.kind == NodeKind::Index)
        refLet_ = &valueNode;
      v = genExpr(valueNode, declared);
      refLet_ = savedRefLet;
      // Arrays are values: a local bound to another array's storage, a
      // name or a field of one, gets a copy, so a later write to the
      // other does not reach it.
      if (v && !contract_ && !ghost_ && mlir::isa<ArrayType>(v->type) &&
          (valueNode.kind == NodeKind::Name || valueNode.kind == NodeKind::Field)) {
        auto at = mlir::cast<ArrayType>(v->type);
        Value storage = create<RegionOp>(loc(valueNode), at);
        create<CopyOp>(loc(valueNode), v->value, storage);
        v = TV{storage, at};
        ownStorage = true;
      }
    }
    if (!v) return v;
    if (declared) {
      v = coerce(*v, declared, valueNode);
      if (!v) return v;
    }
    if (isUnit(v->type))
      return fail(valueNode, "'" + n.text + "' would have type unit");
    if (mlir::isa<AtomicType>(v->type) &&
        sema::hasModifier(modifiers, "mutable"))
      return fail(n, "'" + n.text +
                         "' is an atomic cell, which its "
                         "operations change in place; it is never reassigned, "
                         "so drop 'mutable'");
    if (!checkFresh(n.text, n.loc)) return std::nullopt;
    if (n.flags == "arena" && !mayBorrow(v->type))
      return fail(n, "'arena' must be a record holding the region, as in "
                     "'type { mem : [u8]; used : usize }'");
    if (const Node *l = sema::findLender(ret))
      return fail(*l, "'borrowed(" + l->text + ")' names the lender of a "
                      "function's result; a local's lenders come from its "
                      "value");
    pushScope();
    BindingPtr b =
        bind(n.text, v->value, v->type, sema::hasModifier(modifiers, "mutable"));
    debugName(v->value, n.text, v->type);
    // `| Some f -> f y` on an `option (u8 -> u8)`: the payload is a
    // reference of no contract, called through the bare arrow.
    if (auto ft = mlir::dyn_cast<mlir::FunctionType>(v->type);
        ft && bareReference(valueNode) && !b->arrowType)
      if (valueNode.kind != NodeKind::Name)
        b->arrowType = types_.bareArrow(ft);
    b->lenders = lendersOf(valueNode);
    if (isRefType(v->type) && valueNode.kind == NodeKind::Index) {
      if (!stableKey(*valueNode.kids[1]))
        return fail(*valueNode.kids[1], "the key of 'let " + n.text +
                                            " = m.[k]' is passed to "
                                            "'set' again when '" +
                                            n.text +
                                            "' is written; bind it "
                                            "first, as in 'let k = ... in'");
      b->refMap = valueNode.kids[0].get();
      b->refKey = valueNode.kids[1].get();
    }
    std::optional<std::pair<const Node *, const Node *>> mk =
        entryCall(valueNode);
    // Element 0 of `let e, inserted = insert m k v ? in`, as genRecordMatch
    // binds it.
    if (!mk && valueNode.kind == NodeKind::Field && valueNode.text == "_0" &&
        valueNode.kids.size() == 1 && valueNode.kids[0]->kind == NodeKind::Name)
      if (auto it = tupleSpots_.find(valueNode.kids[0]->text);
          it != tupleSpots_.end())
        mk = it->second;
    if (mk && isSpotType(v->type)) {
      auto [mapNode, keyNode] = *mk;
      if (mapNode->kind != NodeKind::Name || !mapNode->flags.empty())
        return fail(*mapNode, "'" + spotMaker(valueNode, false) +
                                  "' takes the container by name, so "
                                  "that '" +
                                  n.text + "' can write through it later");
      if (!stableKey(*keyNode))
        return fail(
            *keyNode,
            "the key of 'let " + n.text +
                (valueNode.kind == NodeKind::Field ? ", inserted" : "") +
                " = " + spotMaker(valueNode, true) +
                " ?' is passed to 'put_at' "
                "again when '" +
                n.text +
                "' is written; bind it first, as in "
                "'let k = ... in'");
      b->refMap = mapNode;
      b->refKey = keyNode;
    }
    if (holdsBuffer(v->type))
      b->holds = heldBy(valueNode);
    b->writable = writable(valueNode);
    // A slice bound to a buffer a call may write, such as a range of a
    // writable buffer, `let o = xs.[1 .. 4]`, or a field of a `mutable`
    // record, `let ks = s.keys.slot`, may be written too, directly or by a
    // call (#1166).
    if (!contract_ && !ghost_ && mlir::isa<SliceType>(v->type) &&
        (valueNode.kind == NodeKind::Index ||
         valueNode.kind == NodeKind::Field) &&
        writableArgument(valueNode))
      b->writable = true;
    // A slice local is written, directly or through a call, only when it
    // is declared `mutable`: `let a : mutable = m` (Dean, #1166). A
    // pattern's binder, which no `let` declares, and a `let` irgen makes
    // keep the writability of what they bind.
    if (mlir::isa<SliceType>(v->type) && !madeLets_.count(&n) &&
        !sema::hasModifier(modifiers, "mutable"))
      b->writable = false;
    b->closure = valueNode.kind == NodeKind::Lambda;
    b->borrowedPart = borrowedLets_.count(&n) > 0;
    // A pattern's `borrowed` or `inout` binder (ADR 0112, section 2) is a
    // loan of its source and of each part on the way to its element, and
    // of whatever the source borrows; an `inout` one writes back into its
    // source at every exit from its scope.
    const Node *writeBack = nullptr;
    if (auto r = refLets_.find(&n); r != refLets_.end()) {
      const RefLet &ref = r->second;
      b->refMode = ref.mode;
      b->writable = false;
      b->holds.clear();
      Lenders ls = {ref.source};
      std::vector<std::string> pre;
      for (const std::string &f : ref.path) {
        pre.push_back(f);
        ls.push_back(part(ref.source, pre));
      }
      addLenders(ls, ref.source->lenders);
      b->lenders = std::move(ls);
      if (ref.mode == "inout") {
        b->isMutable = true;
        syntax::NodePtr place = syntax::clone(*ref.place);
        if (!ref.path.empty()) {
          auto f = syntax::makeNode(NodeKind::Field, n.loc, ref.path[0]);
          f->add(std::move(place));
          place = std::move(f);
        }
        auto a = syntax::makeNode(NodeKind::Assign, n.loc);
        a->flags = "writeback";
        a->add(std::move(place));
        a->add(syntax::makeNode(NodeKind::Name, n.loc, n.text));
        writeBack = keep(std::move(a));
      }
    }
    // A closure that writes a capture is threaded through its calls.
    if (auto r = closureRefs_.find(&valueNode); r != closureRefs_.end() &&
                                                !r->second.empty()) {
      b->refs = r->second;
      b->isMutable = true;
    }
    b->scope = n.kids[4].get();
    b->spec = isSpecLet;
    // A local array has storage of its own, written when `mutable`. A
    // function's result that holds it is copied out to its caller
    // (codegen's arrayResultsToBuffers), so it may be returned.
    if (ownStorage) {
      b->writable = sema::hasModifier(modifiers, "mutable");
      b->frame = true;
    }
    // A `with_arena`'s arena lends its own memory: it is borrowed from
    // itself, so neither it nor anything allocated in it outlives the
    // `let` (#70).
    if (n.flags == "arena") {
      b->lenders = {b};
      b->writable = true;
      b->arena = true;
    }
    // A value with a `drop` is dropped at every exit from its scope that
    // has not consumed it (#85), as if by a `defer` registered here.
    const Node *bodyNode = n.kids[4].get();
    if (writeBack) {
      bodyNode = keep(writtenBack(*bodyNode, *writeBack, n.text));
      if (!frames_.empty() && frames_.back().tails.count(&n))
        addTails(*bodyNode);
    }
    const Node *drop = nullptr;
    if (needsDrop(b))
      drop = &dropNode(b, n.loc);
    if (drop) {
      bodyNode = keep(withCleanup(*bodyNode, *drop));
      if (!frames_.empty()) {
        if (frames_.back().tails.count(&n)) addTails(*bodyNode);
        frames_.back().defers.push_back(drop);
      }
    }
    b->scope = bodyNode;  // with its drop, which uses it last
    R body = genExpr(*bodyNode, expected);
    // The array itself, where a slice is expected: the caller views its
    // storage, which ends with this frame (#960). An array result is
    // copied out instead.
    if (body && b->frame && mlir::isa_and_nonnull<SliceType>(expected) &&
        mlir::isa<ArrayType>(body->type)) {
      const Node *last = bodyNode;
      while (last->kind == NodeKind::Sequence ||
             last->kind == NodeKind::Cleanup)
        last = last->kind == NodeKind::Sequence ? last->kids.back().get()
                                                : last->kids[0].get();
      if (frameArray(*last) == b) {
        Lenders l = lendersOf(*bodyNode);
        addLenders(l, {b});
        lent_[bodyNode] = std::move(l);
      }
    }
    if (drop && !frames_.empty()) frames_.back().defers.pop_back();
    if (body && !consumed(b, n.loc)) body = std::nullopt;
    if (body && !borrowsEnd(b, n, *bodyNode)) body = std::nullopt;
    popScope();
    return body;
  }

  // One quantifier op per bound name, nested, so a later range can mention
  // an earlier name: `forall (i in 0..n) (j in 0..i). p`.
  R genQuantifier(const Node &n, size_t index) {
    const Node &binder = *n.kids[index];
    bool innermost = index + 2 == n.kids.size();
    bool isForall = n.text == "forall";
    Location l = loc(binder);

    Type t;
    std::optional<std::pair<TV, TV>> bounds;
    if (binder.kind == NodeKind::RangeBinder) {
      bounds = genRange(*binder.kids[0]);
      if (!bounds) return std::nullopt;
      t = bounds->first.type;
    } else if (binder.kind == NodeKind::Binder && !binder.kids.empty() &&
               binder.kids[0]->kind != NodeKind::None) {
      t = types_.resolve(*binder.kids[0]);
      if (!t) return std::nullopt;
    } else {
      return fail(binder, "'" + binder.text +
                              "' needs a type or a range, as in (" +
                              binder.text + " in 0..n)");
    }

    mlir::Operation *q =
        isForall
            ? create<contract::ForallOp>(l, b_.getI1Type()).getOperation()
            : create<contract::ExistsOp>(l, b_.getI1Type()).getOperation();
    OpBuilder::InsertionGuard guard(b_);
    Block *block = b_.createBlock(&q->getRegion(0), {}, {t}, {l});
    if (!checkFresh(binder.text, binder.loc)) return std::nullopt;
    pushScope();
    Value x = block->getArgument(0);
    bind(binder.text, x, t, false);
    R inner = innermost ? genPredicate(*n.kids.back())
                        : genQuantifier(n, index + 1);
    popScope();
    if (!inner) return inner;
    Value body = inner->value;
    if (bounds) {
      Value inRange = create<mlir::arith::AndIOp>(
          l, cmp(l, CmpPredicate::le, bounds->first.value, x),
          cmp(l, CmpPredicate::lt, x, bounds->second.value));
      body = isForall ? implies(l, inRange, body)
                      : create<mlir::arith::AndIOp>(l, inRange, body)
                            .getResult();
    }
    create<contract::YieldOp>(l, body);
    return TV{q->getResult(0), boolType()};
  }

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
  std::map<std::string, EmbedEntry> embeds_;
  // Exported function symbols (ADR 0039), each with its module's path, or
  // empty for a plain C name.
  std::map<std::string, std::string> exports_;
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
  // The buffer each element in `movedOut_` was read from, which it is lent
  // from if the read turns out to be a borrow.
  std::map<const Node *, BindingPtr> elementRoots_;
  std::map<const Node *, syntax::SourceLoc> copiedOut_;
  // Elements that are @linear or have a drop but hold no slices, read as
  // values: nothing can empty the slot left behind, so each is an error
  // unless the read turns out to be a borrow (#1210).
  std::map<const Node *, std::pair<syntax::SourceLoc, Type>> copiedOwner_;
  // Generating one of the launch's functions, a module's init or its drop
  // at exit, which moves each state out of its global (#1210).
  bool launchItem_ = false;
  unsigned loopDepth_ = 0;
  // What each expression generated so far is borrowed from (#70).
  std::map<const Node *, std::vector<BindingPtr>> lent_;
  // What a record literal holds without borrowing it (#677): heldBy.
  std::map<const Node *, std::vector<BindingPtr>> held_;
  std::map<std::string, BindingPtr> regionBindings_;  // per function
  std::set<const void *> lentTypes_;  // the types borrowed results borrow
  std::set<const Node *> writable_;    // borrowed buffers that may be written
  // The `let`s irgen makes, for a pattern's binders and the like, which
  // need no `mutable` to be written through (#1166).
  std::set<const Node *> madeLets_;
  // The binders a match makes for parts of a value this function only
  // borrows (#1241).
  std::set<const Node *> borrowedLets_;
  // `let r = m.[k]`'s value, which lends the ref itself (ADR 0103).
  const Node *refLet_ = nullptr;
  unsigned walkCount_ = 0;
  // The `?` each hidden `#tryN` result came from, for `let e = entry m k ?`.
  std::map<std::string, const Node *> tryNodes_;
  // The hidden name of a tuple that `let e, inserted = insert m k v ? in`
  // takes apart, and the map and key of its insert: `e`, its element 0,
  // is k's spot, which `e <- y` writes through (ADR 0112, section 8).
  std::map<std::string, std::pair<const Node *, const Node *>> tupleSpots_;
  unsigned refCount_ = 0;               // the hidden refs `m.[k] <- v` binds
  std::vector<Value> threadedResults_;  // the last call's threaded values
  // The callee's cost bound being generated at a call (boundAt). Only an
  // `old` in its own syntax reads the call's operands; a generic body it
  // makes the generator instantiate keeps its own `old`.
  const Node *calleeBound_ = nullptr;
  // The call whose callee's bound is being made, before which its `old`
  // parts are read.
  mlir::Operation *boundCall_ = nullptr;
  static bool within(const Node &root, const Node *n) {
    if (&root == n)
      return true;
    for (const NodePtr &k : root.kids)
      if (k && within(*k, n))
        return true;
    return false;
  }
  std::set<const void *> linear_;  // the `@linear` types
  std::set<std::string> linearGenerics_;  // generic types marked `@linear`
  std::map<std::string, Sealed> sealed_;  // types marked `@sealed`, by name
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
  syntax::NodePtr functionConcept_;
  // The generic functions an interface lists with a contract, checked
  // against their definitions once the generics are (#725).
  std::vector<std::tuple<const Node *, std::string, std::string>>
      genericInterfaceChecks_;
  bool usesArenas_ = false;  // the program has a `with_arena`
  std::vector<std::map<std::string, BindingPtr>> scopes_;
  bool contract_ = false;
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
  unsigned fuel_ = 0;  // @fuel(n) on the function being generated
  std::string claim_;  // @claim("...") on the lemma being generated
  bool opaque_ = false; // @opaque on it (ADR 0063)
  // @variadic(n) on the foreign declaration being generated (ADR 0051).
  std::optional<unsigned> variadic_;
  const Node *variadicNode_ = nullptr;
  const Node *lower_ = nullptr; // the function's @lower (ADR 0065)
  const Node *collective_ = nullptr; // its @collective (ADR 0086)
  // `@deref` on the item being generated, or null.
  const Node *deref_ = nullptr;
  // `@length(n)` on a foreign declaration: the C function returns a
  // pointer to `n` elements, which the call turns into a slice.
  const Node *length_ = nullptr;
  std::string solver_;  // @solver(...) on it (ADR 0036)
  bool ghost_ = false;  // generating a spec function or a lemma
  // While a spec write's place is generated, a spec field may be named
  // (ADR 0058); specFieldSeen_ says one was.
  bool specPlace_ = false;
  bool specFieldSeen_ = false;
  std::vector<const Node *> triggers_;  // an axiom's @trigger attributes
  const Node *case_ = nullptr; // a generated test case's @case (ADR 0056)
  TheoryInfo theoryInfo_;  // models and their obligations (ADR 0036)
  // Trees the generator wrote, such as the literal of `[e for i < n]`,
  // which the ops it makes from them point into.
  std::vector<syntax::NodePtr> generated_;
  RegionInfo regionInfo_;  // fields that borrow from a region (ADR 0042)
  bool trusted_ = false;   // the file is marked @trusted (ADR 0023)
  std::deque<std::string> pendingInstances_;  // generic instances to generate
  // Wrappers that function references call (ADR 0071): opaque to callers.
  std::set<std::string> references_;
  // The functions calls through mutable references go to (ADR 0071).
  std::set<std::string> proxies_;
  // The functions whose body reads a closure at an address, for borrowed
  // references (ADR 0071, section 4).
  std::set<std::string> closureUnpacks_, closureStores_;
  // The adapters that call through a stored reference passed for a
  // borrowed one: the stored reference's proxy and function type.
  std::map<std::string, std::pair<std::string, mlir::FunctionType>>
      envReferences_;
  // The lambdas passed for borrowed references in the call being made
  // that write what they capture: the closure's address, its type, the
  // function that reads it, and the variables it writes.
  struct BorrowedWrite {
    Value env;
    Type closureType;
    std::string unpack;
    std::vector<std::pair<std::string, BindingPtr>> refs;
  };
  std::vector<BorrowedWrite> borrowedWrites_;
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
  std::map<std::string, std::optional<std::string>> met_;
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
    std::vector<const Node *> predicates;  // the `where` that are not concepts
  };
  bool checking_ = false;
  // Overloads with the same parameter types, most specific precondition
  // first, by each one's symbol; and the call being made open between them.
  std::map<std::string, std::vector<std::string>> preconditionOrder_;
  mlir::ArrayAttr openCandidates_;
  std::string openFor_;
  std::map<std::string, int> specificity_;  // "a|b": moreSpecific(a, b)
  llvm::DenseMap<Type, Archetype> archetypes_;
  // Generics proved only at their instances (ADR 0043): where, which, why.
  struct NotParametric {
    std::string where, generic, why;
  };
  std::vector<NotParametric> notParametric_;
  std::set<std::string> promised_;
  // Each promised concept's name and arguments, for its laws (ADR 0043).
  std::map<std::string, std::pair<std::string, std::vector<Type>>> promisedArgs_;
  std::map<std::string, std::vector<sema::FuncSig *>> promisedFns_;
  std::deque<sema::FuncSig> promisedSigs_;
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
  std::string closureName_;  // the closure type liftLambda makes `apply` for
  // Higher-order functions proved once, by name, and the specialisations
  // each proof discharges (ADR 0044, step 6).
  std::map<std::string, std::string> hofProof_, provedBy_;
  std::map<const Node *, std::vector<std::pair<std::string, BindingPtr>>>
      closureRefs_;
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
  // Module name from ModuleHeader (ADR 0088), for resolving canonical
  // generated theory names inside the defining module.
  std::string moduleName_;
  // Records concrete instantiations of generic types with `with` clauses
  // during `generateWithTypeTheories` discovery (ADR 0088, section 3).
  std::vector<TypeTheoryReq> *discoveredTypeTheories_ = nullptr;
};

}  // namespace

namespace {
mlir::OwningOpRef<mlir::ModuleOp>
generateOnce(const syntax::Node &program, std::string_view filename,
             mlir::MLIRContext &ctx, syntax::Diagnostics &diags,
             const Options &options,
             std::vector<TypeTheoryReq> *discoveredTypeTheories = nullptr);
mlir::OwningOpRef<mlir::ModuleOp>
generateWithTypeTheories(const syntax::Node &program, std::string_view filename,
                         mlir::MLIRContext &ctx, syntax::Diagnostics &diags,
                         const Options &options);
mlir::OwningOpRef<mlir::ModuleOp>
generateInherited(const syntax::Node &programIn, std::string_view filename,
                  mlir::MLIRContext &ctx, syntax::Diagnostics &diags,
                  const Options &options);

// Whether the file claims an interface it declares, so that a definition
// may take its contract from one (ADR 0077).
bool claimsOwnInterface(const syntax::Node &program) {
  bool header = false, iface = false;
  for (const syntax::NodePtr &item : program.kids) {
    header = header || item->kind == NodeKind::ModuleHeader;
    iface = iface || item->kind == NodeKind::Interface;
  }
  return header && iface;
}
}  // namespace

void Options::StaticFootprints::close() {
  footprint = direct;
  writes = directWrites;
  for (bool changed = true; changed;) {
    changed = false;
    for (auto &[f, callees] : calls)
      for (const std::string &c : callees) {
        if (c == f)
          continue;
        if (auto it = footprint.find(c); it != footprint.end()) {
          std::map<std::string, Instance> add = it->second;
          for (auto &[k, i] : add)
            changed |= footprint[f].emplace(k, i).second;
        }
        if (auto it = writes.find(c); it != writes.end()) {
          std::set<std::string> add = it->second;
          for (const std::string &k : add)
            changed |= writes[f].insert(k).second;
        }
      }
  }
}

mlir::OwningOpRef<mlir::ModuleOp> generate(const syntax::Node &programIn,
                                           std::string_view filename,
                                           mlir::MLIRContext &ctx,
                                           syntax::Diagnostics &diags,
                                           const Options &options) {
  loadDialects(ctx);
  // A definition that states no contract takes its interface's (ADR 0077),
  // before anything reads the definition's contract.
  if (!claimsOwnInterface(programIn))
    return generateInherited(programIn, filename, ctx, diags, options);
  syntax::NodePtr inherited = syntax::clone(programIn);
  syntax::inheritInterfaceTypes(*inherited, diags);
  if (diags.hasErrors())
    return nullptr;
  syntax::inheritInterfaceContracts(*inherited, diags);
  if (diags.hasErrors())
    return nullptr;
  return generateInherited(*inherited, filename, ctx, diags, options);
}

namespace {

// A generic type with a `with` theory-building metaprogram clause (ADR 0088,
// section 3), such as `let simd = let (t : type) (k : usize) => type { ... }
// with lanes_theory t k`.
struct WithTypeInfo {
  std::vector<std::string> params;
  std::vector<bool> isValue;
  const Node *withClause = nullptr;
};

std::map<std::string, WithTypeInfo> collectWithTypes(const syntax::Node &prog) {
  std::map<std::string, WithTypeInfo> out;
  for (const syntax::NodePtr &item : prog.kids) {
    if (!sema::isGenericTypeItem(*item))
      continue;
    const Node &lam = *item->kids[3];
    const Node &tv = *lam.kids.back();
    if (tv.kind != NodeKind::TypeValue || tv.kids.size() <= 3)
      continue;
    WithTypeInfo info;
    info.withClause = tv.kids[3].get();
    for (size_t i = 0; i + 1 < lam.kids.size(); ++i) {
      const Node &p = *lam.kids[i];
      info.params.push_back(p.kids[0]->text);
      const Node &annot = *p.kids[1];
      info.isValue.push_back(annot.kids[1]->kind != NodeKind::TypeKind);
    }
    out[item->text] = std::move(info);
  }
  return out;
}

std::string typeTheoryReqKey(const TypeTheoryReq &r) {
  std::string k = r.generic + "<";
  for (size_t i = 0; i < r.args.size(); ++i)
    k += (i ? ", " : "") + r.args[i];
  return k + ">";
}

// Substitutes `params` -> `args` inside a cloned `with` clause call.
void substituteWithArgs(Node &n, const WithTypeInfo &info,
                        const TypeTheoryReq &req) {
  if (n.kind == NodeKind::Name || n.kind == NodeKind::TypeName) {
    for (size_t i = 0; i < info.params.size() && i < req.args.size(); ++i) {
      if (n.text == info.params[i]) {
        if (req.isValue[i]) {
          n.kind = NodeKind::IntLit;
          n.text = req.args[i];
        } else {
          n.kind = NodeKind::Name;
          n.text = req.args[i];
        }
        return;
      }
    }
  }
  for (syntax::NodePtr &k : n.kids)
    substituteWithArgs(*k, info, req);
}

// Finds concrete applications of `with`-carrying generic types directly in the
// AST, so simple uses (`simd f32 4`) expand in a single pass.
void seedStaticTypeTheories(
    const Node &program, const std::map<std::string, WithTypeInfo> &withTypes,
    std::vector<TypeTheoryReq> &reqs, std::set<std::string> &seen) {
  std::set<std::string> knownTypes = {
      "u8",    "u16",   "u32", "u64", "i8",   "i16",  "i32", "i64",
      "usize", "isize", "f32", "f64", "bool", "unit", "int", "real"};
  for (const syntax::NodePtr &item : program.kids)
    if (sema::isTypeItem(*item))
      knownTypes.insert(item->text);

  syntax::preorder(program, [&](const Node &n) {
    if ((n.kind == NodeKind::TypeApp && n.kids.size() > 1 &&
         n.kids[0]->kind == NodeKind::TypeName) ||
        n.kind == NodeKind::TypeInst) {
      std::string head = n.kind == NodeKind::TypeApp ? n.kids[0]->text : n.text;
      auto it = withTypes.find(head);
      if (it != withTypes.end()) {
        size_t start = n.kind == NodeKind::TypeApp ? 1 : 0;
        size_t argc = n.kids.size() - start;
        if (argc == it->second.params.size()) {
          TypeTheoryReq req;
          req.generic = head;
          req.at = n.loc;
          bool ok = true;
          for (size_t i = 0; i < argc; ++i) {
            const Node &a = *n.kids[start + i];
            if (it->second.isValue[i]) {
              if (a.kind != NodeKind::IntLit) {
                ok = false;
                break;
              }
              req.args.push_back(a.text);
              req.isValue.push_back(true);
            } else {
              if ((a.kind != NodeKind::TypeName && a.kind != NodeKind::Name) ||
                  !knownTypes.count(a.text)) {
                ok = false;
                break;
              }
              req.args.push_back(a.text);
              req.isValue.push_back(false);
            }
          }
          if (ok && seen.insert(typeTheoryReqKey(req)).second)
            reqs.push_back(std::move(req));
        }
      }
    }
    return true;
  });
}

mlir::OwningOpRef<mlir::ModuleOp>
generateWithTypeTheories(const syntax::Node &program, std::string_view filename,
                         mlir::MLIRContext &ctx, syntax::Diagnostics &diags,
                         const Options &options) {
  auto withTypes = collectWithTypes(program);
  if (withTypes.empty())
    return generateOnce(program, filename, ctx, diags, options);

  std::vector<TypeTheoryReq> reqs;
  std::set<std::string> seen;
  seedStaticTypeTheories(program, withTypes, reqs, seen);

  for (int iter = 0; iter < 4; ++iter) {
    syntax::NodePtr work = syntax::clone(program);
    if (!reqs.empty()) {
      for (const TypeTheoryReq &req : reqs) {
        auto it = withTypes.find(req.generic);
        if (it == withTypes.end())
          continue;
        syntax::NodePtr call = syntax::clone(*it->second.withClause);
        substituteWithArgs(*call, it->second, req);
        auto th = syntax::makeNode(NodeKind::Theory, req.at, "#type_theory");
        th->flags = "call";
        th->add(std::move(call));
        work->kids.push_back(std::move(th));
      }
      meta::Options metaOpts;
      metaOpts.reexpand = true;
      if (!meta::expand(*work, diags, metaOpts))
        return nullptr;
    }
    std::vector<TypeTheoryReq> discovered;
    syntax::Diagnostics scratch;
    auto module =
        generateOnce(*work, filename, ctx, scratch, options, &discovered);
    bool added = false;
    for (TypeTheoryReq &d : discovered)
      if (seen.insert(typeTheoryReqKey(d)).second) {
        reqs.push_back(std::move(d));
        added = true;
      }
    if (!added) {
      for (const syntax::Diagnostic &d : scratch.errors())
        diags.error(d.loc, d.message);
      return module;
    }
  }
  diags.error(program.loc,
              "generic type 'with' theories did not settle within 4 passes");
  return nullptr;
}

mlir::OwningOpRef<mlir::ModuleOp>
generateInherited(const syntax::Node &programIn, std::string_view filename,
                  mlir::MLIRContext &ctx, syntax::Diagnostics &diags,
                  const Options &options) {
  if (!hasErasedBoxes(programIn))
    return generateWithTypeTheories(programIn, filename, ctx, diags, options);
  // A box over a concept (ADR 0046) becomes its own record and theory. A
  // first pass, with a stand-in for the box, finds the types the module
  // widens to each concept; the second makes `box C` one cache line of the
  // target (the cache-line amendment), with a pack function and thunks for
  // each of those types.
  syntax::NodePtr first = syntax::clone(programIn);
  expandErasedBoxes(*first, options.source, diags);
  if (diags.hasErrors()) return nullptr;
  std::map<std::string, std::vector<std::string>> widened;
  {
    syntax::Diagnostics scratch;
    auto module =
        generateWithTypeTheories(*first, filename, ctx, scratch, options);
    if (scratch.hasErrors() || !module) {
      for (const syntax::Diagnostic &d : scratch.errors())
        diags.error(d.loc, d.message);
      return nullptr;
    }
    for (auto f : module->getOps<mlir::func::FuncOp>()) {
      llvm::StringRef name = f.getSymName();
      // `make_in` also returns its `inout` maker.
      if (!name.ends_with(">") || f.getNumResults() == 0 ||
          (f.getNumResults() != 1 && !name.starts_with("make_in<")))
        continue;
      // `widen` returns the box; `make`, through the lease, a result whose
      // value is the box (the 2026-11-30 amendment).
      RecordType rt;
      size_t open = 0;
      if (name.starts_with("widen<")) {
        rt = mlir::dyn_cast<RecordType>(f.getFunctionType().getResult(0));
        open = 6;
      } else if (name.starts_with("make_in<")) {
        // In a shared allocator (ADR 0120, step 9): a `box_in_C`, whose
        // box is its field `b`; the boxed type is the first argument.
        if (auto r =
                mlir::dyn_cast<RecordType>(f.getFunctionType().getResult(0)))
          for (Type field : r.getFieldTypes())
            if (auto fr = mlir::dyn_cast<RecordType>(field);
                fr && fr.getName().starts_with("box_in_"))
              for (Type inner : fr.getFieldTypes())
                if (auto ir = mlir::dyn_cast<RecordType>(inner);
                    ir && ir.getName().starts_with("box_") &&
                    !ir.getName().starts_with("box_in_"))
                  rt = ir;
        open = 8;
        if (rt) {
          std::string args = name.drop_front(open).drop_back(1).str();
          int depth = 0;
          for (size_t i = 0; i < args.size(); ++i) {
            if (args[i] == '<')
              ++depth;
            if (args[i] == '>')
              --depth;
            if (args[i] == ',' && depth == 0) {
              name = name.take_front(open + i + 1);
              break;
            }
          }
        }
      } else if (name.starts_with("make<")) {
        if (auto r =
                mlir::dyn_cast<RecordType>(f.getFunctionType().getResult(0)))
          for (Type field : r.getFieldTypes())
            if (auto fr = mlir::dyn_cast<RecordType>(field);
                fr && fr.getName().starts_with("box_"))
              rt = fr;
        open = 5;
      }
      if (!rt || !rt.getName().starts_with("box_")) continue;
      std::string t = name.drop_front(open).drop_back(1).str();
      if (t.find_first_of("<>, ") != std::string::npos) {
        diags.error(programIn.loc,
                    "a box over a concept holds named types for now, and '" +
                        t + "' is an instance of a generic one (ADR 0046)");
        return nullptr;
      }
      // box_C: the concept is the name after `box_`.
      std::string c = rt.getName().drop_front(4).str();
      auto &ts = widened[c];
      if (!llvm::is_contained(ts, t)) ts.push_back(t);
    }
  }
  std::map<std::string, std::vector<std::string>> byConcept;
  for (const syntax::NodePtr &item : programIn.kids)
    if (syntax::isConceptItem(*item)) {
      std::string m;
      for (char ch : item->text) m += (ch == '.' ? '_' : ch);
      if (auto w = widened.find(m); w != widened.end())
        byConcept[item->text] = w->second;
    }
  syntax::NodePtr second = syntax::clone(programIn);
  int words = targetModelFor(options.triple) == "arm64_macos" ? 16 : 8;
  expandErasedBoxes(*second, options.source, diags, &byConcept, words);
  if (diags.hasErrors()) return nullptr;
  return generateWithTypeTheories(*second, filename, ctx, diags, options);
}

mlir::OwningOpRef<mlir::ModuleOp>
generateOnce(const syntax::Node &program, std::string_view filename,
             mlir::MLIRContext &ctx, syntax::Diagnostics &diags,
             const Options &options,
             std::vector<TypeTheoryReq> *discoveredTypeTheories) {
  // Region parameters (ADR 0042, step 2) are erased into marks first.
  syntax::NodePtr erased;
  RegionInfo regions;
  if (hasRegions(program)) {
    erased = syntax::clone(program);
    eraseRegions(*erased, diags, regions);
    if (diags.hasErrors()) return nullptr;
  }
  // A program that names `Target` gets the built-in theory and the model
  // of the target it is compiled for (ADR 0049).
  syntax::NodePtr targeted;
  std::map<std::string, std::string> targetOf;
  if (usesTargetTheory(erased ? *erased : program)) {
    targeted = syntax::clone(erased ? *erased : program);
    if (!addTargetTheory(*targeted, options.triple, diags, &targetOf))
      return nullptr;
  }
  // And one that names `Memory` gets RC11 (ADR 0052, section 4).
  if (usesMemoryTheory(targeted ? *targeted : erased ? *erased : program)) {
    if (!targeted)
      targeted = syntax::clone(erased ? *erased : program);
    if (!addMemoryTheory(*targeted, diags))
      return nullptr;
  }
  const syntax::Node &source = targeted ? *targeted
                               : erased ? *erased
                                        : program;
  // Theories (ADR 0036) become ordinary items with qualified names.
  if (hasTheories(source)) {
    syntax::NodePtr flat = syntax::clone(source);
    TheoryInfo info;
    flattenTheories(*flat, diags, &info);
    if (diags.hasErrors()) return nullptr;
    info.targetOf = std::move(targetOf);
    // Trust grants, `import T trusting`, for --trust-report.
    llvm::SmallVector<mlir::Attribute> grants;
    for (const auto &[theory, at] : info.trusting)
      grants.push_back(mlir::StringAttr::get(
          &ctx, theory + " " + std::string(filename) + ":" +
                    std::to_string(at.line) + ":" + std::to_string(at.column)));
    Gen gen(ctx, filename, diags, options);
    gen.setTheoryInfo(std::move(info));
    gen.setTypeTheoryRequests(discoveredTypeTheories);
    gen.setRegionInfo(regions);
    gen.setTrusted(isTrustedFile(program));
    auto module = gen.run(*flat);
    if (module && !grants.empty())
      (*module)->setAttr("pia.trusting", mlir::ArrayAttr::get(&ctx, grants));
    return module;
  }
  Gen gen(ctx, filename, diags, options);
  gen.setTypeTheoryRequests(discoveredTypeTheories);
  gen.setRegionInfo(std::move(regions));
  gen.setTrusted(isTrustedFile(program));
  return gen.run(source);
}
} // namespace

}  // namespace pia::irgen
