#include "codegen/ExecutableContracts.h"

#include <algorithm>
#include <array>
#include <map>
#include <optional>

#include "dialect/ContractDialect.h"
#include "dialect/PiaDialect.h"
#include "support/Cat.h"
#include "transforms/ScalarizeRecords.h"

#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/MemRef/IR/MemRef.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/IRMapping.h"
#include "mlir/Interfaces/SideEffectInterfaces.h"
#include "mlir/Parser/Parser.h"
#include "mlir/Pass/Pass.h"
#include "mlir/Pass/PassRegistry.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/STLExtras.h"

namespace pia::codegen {
namespace {

using llvm::APInt;
using mlir::Block;
using mlir::Location;
using mlir::OpBuilder;
using mlir::Operation;
using mlir::Type;
using mlir::Value;

// A clause's steps: one for each iteration of a quantifier and each call of
// a spec function. A clause that needs more is Unfinished, so that a
// quantifier over a large range does not hang the test.
constexpr int64_t kSteps = int64_t(1) << 26;

// A quantifier with no guard on a side runs over its type's values there,
// when that is not too far to go.
constexpr int64_t kFar = int64_t(1) << 24;

// The checked operations, in core MLIR. `%s` is the state of the clause
// being evaluated: its verdict so far (0 while nothing went wrong), the
// steps it has left, and how deep it is in spec functions. Whatever goes
// wrong first is the verdict, and takes the steps left, which ends every
// loop and recursion.
constexpr llvm::StringLiteral kHelpers = R"mlir(
func.func private @"pia$run$flag"(%bad: i1, %code: i64, %s: memref<3xi64>) {
  scf.if %bad {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %z = arith.constant 0 : i64
    %fuel = memref.load %s[%c1] : memref<3xi64>
    %live = arith.cmpi ne, %fuel, %z : i64
    scf.if %live {
      memref.store %code, %s[%c0] : memref<3xi64>
      memref.store %z, %s[%c1] : memref<3xi64>
    }
  }
  return
}
func.func private @"pia$run$step"(%s: memref<3xi64>) -> i1 {
  %c1 = arith.constant 1 : index
  %z = arith.constant 0 : i64
  %one = arith.constant 1 : i64
  %fuel = memref.load %s[%c1] : memref<3xi64>
  %live = arith.cmpi ne, %fuel, %z : i64
  scf.if %live {
    %last = arith.cmpi eq, %fuel, %one : i64
    %code = arith.constant 4 : i64
    func.call @"pia$run$flag"(%last, %code, %s) : (i1, i64, memref<3xi64>) -> ()
    %left = arith.subi %fuel, %one : i64
    memref.store %left, %s[%c1] : memref<3xi64>
  }
  %now = memref.load %s[%c1] : memref<3xi64>
  %ok = arith.cmpi ne, %now, %z : i64
  return %ok : i1
}
func.func private @"pia$run$enter"(%s: memref<3xi64>) -> i1 {
  %c2 = arith.constant 2 : index
  %one = arith.constant 1 : i64
  %most = arith.constant 10000 : i64
  %code = arith.constant 4 : i64
  %depth = memref.load %s[%c2] : memref<3xi64>
  %deep = arith.cmpi sge, %depth, %most : i64
  func.call @"pia$run$flag"(%deep, %code, %s) : (i1, i64, memref<3xi64>) -> ()
  %next = arith.addi %depth, %one : i64
  memref.store %next, %s[%c2] : memref<3xi64>
  %ok = func.call @"pia$run$step"(%s) : (memref<3xi64>) -> i1
  return %ok : i1
}
func.func private @"pia$run$leave"(%s: memref<3xi64>) {
  %c2 = arith.constant 2 : index
  %one = arith.constant 1 : i64
  %depth = memref.load %s[%c2] : memref<3xi64>
  %next = arith.subi %depth, %one : i64
  memref.store %next, %s[%c2] : memref<3xi64>
  return
}
func.func private @"pia$run$verdict"(%held: i1, %s: memref<3xi64>) -> i32 {
  %c0 = arith.constant 0 : index
  %z = arith.constant 0 : i64
  %code = memref.load %s[%c0] : memref<3xi64>
  %wrong = arith.cmpi ne, %code, %z : i64
  %h = arith.extui %held : i1 to i64
  %v = arith.select %wrong, %code, %h : i64
  %r = arith.trunci %v : i64 to i32
  return %r : i32
}
func.func private @"pia$run$add"(%a: i128, %b: i128, %s: memref<3xi64>) -> i128 {
  %z = arith.constant 0 : i128
  %code = arith.constant 2 : i64
  %r = arith.addi %a, %b : i128
  %x = arith.xori %a, %r : i128
  %y = arith.xori %b, %r : i128
  %n = arith.andi %x, %y : i128
  %bad = arith.cmpi slt, %n, %z : i128
  func.call @"pia$run$flag"(%bad, %code, %s) : (i1, i64, memref<3xi64>) -> ()
  return %r : i128
}
func.func private @"pia$run$sub"(%a: i128, %b: i128, %s: memref<3xi64>) -> i128 {
  %z = arith.constant 0 : i128
  %code = arith.constant 2 : i64
  %r = arith.subi %a, %b : i128
  %x = arith.xori %a, %b : i128
  %y = arith.xori %a, %r : i128
  %n = arith.andi %x, %y : i128
  %bad = arith.cmpi slt, %n, %z : i128
  func.call @"pia$run$flag"(%bad, %code, %s) : (i1, i64, memref<3xi64>) -> ()
  return %r : i128
}
func.func private @"pia$run$mul"(%a: i128, %b: i128, %s: memref<3xi64>) -> i128 {
  %w = arith.constant 127 : i128
  %code = arith.constant 2 : i64
  %lo, %hi = arith.mulsi_extended %a, %b : i128
  %sign = arith.shrsi %lo, %w : i128
  %bad = arith.cmpi ne, %hi, %sign : i128
  func.call @"pia$run$flag"(%bad, %code, %s) : (i1, i64, memref<3xi64>) -> ()
  return %lo : i128
}
func.func private @"pia$run$divisor"(%a: i128, %b: i128, %s: memref<3xi64>) -> i128 {
  %z = arith.constant 0 : i128
  %one = arith.constant 1 : i128
  %minus = arith.constant -1 : i128
  %least = arith.constant -170141183460469231731687303715884105728 : i128
  %undefined = arith.constant 3 : i64
  %overflow = arith.constant 2 : i64
  %zero = arith.cmpi eq, %b, %z : i128
  func.call @"pia$run$flag"(%zero, %undefined, %s) : (i1, i64, memref<3xi64>) -> ()
  %l = arith.cmpi eq, %a, %least : i128
  %m = arith.cmpi eq, %b, %minus : i128
  %over = arith.andi %l, %m : i1
  func.call @"pia$run$flag"(%over, %overflow, %s) : (i1, i64, memref<3xi64>) -> ()
  %bad = arith.ori %zero, %over : i1
  %r = arith.select %bad, %one, %b : i128
  return %r : i128
}
func.func private @"pia$run$div"(%a: i128, %b: i128, %s: memref<3xi64>) -> i128 {
  %d = func.call @"pia$run$divisor"(%a, %b, %s) : (i128, i128, memref<3xi64>) -> i128
  %r = arith.divsi %a, %d : i128
  return %r : i128
}
func.func private @"pia$run$rem"(%a: i128, %b: i128, %s: memref<3xi64>) -> i128 {
  %d = func.call @"pia$run$divisor"(%a, %b, %s) : (i128, i128, memref<3xi64>) -> i128
  %r = arith.remsi %a, %d : i128
  return %r : i128
}
func.func private @"pia$run$shl"(%a: i128, %b: i128, %s: memref<3xi64>) -> i128 {
  %z = arith.constant 0 : i128
  %one = arith.constant 1 : i128
  %most = arith.constant 126 : i128
  %undefined = arith.constant 3 : i64
  %overflow = arith.constant 2 : i64
  %neg = arith.cmpi slt, %b, %z : i128
  func.call @"pia$run$flag"(%neg, %undefined, %s) : (i1, i64, memref<3xi64>) -> ()
  %big = arith.cmpi sgt, %b, %most : i128
  %some = arith.cmpi ne, %a, %z : i128
  %over = arith.andi %big, %some : i1
  func.call @"pia$run$flag"(%over, %overflow, %s) : (i1, i64, memref<3xi64>) -> ()
  %out = arith.ori %neg, %big : i1
  %by = arith.select %out, %z, %b : i128
  %p = arith.shli %one, %by : i128
  %r = func.call @"pia$run$mul"(%a, %p, %s) : (i128, i128, memref<3xi64>) -> i128
  return %r : i128
}
func.func private @"pia$run$shr"(%a: i128, %b: i128, %s: memref<3xi64>) -> i128 {
  %z = arith.constant 0 : i128
  %most = arith.constant 127 : i128
  %undefined = arith.constant 3 : i64
  %neg = arith.cmpi slt, %b, %z : i128
  func.call @"pia$run$flag"(%neg, %undefined, %s) : (i1, i64, memref<3xi64>) -> ()
  %low = arith.select %neg, %z, %b : i128
  %by = arith.minsi %low, %most : i128
  %r = arith.shrsi %a, %by : i128
  return %r : i128
}
func.func private @"pia$run$floormod"(%a: i128, %n: i128) -> i128 {
  %z = arith.constant 0 : i128
  %m = arith.remsi %a, %n : i128
  %neg = arith.cmpi slt, %m, %z : i128
  %up = arith.addi %m, %n : i128
  %r = arith.select %neg, %up, %m : i128
  return %r : i128
}
)mlir";

template <typename OpTy, typename... Args>
OpTy make(OpBuilder &b, Location loc, Args &&...args) {
  return OpTy::create(b, loc, std::forward<Args>(args)...);
}

bool isInt(Type t) { return mlir::isa<IntType, UnboundedIntType>(t); }
bool isBuffer(Type t) { return mlir::isa<ArrayType, SliceType>(t); }

mlir::IntegerType wide(mlir::MLIRContext *ctx) {
  return mlir::IntegerType::get(ctx, 128);
}

mlir::MemRefType stateType(mlir::MLIRContext *ctx) {
  return mlir::MemRefType::get({3}, mlir::IntegerType::get(ctx, 64));
}

// The operands of `!v`, which IRGen writes `v ^ true`.
Value negated(Value v) {
  auto x = v.getDefiningOp<mlir::arith::XOrIOp>();
  if (!x)
    return {};
  auto c = x.getRhs().getDefiningOp<mlir::arith::ConstantOp>();
  auto t =
      c ? mlir::dyn_cast<mlir::IntegerAttr>(c.getValue()) : mlir::IntegerAttr();
  return t && t.getType().isInteger(1) && t.getValue().isOne() ? x.getLhs()
                                                               : Value();
}

// `v` without the conversions that keep its value in a contract.
Value unconverted(Value v) {
  while (true) {
    if (auto c = v.getDefiningOp<ConvertOp>();
        c && c.getOverflow() == OverflowMode::proof)
      v = c.getInput();
    else if (auto c = v.getDefiningOp<ExactConvertOp>())
      v = c.getInput();
    else
      return v;
  }
}

// Whether `v` is computed from `x`.
bool readsValue(Value v, Value x) {
  if (v == x)
    return true;
  Operation *op = v.getDefiningOp();
  if (!op || !x.getParentRegion()->isAncestor(op->getParentRegion()))
    return false;
  if (op->getNumRegions() > 0)
    return true; // not worth a look inside: it is no simple bound
  return llvm::any_of(op->getOperands(),
                      [&](Value o) { return readsValue(o, x); });
}

// A guard of a quantifier's variable x: `x pred bound`.
struct Bound {
  CmpPredicate pred;
  Value value;
};

CmpPredicate swapped(CmpPredicate p) {
  switch (p) {
  case CmpPredicate::lt:
    return CmpPredicate::gt;
  case CmpPredicate::le:
    return CmpPredicate::ge;
  case CmpPredicate::gt:
    return CmpPredicate::lt;
  case CmpPredicate::ge:
    return CmpPredicate::le;
  case CmpPredicate::eq:
  case CmpPredicate::ne:
    return p;
  }
  return p;
}

// The bounds on x that the conjuncts of `guard` give.
void boundsIn(Value guard, Value x, llvm::SmallVectorImpl<Bound> &out) {
  if (auto a = guard.getDefiningOp<mlir::arith::AndIOp>()) {
    boundsIn(a.getLhs(), x, out);
    boundsIn(a.getRhs(), x, out);
    return;
  }
  Value l, r;
  CmpPredicate p;
  if (auto c = guard.getDefiningOp<CmpOp>()) {
    l = c.getLhs(), r = c.getRhs(), p = c.getPredicate();
  } else if (auto c = guard.getDefiningOp<ExactCmpOp>()) {
    l = c.getLhs(), r = c.getRhs(), p = c.getPredicate();
  } else {
    return;
  }
  if (unconverted(l) == x && !readsValue(r, x))
    out.push_back({p, r});
  else if (unconverted(r) == x && !readsValue(l, x))
    out.push_back({swapped(p), l});
}

// The bounds outside which the body of a quantifier over x cannot matter: a
// `forall`'s hypotheses, `g ==> h ==> p`, or an `exists`'s conjuncts.
void quantifierBounds(Value body, bool isForall, Value x,
                      llvm::SmallVectorImpl<Bound> &out) {
  if (!isForall) {
    boundsIn(body, x, out);
    return;
  }
  while (auto o = body.getDefiningOp<mlir::arith::OrIOp>()) {
    Value guard = negated(o.getLhs());
    if (!guard)
      return;
    boundsIn(guard, x, out);
    body = o.getRhs();
  }
}

// Compiles the checks of one module.
class Compiler {
public:
  Compiler(mlir::ModuleOp module, ExecutedContracts &out)
      : module_(module), out_(out), symbols_(module), b_(module.getContext()),
        wide_(wide(module.getContext())) {}

  mlir::LogicalResult run() {
    llvm::SmallVector<mlir::func::FuncOp> checked;
    for (auto f : module_.getOps<mlir::func::FuncOp>()) {
      bool any = false;
      f.walk([&](Operation *op) {
        any |=
            mlir::isa<contract::CheckOp, contract::HoldsOp, contract::ShowOp>(
                op);
      });
      if (any)
        checked.push_back(f);
    }
    if (checked.empty())
      return mlir::success();
    if (mlir::failed(addHelpers()))
      return mlir::failure();
    for (mlir::func::FuncOp f : checked)
      check(f);
    return mlir::success();
  }

private:
  mlir::LogicalResult addHelpers() {
    mlir::OwningOpRef<mlir::ModuleOp> helpers =
        mlir::parseSourceString<mlir::ModuleOp>(kHelpers, module_.getContext());
    if (!helpers)
      return module_.emitError("internal error: the helpers of executable "
                               "contracts do not parse");
    for (Operation &op : llvm::make_early_inc_range(*helpers->getBody())) {
      op.remove();
      module_.getBody()->push_back(&op);
    }
    Type i32 = b_.getI32Type();
    b_.setInsertionPointToEnd(module_.getBody());
    declare("pia_test_clause", {i32, i32});
    return mlir::success();
  }

  // A function of the harness's, in C.
  void declare(llvm::StringRef name, llvm::ArrayRef<Type> in) {
    if (module_.lookupSymbol(name))
      return;
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToEnd(module_.getBody());
    auto f = make<mlir::func::FuncOp>(b_, module_.getLoc(), name,
                                      b_.getFunctionType(in, {}));
    f.setPrivate();
    f->setAttr("pia.c", b_.getUnitAttr());
  }

  //===--------------------------------------------------------------------===//
  // A function's checks
  //===--------------------------------------------------------------------===//

  void check(mlir::func::FuncOp f) {
    checked_ = f;
    contractOnly_.clear();
    snapshots_.clear();
    llvm::SmallVector<contract::CheckOp> checks;
    f.walk([&](contract::CheckOp c) { checks.push_back(c); });
    b_.setInsertionPointToStart(&f.getBody().front());
    Value state = make<mlir::memref::AllocaOp>(b_, f.getLoc(),
                                               stateType(module_.getContext()));
    unsigned clause = 0;
    for (contract::CheckOp c : checks) {
      llvm::SmallVector<Value> parts;
      split(c.getPredicate(), parts);
      for (Value p : parts)
        checkClause(c, p, clause++, state);
    }
    if (!checks.empty()) {
      clause = checkResults(f, clause);
      out_.clauses[f.getSymName().str()] = clause;
    }
    llvm::SmallVector<contract::HoldsOp> tests;
    f.walk([&](contract::HoldsOp h) { tests.push_back(h); });
    for (contract::HoldsOp h : tests)
      test(h, clause++, state);
    llvm::SmallVector<contract::ShowOp> shows;
    f.walk([&](contract::ShowOp s) { shows.push_back(s); });
    for (contract::ShowOp s : shows) {
      b_.setInsertionPoint(s);
      write(s.getLoc(), cat(s.getLabel().str(), " = "));
      variants_ = s.getVariantsAttr();
      show(s.getLoc(), s.getType(), s.getValues());
      write(s.getLoc(), "\n");
      s.erase();
    }
    checked_ = {};
  }

  // A `pia_contract.holds` as code: true when the predicate held, and false
  // when it did not or had no verdict. One with no code is false, and
  // listed.
  void test(contract::HoldsOp at, unsigned clause, Value state) {
    Location l = at.getLoc();
    b_.setInsertionPoint(at);
    auto region =
        make<mlir::scf::IfOp>(b_, l, mlir::TypeRange{b_.getI1Type()},
                              constantBool(l, true), /*withElse=*/true);
    b_.setInsertionPointToStart(region.elseBlock());
    make<mlir::scf::YieldOp>(b_, l, constantBool(l, false));
    b_.setInsertionPointToStart(region.thenBlock());
    size_t made = made_.size();
    Value verdict = verdictOf(l, at.getPredicate(), state);
    if (!verdict) {
      out_.notRunnable.push_back({checked_.getSymName().str(), clause, why_});
      dropFrom(made);
      region.erase();
      b_.setInsertionPoint(at);
      at.getResult().replaceAllUsesWith(constantBool(l, false));
      at.erase();
      return;
    }
    Value holds = make<mlir::arith::ConstantIntOp>(
        b_, l, static_cast<int64_t>(Verdict::Holds), 32);
    make<mlir::scf::YieldOp>(
        b_, l, cmp(l, mlir::arith::CmpIPredicate::eq, verdict, holds));
    at.getResult().replaceAllUsesWith(region.getResult(0));
    at.erase();
  }

  //===--------------------------------------------------------------------===//
  // Values shown
  //===--------------------------------------------------------------------===//

  // The constructors of the variants in the value being shown.
  mlir::DictionaryAttr variants_;

  void write(Location l, llvm::StringRef text) {
    Type i32 = b_.getI32Type();
    declare("pia_test_char", {i32});
    for (unsigned char c : text.bytes()) {
      Value v = make<mlir::arith::ConstantIntOp>(b_, l, c, 32);
      make<mlir::func::CallOp>(b_, l, "pia_test_char", mlir::TypeRange{},
                               mlir::ValueRange{v});
    }
  }

  // Writes a record of type `r` as Pia writes it, with `field` for the value
  // of its i-th field. A distinct type is a record of one `raw#` field (ADR
  // 0064), written as it is made, `length 5`, so `field` is told that the
  // type is applied to it.
  void showFields(Location l, RecordType r,
                  llvm::function_ref<void(unsigned i, bool applied)> field,
                  bool applied) {
    if (r.getFieldNames().size() == 1 &&
        r.getFieldNames()[0].getValue().starts_with("raw#")) {
      write(l,
            cat(applied ? "(" : "", r.getName().split('<').first.str(), " "));
      field(0, /*applied=*/true);
      if (applied)
        write(l, ")");
      return;
    }
    write(l, "{ ");
    for (auto [i, name] : llvm::enumerate(r.getFieldNames())) {
      write(l, cat(i ? "; " : "", name.getValue().str(), " = "));
      field(i, /*applied=*/false);
    }
    write(l, " }");
  }

  // Writes a variant as its constructor and the payload it is applied to,
  // `Circle 5`, in parentheses when it is an argument itself. `tag` is the
  // constructor's position, and `payload` writes what a constructor that
  // `carries` one is applied to.
  void showVariant(Location l, Value tag, mlir::ArrayAttr ctors,
                   llvm::function_ref<bool(llvm::StringRef ctor)> carries,
                   llvm::function_ref<void(llvm::StringRef ctor)> payload,
                   bool applied) {
    for (auto [i, attr] : llvm::enumerate(ctors)) {
      std::string name = mlir::cast<mlir::StringAttr>(attr).getValue().str();
      Value here = cmp(l, mlir::arith::CmpIPredicate::eq, tag,
                       make<mlir::arith::ConstantIntOp>(b_, l, i, 64));
      auto one = make<mlir::scf::IfOp>(b_, l, here, /*withElse=*/false);
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointToStart(one.thenBlock());
      if (!carries(name)) {
        write(l, name);
        continue;
      }
      write(l, cat(applied ? "(" : "", name, " "));
      payload(name);
      if (applied)
        write(l, ")");
    }
  }

  // An integer of the dialect as an i64.
  Value asI64(Location l, Value v) {
    return make<mlir::arith::TruncIOp>(b_, l, b_.getI64Type(),
                                       make<WidenOp>(b_, l, wide_, v));
  }

  // Writes a recursive value (ADR 0047) through a function of its type,
  // since it holds more of them.
  void showRec(Location l, RecType t, Value v, bool applied) {
    std::string name =
        cat("pia$show$", t.getName().str(), applied ? "$applied" : "");
    auto f = module_.lookupSymbol<mlir::func::FuncOp>(name);
    if (!f) {
      DatatypeOp type;
      for (DatatypeOp d : module_.getOps<DatatypeOp>())
        if (d.getSymName() == t.getName())
          type = d;
      if (!type) {
        write(l, "...");
        return;
      }
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointToEnd(module_.getBody());
      f = make<mlir::func::FuncOp>(b_, l, name, b_.getFunctionType({t}, {}));
      f.setPrivate();
      Block *entry = f.addEntryBlock();
      b_.setInsertionPointToStart(entry);
      Value whole = entry->getArgument(0);
      size_t n = type.getCtors().size();
      Type tag =
          IntType::get(b_.getContext(), APInt(128, 0), APInt(128, n - 1));
      auto payloadOf = [&](llvm::StringRef ctor) {
        std::optional<unsigned> at = type.tagOf(ctor);
        return at ? type.payloadOf(*at) : Type();
      };
      showVariant(
          l, asI64(l, make<RecTagOp>(b_, l, tag, whole)), type.getCtors(),
          [&](llvm::StringRef ctor) { return bool(payloadOf(ctor)); },
          [&](llvm::StringRef ctor) {
            Type p = payloadOf(ctor);
            llvm::SmallVector<Type> leaves;
            transforms::recordLeaves(p, leaves);
            auto held = make<RecPayloadOp>(b_, l, leaves, whole,
                                           b_.getStringAttr(ctor));
            show(l, p, held.getResults(), /*applied=*/true);
          },
          applied);
      make<mlir::func::ReturnOp>(b_, l);
    }
    make<mlir::func::CallOp>(b_, l, f, mlir::ValueRange{v});
  }

  // Writes `box (v)` for the value v in the first place of a lease's slot,
  // whose leaves are given. False when it is not laid out so.
  bool showSlot(Location l, RecordType lease, mlir::ValueRange leaves,
                bool applied) {
    size_t at = 0;
    for (auto [name, type] :
         llvm::zip(lease.getFieldNames(), lease.getFieldTypes())) {
      llvm::SmallVector<Type> own;
      transforms::recordLeaves(type, own);
      if (name.getValue() != "slot") {
        at += own.size();
        continue;
      }
      auto slot = mlir::dyn_cast<SliceType>(type);
      if (!slot || at + own.size() > leaves.size())
        return false;
      Value first = make<mlir::arith::ConstantIndexOp>(b_, l, 0);
      llvm::SmallVector<Type> parts;
      transforms::recordLeaves(slot.getElementType(), parts);
      if (parts.size() != own.size())
        return false;
      llvm::SmallVector<Value> held;
      held.reserve(parts.size());
      for (auto [i, part] : llvm::enumerate(parts))
        held.push_back(make<LoadOp>(b_, l, part, leaves[at + i], first));
      write(l, applied ? "(box (" : "box (");
      show(l, slot.getElementType(), held);
      write(l, applied ? "))" : ")");
      return true;
    }
    return false;
  }

  // Writes a value of type `t` as Pia writes it. `leaves` is the value, or
  // its fields once records are scalarized (transforms::recordLeaves). A
  // negative number that a distinct type is applied to, `length (-5)`, needs
  // its parentheses.
  void show(Location l, Type t, mlir::ValueRange leaves, bool applied = false) {
    Type i32 = b_.getI32Type(), i64 = b_.getI64Type();
    llvm::SmallVector<Type> parts;
    transforms::recordLeaves(t, parts);
    auto r = mlir::dyn_cast<RecordType>(t);
    bool whole = r && leaves.size() == 1 && leaves.front().getType() == t;
    if (!whole && (leaves.size() != parts.size() || leaves.empty())) {
      write(l, "...");
      return;
    }
    if (r) {
      // Each field's leaves, or the field itself before records are
      // scalarized.
      llvm::SmallVector<llvm::SmallVector<Value>> fields;
      size_t at = 0;
      for (auto [name, type] :
           llvm::zip(r.getFieldNames(), r.getFieldTypes())) {
        if (whole) {
          fields.push_back(
              {make<FieldOp>(b_, l, type, leaves.front(), name).getResult()});
          continue;
        }
        llvm::SmallVector<Type> own;
        transforms::recordLeaves(type, own);
        fields.emplace_back(leaves.slice(at, own.size()));
        at += own.size();
      }
      auto field = [&](unsigned i, bool of) {
        show(l, r.getFieldTypes()[i], fields[i], of);
      };
      // A box is what it holds. Its slot is the one buffer in it.
      if (r.getName().starts_with("Pia.Mem.Box.box<")) {
        if (std::optional<unsigned> lease = r.fieldIndex("l"))
          if (auto of = mlir::dyn_cast<RecordType>(r.getFieldTypes()[*lease]);
              of && !whole && showSlot(l, of, fields[*lease], applied))
            return;
      }
      auto names = variants_ ? variants_.getAs<mlir::ArrayAttr>(r.getName())
                             : mlir::ArrayAttr();
      if (!names) {
        showFields(l, r, field, applied);
        return;
      }
      // The tag, and a field for each payload by its constructor's name.
      showVariant(
          l, asI64(l, fields[0].front()), names,
          [&](llvm::StringRef ctor) { return r.fieldIndex(ctor).has_value(); },
          [&](llvm::StringRef ctor) {
            field(*r.fieldIndex(ctor), /*of=*/true);
          },
          applied);
      return;
    }
    Value v = leaves.front();
    if (isBuffer(t)) {
      write(l, "[");
      Value n = make<LenOp>(b_, l, b_.getIndexType(), v);
      Value zero = make<mlir::arith::ConstantIndexOp>(b_, l, 0);
      Value one = make<mlir::arith::ConstantIndexOp>(b_, l, 1);
      auto loop = make<mlir::scf::ForOp>(b_, l, zero, n, one);
      {
        OpBuilder::InsertionGuard guard(b_);
        b_.setInsertionPointToStart(loop.getBody());
        Value i = loop.getInductionVar();
        Value more = cmp(l, mlir::arith::CmpIPredicate::ne, i, zero);
        auto next = make<mlir::scf::IfOp>(b_, l, more, /*withElse=*/false);
        {
          OpBuilder::InsertionGuard inner(b_);
          b_.setInsertionPointToStart(next.thenBlock());
          write(l, "; ");
        }
        Type e = mlir::isa<ArrayType>(t)
                     ? mlir::cast<ArrayType>(t).getElementType()
                     : mlir::cast<SliceType>(t).getElementType();
        // A buffer of records is a buffer for each field.
        llvm::SmallVector<Type> fields;
        transforms::recordLeaves(e, fields);
        if (fields.size() != leaves.size()) {
          write(l, "...");
        } else {
          llvm::SmallVector<Value> element;
          for (auto [buffer, type] : llvm::zip(leaves, fields))
            element.push_back(make<LoadOp>(b_, l, type, buffer, i));
          show(l, e, element);
        }
      }
      write(l, "]");
      return;
    }
    if (auto rec = mlir::dyn_cast<RecType>(t)) {
      showRec(l, rec, v, applied);
      return;
    }
    if (auto f = mlir::dyn_cast<mlir::FloatType>(t); f && f.getWidth() <= 64) {
      Type f64 = b_.getF64Type();
      if (f.getWidth() < 64)
        v = make<mlir::arith::ExtFOp>(b_, l, f64, v,
                                      mlir::arith::FastMathFlagsAttr());
      // Its width, or that negated when something is applied to it.
      int64_t width = f.getWidth();
      Value how =
          make<mlir::arith::ConstantIntOp>(b_, l, applied ? -width : width, 32);
      declare("pia_test_float", {f64, i32});
      make<mlir::func::CallOp>(b_, l, "pia_test_float", mlir::TypeRange{},
                               mlir::ValueRange{v, how});
      return;
    }
    // 0 an unsigned integer, 1 a signed one, 2 a bool, 3 a signed one that
    // a type is applied to.
    int64_t form = 0;
    if (auto i = mlir::dyn_cast<IntType>(t)) {
      form = i.getLo().isNegative() ? (applied ? 3 : 1) : 0;
      v = asI64(l, v);
    } else if (t.isInteger(1)) {
      form = 2;
      v = make<mlir::arith::ExtUIOp>(b_, l, i64, v);
    } else {
      write(l, "...");
      return;
    }
    declare("pia_test_int", {i64, i32});
    Value how = make<mlir::arith::ConstantIntOp>(b_, l, form, 32);
    make<mlir::func::CallOp>(b_, l, "pia_test_int", mlir::TypeRange{},
                             mlir::ValueRange{v, how});
  }

  // Evaluates `p` from a fresh state, and gives its verdict as an i32, or
  // null, with the reason in why_, when it has no code.
  Value verdictOf(Location l, Value p, Value state) {
    // Named, since a list made in the loop's header is gone in its body.
    const std::array<int64_t, 3> fresh = {0, kSteps, 0};
    for (auto [i, v] : llvm::enumerate(fresh))
      make<mlir::memref::StoreOp>(
          b_, l, make<mlir::arith::ConstantIntOp>(b_, l, v, 64), state,
          Value(make<mlir::arith::ConstantIndexOp>(b_, l, i)));
    state_ = state;
    why_.clear();
    scopes_.clear();
    scopes_.emplace_back();
    Value held = eval(p, false);
    if (!held)
      return {};
    return make<mlir::func::CallOp>(b_, l, "pia$run$verdict",
                                    mlir::TypeRange{b_.getI32Type()},
                                    mlir::ValueRange{held, state_})
        .getResult(0);
  }

  // The conjuncts of a predicate, each checked on its own: one that cannot
  // run, or overflows, takes nothing from the rest.
  static void split(Value v, llvm::SmallVectorImpl<Value> &out) {
    auto a = v.getDefiningOp<mlir::arith::AndIOp>();
    if (!a) {
      out.push_back(v);
      return;
    }
    split(a.getLhs(), out);
    split(a.getRhs(), out);
  }

  void checkClause(contract::CheckOp at, Value p, unsigned clause,
                   Value state) {
    Location l = at.getLoc();
    b_.setInsertionPoint(at);
    // One region holds all a clause makes, so that a clause found to have
    // no code goes whole.
    Value yes = constantBool(l, true);
    auto region = make<mlir::scf::IfOp>(b_, l, yes, /*withElse=*/false);
    b_.setInsertionPoint(region.thenBlock()->getTerminator());
    size_t made = made_.size();
    Value verdict = verdictOf(l, p, state);
    if (!verdict) {
      out_.notRunnable.push_back({checked_.getSymName().str(), clause, why_});
      region.erase();
      dropFrom(made);
      return;
    }
    Value number = make<mlir::arith::ConstantIntOp>(b_, l, clause, 32);
    make<mlir::func::CallOp>(b_, l, "pia_test_clause", mlir::TypeRange{},
                             mlir::ValueRange{number, verdict});
  }

  // A result's type is part of the contract, and an extern can return a
  // value outside it: 200 for an `int{0..9}`, which is stored in a byte. One
  // clause for each result whose type is narrower than its storage. Returns
  // the next clause's number.
  unsigned checkResults(mlir::func::FuncOp f, unsigned clause) {
    llvm::SmallVector<mlir::func::ReturnOp> returns;
    f.walk([&](mlir::func::ReturnOp r) { returns.push_back(r); });
    for (auto [i, type] : llvm::enumerate(f.getResultTypes())) {
      auto t = mlir::dyn_cast<IntType>(type);
      if (!t)
        continue;
      unsigned width = t.getStorageWidth();
      bool isSigned = t.getLo().isNegative();
      APInt least =
          isSigned ? APInt::getSignedMinValue(width).sext(128) : APInt(128, 0);
      APInt most = isSigned ? APInt::getSignedMaxValue(width).sext(128)
                            : APInt::getMaxValue(width).zext(128);
      if (t.getLo().sextOrTrunc(128) == least &&
          t.getHi().sextOrTrunc(128) == most)
        continue;
      for (mlir::func::ReturnOp r : returns) {
        Location l = r.getLoc();
        b_.setInsertionPoint(r);
        Value v = make<WidenOp>(b_, l, wide_, r.getOperand(i));
        Value verdict = make<mlir::arith::SelectOp>(
            b_, l, outside(l, v, t),
            make<mlir::arith::ConstantIntOp>(
                b_, l, static_cast<int64_t>(Verdict::Broken), 32),
            make<mlir::arith::ConstantIntOp>(
                b_, l, static_cast<int64_t>(Verdict::Holds), 32));
        Value number = make<mlir::arith::ConstantIntOp>(b_, l, clause, 32);
        make<mlir::func::CallOp>(b_, l, "pia_test_clause", mlir::TypeRange{},
                                 mlir::ValueRange{number, verdict});
      }
      ++clause;
    }
    return clause;
  }

  //===--------------------------------------------------------------------===//
  // Values
  //===--------------------------------------------------------------------===//

  // The type a contract's value of type `t` has in code, or null.
  Type runType(Type t) {
    if (isInt(t) || t.isIndex())
      return wide_;
    if (t.isInteger(1) || mlir::isa<mlir::FloatType, RecType>(t) || isBuffer(t))
      return t;
    return {};
  }

  Value fail(std::string why) {
    if (why_.empty())
      why_ = std::move(why);
    return {};
  }

  Value failType(Type t) {
    if (mlir::isa<RealType>(t))
      return fail("it computes with real numbers, which have no run-time "
                  "value");
    if (mlir::isa<SortType>(t))
      return fail("it reads a value of a theory's sort, which has no "
                  "run-time value");
    return fail("it reads a value whose type has no run-time check yet");
  }

  Value constantInt(Location l, const APInt &v) {
    return make<mlir::arith::ConstantOp>(
        b_, l, wide_, b_.getIntegerAttr(wide_, v.sextOrTrunc(128)));
  }
  Value constantInt(Location l, int64_t v) {
    return constantInt(l, APInt(128, v, /*isSigned=*/true));
  }
  Value constantBool(Location l, bool v) {
    return make<mlir::arith::ConstantIntOp>(b_, l, v, 1);
  }

  // What stands for a value of type `t` that was never computed, because
  // the clause is already undecided. Null when nothing can.
  Value nothing(Location l, Type t) {
    Type r = runType(t);
    if (!r || !mlir::isa<mlir::IntegerType, mlir::FloatType>(r))
      return {};
    return make<mlir::arith::ConstantOp>(b_, l, r, b_.getZeroAttr(r));
  }

  Value cmp(Location l, mlir::arith::CmpIPredicate p, Value a, Value b) {
    return make<mlir::arith::CmpIOp>(b_, l, p, a, b);
  }
  Value either(Location l, Value a, Value b) {
    return make<mlir::arith::OrIOp>(b_, l, a, b);
  }

  void flag(Location l, Value bad, Verdict v) {
    Value code =
        make<mlir::arith::ConstantIntOp>(b_, l, static_cast<int64_t>(v), 64);
    make<mlir::func::CallOp>(b_, l, "pia$run$flag", mlir::TypeRange{},
                             mlir::ValueRange{bad, code, state_});
  }

  Value helper(Location l, llvm::StringRef name, Value a, Value b) {
    return make<mlir::func::CallOp>(b_, l, cat("pia$run$", name),
                                    mlir::TypeRange{wide_},
                                    mlir::ValueRange{a, b, state_})
        .getResult(0);
  }

  Value steps(Location l, llvm::StringRef name) {
    return make<mlir::func::CallOp>(b_, l, cat("pia$run$", name),
                                    mlir::TypeRange{b_.getI1Type()},
                                    mlir::ValueRange{state_})
        .getResult(0);
  }

  // Whether `v` lies outside `t`.
  Value outside(Location l, Value v, IntType t) {
    using P = mlir::arith::CmpIPredicate;
    return either(l, cmp(l, P::slt, v, constantInt(l, t.getLo())),
                  cmp(l, P::sgt, v, constantInt(l, t.getHi())));
  }

  // A value that code computed, as a contract holds it.
  Value fromCode(Location l, Value v) {
    Type t = v.getType();
    if (mlir::isa<IntType>(t))
      return make<WidenOp>(b_, l, wide_, v);
    if (t.isIndex())
      return make<mlir::arith::IndexCastUIOp>(b_, l, wide_, v);
    if (mlir::isa<UnboundedIntType>(t))
      return fail("it reads spec-only state, which a compiled program does "
                  "not keep");
    return runType(t) ? v : failType(t);
  }

  // A contract's value as code of type `t` takes it. One that `t` does not
  // hold leaves the clause undefined.
  Value toCode(Location l, Value v, Type t) {
    if (t.isIndex())
      return make<mlir::arith::IndexCastOp>(b_, l, t, v);
    auto i = mlir::dyn_cast<IntType>(t);
    if (!i)
      return v;
    Value bad = outside(l, v, i);
    flag(l, bad, Verdict::Undefined);
    Value in =
        make<mlir::arith::SelectOp>(b_, l, bad, constantInt(l, i.getLo()), v);
    return make<NarrowOp>(b_, l, t, in);
  }

  // `compute` where `cond` holds, and nothing's value elsewhere.
  Value guarded(Location l, Value cond, Type t,
                llvm::function_ref<Value()> compute) {
    Type r = runType(t);
    if (!r)
      return failType(t);
    auto choice = make<mlir::scf::IfOp>(b_, l, mlir::TypeRange{r}, cond,
                                        /*withElse=*/true);
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToStart(choice.thenBlock());
    Value v = inScope(compute);
    if (!v)
      return {};
    make<mlir::scf::YieldOp>(b_, l, v);
    b_.setInsertionPointToStart(choice.elseBlock());
    Value none = nothing(l, t);
    if (!none)
      return fail("it reads a value that may not exist, of a type with no "
                  "run-time check yet");
    make<mlir::scf::YieldOp>(b_, l, none);
    return choice.getResult(0);
  }

  // What `compute` evaluates in a region is not there after it.
  Value inScope(llvm::function_ref<Value()> compute) {
    scopes_.emplace_back();
    Value v = compute();
    scopes_.pop_back();
    return v;
  }

  // `cond ? a : b`, each side evaluated only when it is the answer.
  Value choose(Location l, Value cond, Type t, llvm::function_ref<Value()> a,
               llvm::function_ref<Value()> b) {
    Type r = runType(t);
    if (!r)
      return failType(t);
    auto choice = make<mlir::scf::IfOp>(b_, l, mlir::TypeRange{r}, cond,
                                        /*withElse=*/true);
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToStart(choice.thenBlock());
    Value x = inScope(a);
    if (!x)
      return {};
    make<mlir::scf::YieldOp>(b_, l, x);
    b_.setInsertionPointToStart(choice.elseBlock());
    Value y = inScope(b);
    if (!y)
      return {};
    make<mlir::scf::YieldOp>(b_, l, y);
    return choice.getResult(0);
  }

  //===--------------------------------------------------------------------===//
  // Evaluation
  //===--------------------------------------------------------------------===//

  using Key = std::pair<Value, unsigned>; // a value, and whether under `old`

  Value known(Key k) {
    for (auto &scope : llvm::reverse(scopes_))
      if (auto it = scope.find(k); it != scope.end())
        return it->second;
    return {};
  }

  // Whether only contracts read what `op` computes. In the function being
  // checked, anything else is the program's, already computed when the
  // check runs, and evaluating it again would check the wrong thing.
  bool contractOnly(Operation *op) {
    auto [it, fresh] = contractOnly_.try_emplace(op, true);
    if (!fresh)
      return it->second;
    // Nor is a call the code makes, whatever reads its result: making it
    // again, for an extern above all, may give another. Its storage is its
    // own too.
    bool codes =
        mlir::isa<RegionOp>(op) ||
        (mlir::isa<mlir::func::CallOp>(op) && !op->hasAttr("pia.in_contract"));
    bool only = !op->use_empty() && !codes;
    for (Operation *user : op->getUsers()) {
      bool in = false;
      for (Operation *p = user; p && p != checked_ && !in; p = p->getParentOp())
        in = mlir::isa<contract::ContractDialect>(p->getDialect()) ||
             (p->getNumResults() > 0 && contractOnly(p));
      only &= in;
    }
    contractOnly_[op] = only;
    return only;
  }

  bool isCode(Value v) {
    Operation *op = v.getDefiningOp();
    Operation *owner =
        op ? op->getParentOp() : v.getParentBlock()->getParentOp();
    auto f = mlir::dyn_cast<mlir::func::FuncOp>(owner);
    if (!f)
      f = owner->getParentOfType<mlir::func::FuncOp>();
    if (f != checked_)
      return false;
    return op ? !contractOnly(op) : true;
  }

  Value eval(Value v, bool old) {
    if (Value done = known({v, old}))
      return done;
    Value r = evalNew(v, old);
    if (r)
      scopes_.back()[{v, old}] = r;
    return r;
  }

  Value evalNew(Value v, bool old) {
    Location l = v.getLoc();
    if (isCode(v))
      return isBuffer(v.getType()) && old ? snapshot(v) : fromCode(l, v);
    Operation *op = v.getDefiningOp();
    if (!op)
      return !runType(v.getType()) ? failType(v.getType())
             : absent_.contains(v)
                 ? fail("it reads spec-only state, which a compiled program "
                        "does not keep")
                 : fail("it reads a value this check does not have");
    l = op->getLoc();
    if (auto o = mlir::dyn_cast<contract::OldOp>(op))
      return eval(o.getValue(), true);
    // Who holds memory is proved, and a run has no way to ask.
    if (mlir::isa<contract::WritableOp>(op))
      return make<mlir::arith::ConstantIntOp>(b_, l, 1, 1);
    if (Value r = evalLogic(op, l, old); r || !why_.empty())
      return r;
    if (Value r = evalInteger(op, l, old); r || !why_.empty())
      return r;
    if (auto i = mlir::dyn_cast<mlir::scf::IfOp>(op))
      return evalIf(i, mlir::cast<mlir::OpResult>(v).getResultNumber(), old);
    if (mlir::isa<contract::ForallOp, contract::ExistsOp>(op))
      return evalQuantifier(op, l, old);
    if (auto load = mlir::dyn_cast<LoadOp>(op))
      return evalLoad(load, old);
    if (auto s = mlir::dyn_cast<SliceOp>(op))
      return evalSlice(s, old);
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
      return evalCall(call, mlir::cast<mlir::OpResult>(v).getResultNumber(),
                      old);
    return evalOther(op, mlir::cast<mlir::OpResult>(v).getResultNumber(), old);
  }

  // The buffer's elements as they were on entry.
  Value snapshot(Value v) {
    auto arg = mlir::dyn_cast<mlir::BlockArgument>(v);
    if (!arg || arg.getOwner() != &checked_.getBody().front())
      return fail("it reads 'old' of a buffer that is not a parameter");
    Value &copy = snapshots_[v];
    if (!copy) {
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointToStart(arg.getOwner());
      copy = make<SnapshotOp>(b_, v.getLoc(), v.getType(), v);
    }
    return copy;
  }

  // The connectives, which evaluate their right side only when the left has
  // not decided: `i < len xs ==> xs.[i] > 0` reads no element past the end.
  Value evalLogic(Operation *op, Location l, bool old) {
    if (auto a = mlir::dyn_cast<mlir::arith::AndIOp>(op);
        a && a.getType().isInteger(1)) {
      Value left = eval(a.getLhs(), old);
      return left ? choose(
                        l, left, a.getType(),
                        [&] { return eval(a.getRhs(), old); },
                        [&] { return constantBool(l, false); })
                  : Value();
    }
    if (auto o = mlir::dyn_cast<mlir::arith::OrIOp>(op);
        o && o.getType().isInteger(1)) {
      Value left = eval(o.getLhs(), old);
      return left ? choose(
                        l, left, o.getType(),
                        [&] { return constantBool(l, true); },
                        [&] { return eval(o.getRhs(), old); })
                  : Value();
    }
    if (auto s = mlir::dyn_cast<mlir::arith::SelectOp>(op)) {
      Value c = eval(s.getCondition(), old);
      return c ? choose(
                     l, c, s.getType(),
                     [&] { return eval(s.getTrueValue(), old); },
                     [&] { return eval(s.getFalseValue(), old); })
               : Value();
    }
    return {};
  }

  static mlir::arith::CmpIPredicate predicate(CmpPredicate p) {
    using P = mlir::arith::CmpIPredicate;
    switch (p) {
    case CmpPredicate::eq:
      return P::eq;
    case CmpPredicate::ne:
      return P::ne;
    case CmpPredicate::lt:
      return P::slt;
    case CmpPredicate::le:
      return P::sle;
    case CmpPredicate::gt:
      return P::sgt;
    case CmpPredicate::ge:
      return P::sge;
    }
    return P::eq;
  }

  // The helper of an operation on two integers, or "".
  static llvm::StringRef helperOf(Operation *op) {
    if (mlir::isa<AddOp, ExactAddOp>(op))
      return "add";
    if (mlir::isa<SubOp, ExactSubOp>(op))
      return "sub";
    if (mlir::isa<MulOp, ExactMulOp>(op))
      return "mul";
    if (mlir::isa<DivOp>(op))
      return "div";
    if (mlir::isa<RemOp>(op))
      return "rem";
    if (mlir::isa<ShlOp>(op))
      return "shl";
    if (mlir::isa<ShrOp>(op))
      return "shr";
    return "";
  }

  // An exact result brought into its type, for arithmetic whose contract
  // states an overflow mode. Under `proof` it is mathematics, and stays.
  Value finish(Location l, Value r, Operation *op) {
    auto t = mlir::dyn_cast<IntType>(op->getResult(0).getType());
    auto mode = op->getAttrOfType<OverflowModeAttr>("overflow");
    if (!t || !mode)
      return r;
    switch (mode.getValue()) {
    case OverflowMode::proof:
      return r;
    case OverflowMode::trap:
      flag(l, outside(l, r, t), Verdict::Undefined);
      return r;
    case OverflowMode::saturate:
      r = make<mlir::arith::MaxSIOp>(b_, l, r, constantInt(l, t.getLo()));
      return make<mlir::arith::MinSIOp>(b_, l, r, constantInt(l, t.getHi()));
    case OverflowMode::wrap: {
      Value lo = constantInt(l, t.getLo());
      Value size = constantInt(l, t.getHi() - t.getLo() + 1);
      Value from = helper(l, "sub", r, lo);
      Value m = make<mlir::func::CallOp>(b_, l, "pia$run$floormod",
                                         mlir::TypeRange{wide_},
                                         mlir::ValueRange{from, size})
                    .getResult(0);
      return make<mlir::arith::AddIOp>(b_, l, m, lo);
    }
    }
    return r;
  }

  // Integer arithmetic and comparisons, exact in 128 bits. Null with no
  // reason when `op` is none of these.
  Value evalInteger(Operation *op, Location l, bool old) {
    if (auto c = mlir::dyn_cast<ConstantOp>(op))
      return constantInt(l, c.getValue());
    if (auto c = mlir::dyn_cast<ExactConstantOp>(op)) {
      if (!isInt(c.getType()))
        return failType(c.getType());
      APInt v(512, 0);
      llvm::StringRef text = c.getValue();
      bool negative = text.consume_front("-");
      if (text.size() > 150 || text.getAsInteger(10, v))
        return fail(cat("the literal ", c.getValue().str(),
                        " does not fit in 128 bits"));
      v = v.zextOrTrunc(512);
      if (negative)
        v = -v;
      if (!v.isSignedIntN(128))
        return fail(cat("the literal ", c.getValue().str(),
                        " does not fit in 128 bits"));
      return constantInt(l, v);
    }
    if (mlir::isa<ConvertOp, ExactConvertOp, ToIndexOp, FromIndexOp>(op)) {
      Type to = op->getResult(0).getType(), from = op->getOperand(0).getType();
      if (!runType(to))
        return failType(to);
      if (!isInt(from) && !from.isIndex())
        return failType(from);
      Value v = eval(op->getOperand(0), old);
      return v ? finish(l, v, op) : Value();
    }
    if (auto n = mlir::dyn_cast<LenOp>(op)) {
      Value buffer = eval(n.getBuffer(), old);
      if (!buffer)
        return {};
      Value len = make<LenOp>(b_, l, b_.getIndexType(), buffer);
      return make<mlir::arith::IndexCastUIOp>(b_, l, wide_, len);
    }
    if (mlir::isa<CmpOp, ExactCmpOp>(op)) {
      Value lhs = op->getOperand(0), rhs = op->getOperand(1);
      if (!isInt(lhs.getType()))
        return failType(lhs.getType());
      Value a = eval(lhs, old);
      Value b = a ? eval(rhs, old) : Value();
      if (!b)
        return {};
      CmpPredicate p = mlir::isa<CmpOp>(op)
                           ? mlir::cast<CmpOp>(op).getPredicate()
                           : mlir::cast<ExactCmpOp>(op).getPredicate();
      return cmp(l, predicate(p), a, b);
    }
    llvm::StringRef name = helperOf(op);
    if (name.empty() && !mlir::isa<BAndOp, BOrOp, BXorOp>(op))
      return {};
    if (!isInt(op->getResult(0).getType()))
      return failType(op->getResult(0).getType());
    Value a = eval(op->getOperand(0), old);
    Value b = a ? eval(op->getOperand(1), old) : Value();
    if (!b)
      return {};
    Value r;
    if (!name.empty())
      r = helper(l, name, a, b);
    else if (mlir::isa<BAndOp>(op))
      r = make<mlir::arith::AndIOp>(b_, l, a, b);
    else if (mlir::isa<BOrOp>(op))
      r = make<mlir::arith::OrIOp>(b_, l, a, b);
    else
      r = make<mlir::arith::XOrIOp>(b_, l, a, b);
    return finish(l, r, op);
  }

  // One result of an `if` or a `match` in a contract.
  // All of an `if`'s results at once, when a run has a value for each. A
  // record is an `if` with a result for each field, and choosing them one
  // by one would make the calls in its branches once for each: a recursive
  // function that returns a record of two would make 2^k calls.
  bool evalWholeIf(mlir::scf::IfOp op, Value c, bool old) {
    Location l = op.getLoc();
    llvm::SmallVector<Type> types;
    for (Type t : op.getResultTypes()) {
      Type r = runType(t);
      if (!r || !mlir::isa<mlir::IntegerType, mlir::FloatType>(r))
        return false;
      types.push_back(r);
    }
    size_t made = made_.size();
    std::string why = why_;
    auto choice = make<mlir::scf::IfOp>(b_, l, types, c, /*withElse=*/true);
    auto side = [&](Block *from, Block *to) {
      OpBuilder::InsertionGuard guard(b_);
      b_.setInsertionPointToStart(to);
      scopes_.emplace_back();
      llvm::SmallVector<Value> all;
      for (Value v : from->getTerminator()->getOperands()) {
        Value x = eval(v, old);
        if (!x)
          break;
        all.push_back(x);
      }
      scopes_.pop_back();
      if (all.size() != types.size())
        return false;
      make<mlir::scf::YieldOp>(b_, l, all);
      return true;
    };
    if (!side(op.thenBlock(), choice.thenBlock()) ||
        !side(op.elseBlock(), choice.elseBlock())) {
      choice.erase();
      dropFrom(made);
      why_ = why;
      return false;
    }
    for (auto [r, v] : llvm::zip(op.getResults(), choice.getResults()))
      scopes_.back()[{r, old}] = v;
    return true;
  }

  Value evalIf(mlir::scf::IfOp op, unsigned result, bool old) {
    Value c = eval(op.getCondition(), old);
    if (!c)
      return {};
    if (op.getNumResults() > 1 && evalWholeIf(op, c, old))
      return known({op.getResult(result), old});
    auto side = [&](Block *block) {
      return eval(mlir::cast<mlir::scf::YieldOp>(block->getTerminator())
                      .getOperand(result),
                  old);
    };
    return choose(
        op.getLoc(), c, op.getResult(result).getType(),
        [&] { return side(op.thenBlock()); },
        [&] { return side(op.elseBlock()); });
  }

  Value evalLoad(LoadOp op, bool old) {
    using P = mlir::arith::CmpIPredicate;
    Location l = op.getLoc();
    Value buffer = eval(op.getBuffer(), old);
    Value i = buffer ? eval(op.getIndex(), old) : Value();
    if (!i)
      return {};
    if (!runType(op.getType()))
      return failType(op.getType());
    if (isBuffer(op.getType()))
      return fail("it reads a buffer out of a buffer, which has no run-time "
                  "check yet");
    Value len = make<LenOp>(b_, l, b_.getIndexType(), buffer);
    len = make<mlir::arith::IndexCastUIOp>(b_, l, wide_, len);
    Value bad =
        either(l, cmp(l, P::slt, i, constantInt(l, 0)), cmp(l, P::sge, i, len));
    flag(l, bad, Verdict::Undefined);
    Value in = make<mlir::arith::XOrIOp>(b_, l, bad, constantBool(l, true));
    return guarded(l, in, op.getType(), [&]() -> Value {
      Value at = make<mlir::arith::IndexCastOp>(b_, l, b_.getIndexType(), i);
      return fromCode(l, make<LoadOp>(b_, l, op.getType(), buffer, at));
    });
  }

  Value evalSlice(SliceOp op, bool old) {
    using P = mlir::arith::CmpIPredicate;
    Location l = op.getLoc();
    Value buffer = eval(op.getBuffer(), old);
    Value lo = buffer ? eval(op.getLo(), old) : Value();
    Value hi = lo ? eval(op.getHi(), old) : Value();
    if (!hi)
      return {};
    Value len = make<LenOp>(b_, l, b_.getIndexType(), buffer);
    len = make<mlir::arith::IndexCastUIOp>(b_, l, wide_, len);
    Value zero = constantInt(l, 0);
    Value bad =
        either(l, cmp(l, P::slt, lo, zero),
               either(l, cmp(l, P::sgt, lo, hi), cmp(l, P::sgt, hi, len)));
    flag(l, bad, Verdict::Undefined);
    // Out of bounds, the empty slice at the buffer's start stands in.
    auto bound = [&](Value v) -> Value {
      Value in = make<mlir::arith::SelectOp>(b_, l, bad, zero, v);
      return make<mlir::arith::IndexCastOp>(b_, l, b_.getIndexType(), in);
    };
    Value from = bound(lo), to = bound(hi);
    return make<SliceOp>(b_, l, op.getType(), buffer, from, to);
  }

  //===--------------------------------------------------------------------===//
  // Quantifiers
  //===--------------------------------------------------------------------===//

  // `forall` and `exists` as a loop over the values their guards and their
  // variable's type leave, stopping at the first that decides.
  Value evalQuantifier(Operation *op, Location l, bool old) {
    using P = mlir::arith::CmpIPredicate;
    bool isForall = mlir::isa<contract::ForallOp>(op);
    Block &body = op->getRegion(0).front();
    if (body.getNumArguments() != 1)
      return fail("it quantifies over several variables at once");
    mlir::BlockArgument x = body.getArgument(0);
    Value predicate =
        mlir::cast<contract::YieldOp>(body.getTerminator()).getPredicate();
    std::string name = "a variable";
    if (auto n = op->getAttrOfType<mlir::StringAttr>("pia.binder"))
      name = cat("'", n.getValue().str(), "'");
    Type t = x.getType();
    bool isBool = t.isInteger(1);
    if (!isInt(t) && !isBool)
      return fail(cat("it quantifies over ", name,
                      ", whose type has no finite range of integers"));

    llvm::SmallVector<Bound> bounds;
    if (!isBool)
      quantifierBounds(predicate, isForall, x, bounds);
    bool below = false, above = false; // a guard bounds x on that side
    for (const Bound &b : bounds) {
      below |= b.pred == CmpPredicate::gt || b.pred == CmpPredicate::ge ||
               b.pred == CmpPredicate::eq;
      above |= b.pred == CmpPredicate::lt || b.pred == CmpPredicate::le ||
               b.pred == CmpPredicate::eq;
    }
    auto range = mlir::dyn_cast<IntType>(t);
    if (!isBool && ((!below && (!range || range.getLo().slt(-kFar))) ||
                    (!above && (!range || range.getHi().sgt(kFar)))))
      return fail(cat("it quantifies over ", name,
                      ", which has no bounds a loop can run between"));

    Value lo, hi;
    if (isBool) {
      lo = constantInt(l, 0);
      hi = constantInt(l, 1);
    } else if (range) {
      lo = constantInt(l, range.getLo());
      hi = constantInt(l, range.getHi());
    }
    Value one = constantInt(l, 1);
    auto atLeast = [&](Value v) {
      lo = lo ? make<mlir::arith::MaxSIOp>(b_, l, lo, v).getResult() : v;
    };
    auto atMost = [&](Value v) {
      hi = hi ? make<mlir::arith::MinSIOp>(b_, l, hi, v).getResult() : v;
    };
    for (const Bound &b : bounds) {
      if (b.pred == CmpPredicate::ne)
        continue;
      Value v = eval(b.value, old);
      if (!v)
        return {};
      if (b.pred == CmpPredicate::gt)
        atLeast(helper(l, "add", v, one));
      if (b.pred == CmpPredicate::ge || b.pred == CmpPredicate::eq)
        atLeast(v);
      if (b.pred == CmpPredicate::lt)
        atMost(helper(l, "sub", v, one));
      if (b.pred == CmpPredicate::le || b.pred == CmpPredicate::eq)
        atMost(v);
    }

    // while (i <= hi && so far as wanted && steps left) ...
    Type i1 = b_.getI1Type();
    Value start = constantBool(l, isForall);
    auto loop = make<mlir::scf::WhileOp>(b_, l, mlir::TypeRange{wide_, i1},
                                         mlir::ValueRange{lo, start});
    OpBuilder::InsertionGuard guard(b_);
    Block *before = b_.createBlock(&loop.getBefore(), {},
                                   mlir::TypeRange{wide_, i1}, {l, l});
    {
      Value i = before->getArgument(0), sofar = before->getArgument(1);
      Value more = cmp(l, P::sle, i, hi);
      Value open = cmp(l, P::eq, sofar, start);
      Value go = make<mlir::arith::AndIOp>(b_, l, more, open);
      go = choose(
          l, go, i1, [&] { return steps(l, "step"); },
          [&] { return constantBool(l, false); });
      make<mlir::scf::ConditionOp>(b_, l, go, before->getArguments());
    }
    Block *after = b_.createBlock(&loop.getAfter(), {},
                                  mlir::TypeRange{wide_, i1}, {l, l});
    Value i = after->getArgument(0);
    Value held = inScope([&]() -> Value {
      Value v = isBool ? cmp(l, P::ne, i, constantInt(l, 0)) : i;
      scopes_.back()[{x, false}] = v;
      scopes_.back()[{x, true}] = v;
      return eval(predicate, old);
    });
    if (!held)
      return {};
    Value next = make<mlir::arith::AddIOp>(b_, l, i, constantInt(l, 1));
    make<mlir::scf::YieldOp>(b_, l, mlir::ValueRange{next, held});
    return loop.getResult(1);
  }

  //===--------------------------------------------------------------------===//
  // Calls
  //===--------------------------------------------------------------------===//

  // The arguments of a call, evaluated.
  bool evalArgs(mlir::func::CallOp call, bool old,
                llvm::SmallVectorImpl<Value> &out) {
    for (Value a : call.getOperands()) {
      Value v = eval(a, old);
      if (!v)
        return false;
      out.push_back(v);
    }
    return true;
  }

  // Whether a run has no value for `v`, which a spec function may be handed
  // and never read: a theory's value, a spec-only `int` of a record, or a
  // parameter that stands for one.
  bool absent(Value v) {
    return absent_.contains(v) || !runType(v.getType()) ||
           (mlir::isa<UnboundedIntType>(v.getType()) && isCode(v));
  }

  // The name to show for a function: its own, without an instance's types.
  static std::string shown(mlir::func::FuncOp f) {
    return cat("'", f.getSymName().str(), "'");
  }

  Value evalCall(mlir::func::CallOp call, unsigned result, bool old) {
    Location l = call.getLoc();
    auto f = symbols_.lookup<mlir::func::FuncOp>(call.getCallee());
    if (!f)
      return fail(cat("it calls '", call.getCallee().str(),
                      "', which this module does not have"));
    if (f->hasAttr(PiaDialect::getSpecAttrName()) ||
        f->hasAttr("pia.import_ghost"))
      return evalSpecCall(call, f, result, old);
    // A function of the program, as in `decode (encode m) = ok m`: its
    // compiled code is called, where its `requires` holds.
    llvm::SmallVector<Value> args;
    if (!evalArgs(call, old, args))
      return {};
    for (Type t : call.getResultTypes())
      if (!runType(t))
        return failType(t);
    Value ok = requiresHold(f, args);
    if (!ok)
      return {};
    Type t = call.getResult(result).getType();
    return guarded(l, ok, t, [&]() -> Value {
      llvm::SmallVector<Value> passed;
      for (auto [a, o] : llvm::zip(args, call.getOperands()))
        passed.push_back(toCode(l, a, o.getType()));
      auto made = make<mlir::func::CallOp>(b_, l, f, passed);
      return fromCode(l, made.getResult(result));
    });
  }

  // Whether `f`'s `requires` hold of `args`; the clause is undefined where
  // they do not.
  Value requiresHold(mlir::func::FuncOp f, llvm::ArrayRef<Value> args) {
    Location l = f.getLoc();
    Value ok = constantBool(l, true);
    if (f.getBody().empty())
      return ok;
    Block &entry = f.getBody().front();
    scopes_.emplace_back();
    bindArguments(entry, args);
    bool failed = false;
    for (auto r : entry.getOps<contract::RequiresOp>()) {
      Value p = ok;
      ok = choose(
          l, p, b_.getI1Type(), [&] { return eval(r.getPredicate(), false); },
          [&] { return constantBool(l, false); });
      if (!ok) {
        failed = true;
        break;
      }
    }
    scopes_.pop_back();
    if (failed)
      return {};
    flag(l, make<mlir::arith::XOrIOp>(b_, l, ok, constantBool(l, true)),
         Verdict::Undefined);
    return ok;
  }

  void bindArguments(Block &entry, llvm::ArrayRef<Value> args) {
    for (auto [formal, a] : llvm::zip(entry.getArguments(), args)) {
      // One the run has no value for (`absent`).
      if (!a)
        continue;
      scopes_.back()[{formal, false}] = a;
      scopes_.back()[{formal, true}] = a;
    }
  }

  Value evalSpecCall(mlir::func::CallOp call, mlir::func::FuncOp f,
                     unsigned result, bool old) {
    llvm::BitVector without(call.getNumOperands());
    for (auto [i, a] : llvm::enumerate(call.getOperands()))
      without[i] = absent(a);
    mlir::func::FuncOp code = compiled(f, without);
    if (!code)
      return {};
    llvm::SmallVector<Value> args;
    for (auto [i, a] : llvm::enumerate(call.getOperands())) {
      if (without[i])
        continue;
      Value v = eval(a, old);
      if (!v)
        return {};
      args.push_back(v);
    }
    args.push_back(state_);
    auto made = make<mlir::func::CallOp>(b_, call.getLoc(), code, args);
    // The other results are this call's too.
    for (auto [r, v] : llvm::zip(call.getResults(), made.getResults()))
      scopes_.back()[{r, old}] = v;
    return made.getResult(result);
  }

  // The code of a spec function: its arguments and the clause's state to
  // its results. Null, with the reason, when it has none. `without` are the
  // arguments a run has no value for: `size s` of a string reads its length
  // and not whose block it holds, so it has code all the same.
  mlir::func::FuncOp compiled(mlir::func::FuncOp f,
                              const llvm::BitVector &without) {
    std::string spec = f.getSymName().str();
    for (unsigned i : without.set_bits())
      spec += cat("$", std::to_string(i));
    if (auto it = code_.find(spec); it != code_.end())
      return it->second;
    if (auto it = noCode_.find(spec); it != noCode_.end()) {
      fail(it->second);
      return {};
    }
    auto none = [&](std::string why) {
      noCode_[spec] = why;
      fail(std::move(why));
      return mlir::func::FuncOp();
    };
    if (f.getBody().empty() || !f.getBody().hasOneBlock())
      return none(cat("it calls ", shown(f),
                      ", which has no definition a run can use"));
    llvm::SmallVector<Type> in, out;
    for (auto [i, t] : llvm::enumerate(f.getFunctionType().getInputs()))
      if (!without[i])
        in.push_back(runType(t));
    for (Type t : f.getFunctionType().getResults()) {
      Type r = runType(t);
      if (!r || !mlir::isa<mlir::IntegerType, mlir::FloatType>(r))
        break;
      out.push_back(r);
    }
    if (out.size() != f.getNumResults())
      return none(cat("it calls ", shown(f),
                      ", whose result has no run-time check yet"));
    in.push_back(stateType(module_.getContext()));

    size_t first = made_.size();
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToEnd(module_.getBody());
    Location l = f.getLoc();
    auto code = make<mlir::func::FuncOp>(b_, l, cat("pia$run$spec$", spec),
                                         b_.getFunctionType(in, out));
    code.setPrivate();
    code_[spec] = code;
    made_.push_back(spec);
    symbols_.insert(code);

    // What is being evaluated belongs to the caller.
    std::vector<llvm::DenseMap<Key, Value>> scopes = std::exchange(scopes_, {});
    Value state = std::exchange(state_, Value());
    llvm::DenseSet<Value> absent = std::exchange(absent_, {});
    for (unsigned i : without.set_bits())
      absent_.insert(f.getArgument(i));
    bool ok = specBody(f, code);
    absent_ = std::move(absent);
    scopes_ = std::move(scopes);
    state_ = state;
    if (ok)
      return code;
    // What was made on the way may call what is dropped.
    dropFrom(first);
    noCode_[spec] = why_;
    return {};
  }

  bool specBody(mlir::func::FuncOp f, mlir::func::FuncOp code) {
    Location l = f.getLoc();
    Block *entry = code.addEntryBlock();
    b_.setInsertionPointToStart(entry);
    state_ = entry->getArguments().back();
    scopes_.emplace_back();
    Block &body = f.getBody().front();
    // Each of `f`'s arguments, null where the run has none.
    llvm::SmallVector<Value> args;
    unsigned next = 0;
    for (Value formal : body.getArguments())
      args.push_back(absent_.contains(formal) ? Value()
                                              : entry->getArgument(next++));
    bindArguments(body, args);
    mlir::TypeRange types = code.getFunctionType().getResults();
    auto live = make<mlir::scf::IfOp>(b_, l, types, steps(l, "enter"),
                                      /*withElse=*/true);
    {
      OpBuilder::InsertionGuard guard(b_);
      auto nothings = [&] {
        llvm::SmallVector<Value> none;
        for (Type t : f.getFunctionType().getResults())
          none.push_back(nothing(l, t));
        make<mlir::scf::YieldOp>(b_, l, none);
      };
      b_.setInsertionPointToStart(live.elseBlock());
      nothings();
      b_.setInsertionPointToStart(live.thenBlock());
      // Outside its `requires` a spec function has no definition: the
      // proof knows nothing of its value there.
      Value holds = requiresHold(f, args);
      if (!holds)
        return false;
      auto defined =
          make<mlir::scf::IfOp>(b_, l, types, holds, /*withElse=*/true);
      b_.setInsertionPointAfter(defined);
      make<mlir::scf::YieldOp>(b_, l, defined.getResults());
      b_.setInsertionPointToStart(defined.elseBlock());
      nothings();
      b_.setInsertionPointToStart(defined.thenBlock());
      scopes_.emplace_back();
      llvm::SmallVector<Value> results;
      for (Value r : body.getTerminator()->getOperands()) {
        Value v = eval(r, false);
        if (!v)
          return false;
        results.push_back(v);
      }
      scopes_.pop_back();
      make<mlir::scf::YieldOp>(b_, l, results);
    }
    make<mlir::func::CallOp>(b_, l, "pia$run$leave", mlir::TypeRange{},
                             mlir::ValueRange{state_});
    make<mlir::func::ReturnOp>(b_, l, live.getResults());
    return true;
  }

  // Drops the code made since `made_` had `first` entries.
  void dropFrom(size_t first) {
    // They may call one another, so the calls go before the functions.
    for (size_t i = first; i < made_.size(); ++i)
      code_.at(made_[i]).getBody().dropAllReferences();
    for (size_t i = first; i < made_.size(); ++i) {
      auto it = code_.find(made_[i]);
      symbols_.erase(it->second);
      code_.erase(it);
    }
    made_.resize(first);
  }

  //===--------------------------------------------------------------------===//
  // Everything else
  //===--------------------------------------------------------------------===//

  // An op that means in a contract what it means in code, such as `clz`, a
  // float's sum or a recursive value's tag: the same op on the values.
  Value evalOther(Operation *op, unsigned result, bool old) {
    Location l = op->getLoc();
    if (mlir::isa<ErasedOp, ArbitraryOp>(op))
      return fail("it reads a value only the proof has");
    if (mlir::isa<ExactDivOp>(op))
      return failType(op->getResult(0).getType());
    if (mlir::isa<RecEqOp, RecMeasureOp, MovedOp, ArrayOfOp>(op) ||
        mlir::isa<contract::ContractDialect>(op->getDialect()) ||
        op->getNumRegions() > 0 ||
        !(mlir::isMemoryEffectFree(op) || mlir::isa<RecPayloadOp>(op)))
      return fail(cat("it uses '", op->getName().getStringRef().str(),
                      "', which has no run-time check yet"));
    for (Type t : op->getResultTypes())
      if (!runType(t))
        return failType(t);
    mlir::IRMapping map;
    for (Value o : op->getOperands()) {
      if (map.contains(o))
        continue;
      if (!runType(o.getType()))
        return failType(o.getType());
      Value v = eval(o, old);
      if (!v)
        return {};
      map.map(o, toCode(l, v, o.getType()));
    }
    Operation *copy = b_.clone(*op, map);
    return fromCode(l, copy->getResult(result));
  }

  mlir::ModuleOp module_;
  ExecutedContracts &out_;
  mlir::SymbolTable symbols_;
  OpBuilder b_;
  mlir::IntegerType wide_;

  // The function whose checks are being compiled, and what is known of it.
  mlir::func::FuncOp checked_;
  llvm::DenseMap<Operation *, bool> contractOnly_;
  llvm::DenseMap<Value, Value> snapshots_;

  // The clause being compiled: its state, and why it has no code. A scope
  // holds what a region has evaluated.
  Value state_;
  std::string why_;
  std::vector<llvm::DenseMap<Key, Value>> scopes_;
  // The parameters of the spec function being compiled that a run has no
  // value for.
  llvm::DenseSet<Value> absent_;

  // Spec functions compiled, in the order they were made, and those with no
  // code.
  std::map<std::string, mlir::func::FuncOp> code_;
  std::map<std::string, std::string> noCode_;
  std::vector<std::string> made_;
};

struct ExecuteContractsPass
    : mlir::PassWrapper<ExecuteContractsPass,
                        mlir::OperationPass<mlir::ModuleOp>> {
  MLIR_DEFINE_EXPLICIT_INTERNAL_INLINE_TYPE_ID(ExecuteContractsPass)

  llvm::StringRef getArgument() const final { return "pia-execute-contracts"; }
  llvm::StringRef getDescription() const final {
    return "Compile each pia_contract.check to code that says whether it held";
  }
  void getDependentDialects(mlir::DialectRegistry &registry) const override {
    registry.insert<mlir::arith::ArithDialect, mlir::func::FuncDialect,
                    mlir::memref::MemRefDialect, mlir::scf::SCFDialect>();
  }
  void runOnOperation() override {
    ExecutedContracts out;
    if (mlir::failed(executeContracts(getOperation(), out))) {
      signalPassFailure();
      return;
    }
    for (const NotRunnable &n : out.notRunnable)
      getOperation().lookupSymbol(n.function)->emitRemark()
          << "clause " << n.clause << " has no code: " << n.why;
  }
};

} // namespace

mlir::LogicalResult executeContracts(mlir::ModuleOp module,
                                     ExecutedContracts &out) {
  return Compiler(module, out).run();
}

void registerExecuteContracts() {
  mlir::PassRegistration<ExecuteContractsPass>();
}

} // namespace pia::codegen
