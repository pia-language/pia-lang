#include "codegen/SlimSlices.h"

#include <optional>
#include <vector>

#include "mlir/Conversion/LLVMCommon/TypeConverter.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/SymbolTable.h"
#include "mlir/Interfaces/FunctionInterfaces.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/Config/llvm-config.h"

namespace pia::codegen {

using mlir::Type;
using mlir::Value;
namespace LLVM = mlir::LLVM;

namespace {

template <typename Op, typename... Args>
Op make(mlir::OpBuilder &b, mlir::Location loc, Args &&...args) {
#if LLVM_VERSION_MAJOR >= 21
  return Op::create(b, loc, std::forward<Args>(args)...);
#else
  return b.create<Op>(loc, std::forward<Args>(args)...);
#endif
}

} // namespace

// A one-dimensional slice whose elements are adjacent: the only shape a
// Pia `[t]` takes, and the only one passed slim.
bool isSlice(Type t) {
  auto m = mlir::dyn_cast<mlir::MemRefType>(t);
  if (!m || m.getRank() != 1)
    return false;
  llvm::SmallVector<int64_t> strides;
  int64_t offset;
  if (mlir::failed(m.getStridesAndOffset(strides, offset)))
    return false;
  return strides.size() == 1 && strides[0] == 1 && !m.getMemorySpace();
}

namespace {

// How many LLVM arguments `func-to-llvm` makes of one argument of type t.
unsigned expansion(Type t) {
  if (auto m = mlir::dyn_cast<mlir::MemRefType>(t))
    return 3 + 2 * m.getRank();
  if (mlir::isa<mlir::UnrankedMemRefType>(t))
    return 2;
  return 1;
}

struct Plan {
  // For each slice argument: its first LLVM argument and its element type.
  std::vector<std::pair<unsigned, Type>> args;
  // For each result: the element type of a slice, or null.
  std::vector<Type> results;
  bool anyResult = false;
};

std::optional<Plan> planFor(mlir::FunctionType ft, LLVM::LLVMFuncOp f,
                            mlir::LLVMTypeConverter &conv) {
  Plan p;
  unsigned pos = 0;
  for (Type t : ft.getInputs()) {
    if (isSlice(t))
      p.args.emplace_back(
          pos,
          conv.convertType(mlir::cast<mlir::MemRefType>(t).getElementType()));
    pos += expansion(t);
  }
  if (pos != f.getNumArguments())
    return std::nullopt;
  for (Type t : ft.getResults()) {
    if (isSlice(t)) {
      p.results.push_back(
          conv.convertType(mlir::cast<mlir::MemRefType>(t).getElementType()));
      p.anyResult = true;
    } else {
      p.results.emplace_back();
    }
  }
  if (p.args.empty() && !p.anyResult)
    return std::nullopt;
  return p;
}

class Slimmer {
public:
  Slimmer(mlir::ModuleOp module)
      : module_(module), ctx_(module.getContext()),
        ptr_(LLVM::LLVMPointerType::get(ctx_)),
        i64_(mlir::IntegerType::get(ctx_, 64)),
        slim_(LLVM::LLVMStructType::getLiteral(ctx_, {ptr_, i64_})) {}

  // The slim pair of a descriptor's five parts.
  std::pair<Value, Value> slim(mlir::OpBuilder &b, mlir::Location loc,
                               Value aligned, Value offset, Value size,
                               Type elem) {
    // In bounds and never below the aligned pointer: a slice's offset is
    // an index into the buffer it views.
    Value p = make<LLVM::GEPOp>(
        b, loc, ptr_, elem, aligned, mlir::ValueRange{offset},
        LLVM::GEPNoWrapFlags::inbounds | LLVM::GEPNoWrapFlags::nuw);
    return {p, size};
  }

  // A descriptor rebuilt from a slim pair.
  Value fat(mlir::OpBuilder &b, mlir::Location loc, Type descTy, Value p,
            Value n) {
    Value d = make<LLVM::UndefOp>(b, loc, descTy);
    Value zero = make<LLVM::ConstantOp>(b, loc, i64_, b.getI64IntegerAttr(0));
    Value one = make<LLVM::ConstantOp>(b, loc, i64_, b.getI64IntegerAttr(1));
    d = make<LLVM::InsertValueOp>(b, loc, d, p, llvm::ArrayRef<int64_t>{0});
    d = make<LLVM::InsertValueOp>(b, loc, d, p, llvm::ArrayRef<int64_t>{1});
    d = make<LLVM::InsertValueOp>(b, loc, d, zero, llvm::ArrayRef<int64_t>{2});
    d = make<LLVM::InsertValueOp>(b, loc, d, n, llvm::ArrayRef<int64_t>{3, 0});
    d = make<LLVM::InsertValueOp>(b, loc, d, one,
                                  llvm::ArrayRef<int64_t>{4, 0});
    return d;
  }

  Value slimOfDesc(mlir::OpBuilder &b, mlir::Location loc, Value d, Type elem) {
    Value aligned =
        make<LLVM::ExtractValueOp>(b, loc, d, llvm::ArrayRef<int64_t>{1});
    Value offset =
        make<LLVM::ExtractValueOp>(b, loc, d, llvm::ArrayRef<int64_t>{2});
    Value size =
        make<LLVM::ExtractValueOp>(b, loc, d, llvm::ArrayRef<int64_t>{3, 0});
    auto [p, n] = slim(b, loc, aligned, offset, size, elem);
    Value s = make<LLVM::UndefOp>(b, loc, slim_);
    s = make<LLVM::InsertValueOp>(b, loc, s, p, llvm::ArrayRef<int64_t>{0});
    return make<LLVM::InsertValueOp>(b, loc, s, n, llvm::ArrayRef<int64_t>{1});
  }

  Value fatOfSlim(mlir::OpBuilder &b, mlir::Location loc, Value s,
                  Type descTy) {
    Value p = make<LLVM::ExtractValueOp>(b, loc, s, llvm::ArrayRef<int64_t>{0});
    Value n = make<LLVM::ExtractValueOp>(b, loc, s, llvm::ArrayRef<int64_t>{1});
    return fat(b, loc, descTy, p, n);
  }

  // The result type of a function slimmed by `plan`, from its old one.
  Type slimResult(Type old, const Plan &plan) {
    if (!plan.anyResult)
      return old;
    if (plan.results.size() == 1)
      return slim_;
    auto st = mlir::cast<LLVM::LLVMStructType>(old);
    llvm::SmallVector<Type> body(st.getBody());
    for (unsigned i = 0; i < body.size(); ++i)
      if (plan.results[i])
        body[i] = slim_;
    return LLVM::LLVMStructType::getLiteral(ctx_, body);
  }

  // The slim value of an old result `v` of type `old`, at a return.
  Value slimValue(mlir::OpBuilder &b, mlir::Location loc, Value v, Type newTy,
                  const Plan &plan) {
    if (plan.results.size() == 1)
      return slimOfDesc(b, loc, v, plan.results[0]);
    Value out = make<LLVM::UndefOp>(b, loc, newTy);
    for (unsigned i = 0; i < plan.results.size(); ++i) {
      Value m = make<LLVM::ExtractValueOp>(b, loc, v,
                                           llvm::ArrayRef<int64_t>{int64_t(i)});
      if (plan.results[i])
        m = slimOfDesc(b, loc, m, plan.results[i]);
      out = make<LLVM::InsertValueOp>(b, loc, out, m,
                                      llvm::ArrayRef<int64_t>{int64_t(i)});
    }
    return out;
  }

  // The old value of a slim result `v`, after a call.
  Value fatValue(mlir::OpBuilder &b, mlir::Location loc, Value v, Type oldTy,
                 const Plan &plan) {
    if (plan.results.size() == 1)
      return fatOfSlim(b, loc, v, oldTy);
    auto st = mlir::cast<LLVM::LLVMStructType>(oldTy);
    Value out = make<LLVM::UndefOp>(b, loc, oldTy);
    for (unsigned i = 0; i < plan.results.size(); ++i) {
      Value m = make<LLVM::ExtractValueOp>(b, loc, v,
                                           llvm::ArrayRef<int64_t>{int64_t(i)});
      if (plan.results[i])
        m = fatOfSlim(b, loc, m, st.getBody()[i]);
      out = make<LLVM::InsertValueOp>(b, loc, out, m,
                                      llvm::ArrayRef<int64_t>{int64_t(i)});
    }
    return out;
  }

  void rewriteFunction(LLVM::LLVMFuncOp f, const Plan &plan) {
    auto oldTy = f.getFunctionType();
    Type oldRet = oldTy.getReturnType();
    Type newRet = slimResult(oldRet, plan);
    // Arguments, last slice first so that earlier positions hold.
    for (auto it = plan.args.rbegin(); it != plan.args.rend(); ++it) {
      unsigned at = it->first;
      mlir::DictionaryAttr alignedAttrs = f.getArgAttrDict(at + 1);
      mlir::Location loc = f.getLoc();
      // The new arguments keep the locations of the aligned pointer and
      // the size they replace, which name the slice's variable, so debug
      // info still finds the parameter (DebugInfo.cpp).
      mlir::Location ptrLoc = loc, lenLoc = loc;
      if (!f.isExternal()) {
        mlir::Block &entry = f.getBody().front();
        ptrLoc = entry.getArgument(at + 1).getLoc();
        lenLoc = entry.getArgument(at + 3).getLoc();
      }
      (void)f.insertArguments(
          {at, at}, {ptr_, i64_},
          {alignedAttrs ? alignedAttrs : mlir::DictionaryAttr::get(ctx_),
           mlir::DictionaryAttr::get(ctx_)},
          {ptrLoc, lenLoc});
      if (!f.isExternal()) {
        mlir::Block &entry = f.getBody().front();
        mlir::OpBuilder b = mlir::OpBuilder::atBlockBegin(&entry);
        Value p = entry.getArgument(at), n = entry.getArgument(at + 1);
        Value zero =
            make<LLVM::ConstantOp>(b, loc, i64_, b.getI64IntegerAttr(0));
        Value one =
            make<LLVM::ConstantOp>(b, loc, i64_, b.getI64IntegerAttr(1));
        Value parts[5] = {p, p, zero, n, one};
        for (unsigned k = 0; k < 5; ++k)
          entry.getArgument(at + 2 + k).replaceAllUsesWith(parts[k]);
      }
      llvm::BitVector gone(f.getNumArguments());
      gone.set(at + 2, at + 7);
      (void)f.eraseArguments(gone);
    }
    llvm::SmallVector<Type> params(f.getFunctionType().getParams());
    f.setFunctionType(
        LLVM::LLVMFunctionType::get(newRet, params, oldTy.isVarArg()));
    if (plan.anyResult) {
      f.removeResAttrsAttr();
      f.walk([&](LLVM::ReturnOp r) {
        if (r.getNumOperands() != 1)
          return;
        mlir::OpBuilder b(r);
        Value v = slimValue(b, r.getLoc(), r.getOperand(0), newRet, plan);
        r->setOperand(0, v);
      });
    }
  }

  void rewriteCall(LLVM::CallOp call, const Plan &plan, Type oldRet,
                   LLVM::LLVMFuncOp callee) {
    mlir::OpBuilder b(call);
    mlir::Location loc = call.getLoc();
    llvm::SmallVector<Value> args(call.getArgOperands());
    llvm::SmallVector<Value> out;
    unsigned next = 0;
    for (unsigned i = 0; i < args.size();) {
      if (next < plan.args.size() && plan.args[next].first == i) {
        auto [p, n] = slim(b, loc, args[i + 1], args[i + 2], args[i + 3],
                           plan.args[next].second);
        out.push_back(p);
        out.push_back(n);
        i += 5;
        ++next;
        continue;
      }
      out.push_back(args[i++]);
    }
    auto fresh = make<LLVM::CallOp>(b, loc, callee, out);
    for (mlir::NamedAttribute a : call->getDiscardableAttrs())
      fresh->setAttr(a.getName(), a.getValue());
    if (call.getNumResults() == 1) {
      Value v = call.getResult();
      if (plan.anyResult) {
        b.setInsertionPointAfter(fresh);
        v = fatValue(b, loc, fresh.getResult(), oldRet, plan);
      } else {
        v = fresh.getResult();
      }
      call.getResult().replaceAllUsesWith(v);
    }
    call.erase();
  }

  void run(const PiaSignatures &sigs) {
    mlir::LLVMTypeConverter conv(ctx_);
    std::vector<std::pair<LLVM::LLVMFuncOp, Plan>> work;
    for (auto f : module_.getOps<LLVM::LLVMFuncOp>()) {
      auto it = sigs.find(f.getSymName());
      if (it == sigs.end())
        continue;
      if (auto plan = planFor(it->second, f, conv))
        work.emplace_back(f, *plan);
    }
    if (work.empty())
      return;
    // Every use of every symbol, in one walk of the module: asking for
    // each function's uses walks the whole module each time, which is
    // quadratic in the number of functions.
    llvm::DenseMap<mlir::StringAttr, llvm::SmallVector<mlir::Operation *>>
        users;
    if (auto uses = mlir::SymbolTable::getSymbolUses(&module_.getBodyRegion()))
      for (const auto &use : *uses)
        users[use.getSymbolRef().getRootReference()].push_back(use.getUser());
    for (auto &[f, plan] : work) {
      // A C entry point, or a function used as a value, keeps its
      // descriptors.
      llvm::SmallVector<LLVM::CallOp> calls;
      bool onlyCalls = true;
      for (mlir::Operation *user : users.lookup(f.getSymNameAttr())) {
        auto call = mlir::dyn_cast<LLVM::CallOp>(user);
        if (!call) {
          onlyCalls = false;
          break;
        }
        calls.push_back(call);
      }
      if (!onlyCalls)
        continue;
      Type oldRet = f.getFunctionType().getReturnType();
      rewriteFunction(f, plan);
      for (LLVM::CallOp c : calls)
        rewriteCall(c, plan, oldRet, f);
    }
  }

private:
  mlir::ModuleOp module_;
  mlir::MLIRContext *ctx_;
  Type ptr_, i64_, slim_;
};

} // namespace

PiaSignatures collectPiaSignatures(mlir::ModuleOp module) {
  PiaSignatures sigs;
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    if (f.isExternal() && !f.getSymName().starts_with("__pia$"))
      continue;
    sigs[f.getSymName()] = f.getFunctionType();
  }
  return sigs;
}

void slimSlices(mlir::ModuleOp module, const PiaSignatures &sigs) {
  Slimmer(module).run(sigs);
}

} // namespace pia::codegen
