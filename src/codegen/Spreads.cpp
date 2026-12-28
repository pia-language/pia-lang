#include "codegen/Spreads.h"

#include <cstdint>
#include <string>
#include <vector>

#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/IRMapping.h"
#include "mlir/IR/Matchers.h"
#include "mlir/IR/SymbolTable.h"
#include "mlir/Transforms/RegionUtils.h"
#include "support/Cat.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SetVector.h"

namespace pia::codegen {

using mlir::Location;
using mlir::Type;
using mlir::Value;

namespace {

// The call that stands for a spread between the two steps.
constexpr llvm::StringLiteral kSpreadCall = "pia$spread$";

// The runtime's one function, and the stack its contract states: the parts run
// on the thread's own, and a task that waits for the last of them stops there.
constexpr llvm::StringLiteral kSpreadRuntimeStack = "4096";

// `name`, or `name.1` and so on where that is taken.
std::string unique(mlir::SymbolTable &symbols, const std::string &name) {
  std::string out = name;
  for (unsigned k = 1; symbols.lookup(out); ++k)
    out = cat(name, ".", k);
  return out;
}

// Moves the body of `par` to a function. Of a loop over several ranges, the
// first is spread, and each iteration of that runs the others.
void outline(mlir::scf::ParallelOp par, mlir::SymbolTable &symbols) {
  auto in = par->getParentOfType<mlir::func::FuncOp>();
  Location loc = par.getLoc();
  mlir::OpBuilder b(par);
  Type index = b.getIndexType();

  llvm::SetVector<Value> captures, constants;
  mlir::getUsedValuesDefinedAbove(par.getRegion(), par.getRegion(), captures);
  for (Value v : par.getLowerBound())
    captures.insert(v);
  for (Value v : par.getStep())
    captures.insert(v);
  for (Value v : par.getUpperBound().drop_front())
    captures.insert(v);
  for (Value v : captures)
    if (mlir::matchPattern(v, mlir::m_Constant()))
      constants.insert(v);
  captures.set_subtract(constants);

  // The iterations of the first range, none where it ends before it starts.
  auto constant = [&](mlir::OpBuilder &at, int64_t v) -> Value {
    return mlir::arith::ConstantIndexOp::create(at, loc, v);
  };
  Value lo = par.getLowerBound()[0], hi = par.getUpperBound()[0],
        step = par.getStep()[0];
  Value some = mlir::arith::CmpIOp::create(
      b, loc, mlir::arith::CmpIPredicate::slt, lo, hi);
  Value wide = mlir::arith::SubIOp::create(b, loc, hi, lo);
  Value n = mlir::arith::SelectOp::create(b, loc, some, wide, constant(b, 0));
  if (!mlir::matchPattern(step, mlir::m_One()))
    n = mlir::arith::CeilDivUIOp::create(b, loc, n, step);

  llvm::SmallVector<Type> types;
  for (Value v : captures)
    types.push_back(v.getType());
  types.append({index, index});
  mlir::OpBuilder top = mlir::OpBuilder::atBlockEnd(in->getBlock());
  auto body = mlir::func::FuncOp::create(
      top, loc, unique(symbols, cat(in.getSymName().str(), ".spread")),
      top.getFunctionType(types, {}));
  body.setPrivate();
  if (in->hasAttr("pia.holds_secret"))
    body->setAttr("pia.holds_secret", top.getUnitAttr());
  symbols.insert(body);

  // The debugger shows the captures and the index by the names their
  // locations have.
  mlir::Block *entry = body.addEntryBlock();
  mlir::IRMapping map;
  for (auto [i, v] : llvm::enumerate(captures)) {
    entry->getArgument(i).setLoc(v.getLoc());
    map.map(v, entry->getArgument(i));
  }
  mlir::OpBuilder inner = mlir::OpBuilder::atBlockEnd(entry);
  for (Value c : constants)
    inner.clone(*c.getDefiningOp(), map);

  Value from = entry->getArgument(captures.size());
  Value to = entry->getArgument(captures.size() + 1);
  auto loop =
      mlir::scf::ForOp::create(inner, loc, from, to, constant(inner, 1));
  mlir::func::ReturnOp::create(inner, loc);
  inner.setInsertionPointToStart(loop.getBody());

  // The index of iteration k is `lo + k * step`, or k itself.
  mlir::Block *old = par.getBody();
  Value k = loop.getInductionVar();
  Location name = old->getArgument(0).getLoc();
  bool one = mlir::matchPattern(step, mlir::m_One());
  bool zero = mlir::matchPattern(lo, mlir::m_Zero());
  if (one && zero)
    k.setLoc(name);
  if (!one)
    k = mlir::arith::MulIOp::create(inner, zero ? name : loc, k,
                                    map.lookup(step));
  if (!zero)
    k = mlir::arith::AddIOp::create(inner, name, map.lookup(lo), k);
  map.map(old->getArgument(0), k);
  for (unsigned d = 1; d < old->getNumArguments(); ++d) {
    auto next = mlir::scf::ForOp::create(
        inner, loc, map.lookup(par.getLowerBound()[d]),
        map.lookup(par.getUpperBound()[d]), map.lookup(par.getStep()[d]));
    next.getInductionVar().setLoc(old->getArgument(d).getLoc());
    map.map(old->getArgument(d), next.getInductionVar());
    inner.setInsertionPointToStart(next.getBody());
  }
  for (mlir::Operation &op : old->without_terminator())
    inner.clone(op, map);

  std::string call = cat(kSpreadCall, body.getSymName());
  llvm::SmallVector<Type> given(llvm::ArrayRef(types).drop_back());
  auto stand = mlir::func::FuncOp::create(top, loc, call,
                                          top.getFunctionType(given, {}));
  stand.setPrivate();
  symbols.insert(stand);
  llvm::SmallVector<Value> args(captures.begin(), captures.end());
  args.push_back(n);
  mlir::func::CallOp::create(b, loc, call, mlir::TypeRange(), args);
  par.erase();
}

} // namespace

mlir::LogicalResult outlineSpreads(mlir::ModuleOp module) {
  mlir::SymbolTable symbols(module);
  // An outer spread first: its function then has the inner one, which goes
  // under that function's name.
  while (true) {
    mlir::scf::ParallelOp next;
    module.walk<mlir::WalkOrder::PreOrder>([&](mlir::scf::ParallelOp par) {
      next = par;
      return mlir::WalkResult::interrupt();
    });
    if (!next)
      return mlir::success();
    if (next.getNumResults() != 0 ||
        !next->getParentOfType<mlir::func::FuncOp>())
      return next.emitError("a parallel loop with a result cannot be run");
    outline(next, symbols);
  }
}

mlir::LogicalResult callSpreadRuntime(mlir::ModuleOp module) {
  namespace LLVM = mlir::LLVM;
  mlir::MLIRContext *ctx = module.getContext();
  std::vector<LLVM::LLVMFuncOp> stands;
  for (auto f : module.getOps<LLVM::LLVMFuncOp>())
    if (f.getSymName().starts_with(kSpreadCall))
      stands.push_back(f);
  if (stands.empty())
    return mlir::success();

  mlir::SymbolTable symbols(module);
  mlir::OpBuilder top = mlir::OpBuilder::atBlockEnd(module.getBody());
  Type ptr = LLVM::LLVMPointerType::get(ctx), word = top.getI64Type();
  Type none = LLVM::LLVMVoidType::get(ctx);
  if (!symbols.lookup(kSpreadRuntime)) {
    auto runtime = LLVM::LLVMFuncOp::create(
        top, module.getLoc(), kSpreadRuntime,
        LLVM::LLVMFunctionType::get(none, {word, word, word}));
    runtime.setPassthroughAttr(top.getArrayAttr(
        {top.getStrArrayAttr({"pia-stack-extern", kSpreadRuntimeStack})}));
    symbols.insert(runtime);
  }
  for (LLVM::LLVMFuncOp stand : stands) {
    std::string name = stand.getSymName().drop_front(kSpreadCall.size()).str();
    auto body = symbols.lookup<LLVM::LLVMFuncOp>(name);
    if (!body)
      return stand.emitError("the body of a spread is gone");
    Location loc = body.getLoc();
    // The body's captures: all it takes but its part of the range.
    llvm::ArrayRef<Type> takes = body.getFunctionType().getParams();
    llvm::SmallVector<Type> held(takes.drop_back(2));
    auto record = LLVM::LLVMStructType::getLiteral(ctx, held);

    auto part = LLVM::LLVMFuncOp::create(
        top, loc, unique(symbols, cat(name, ".part")),
        LLVM::LLVMFunctionType::get(none, {ptr, word, word}),
        LLVM::Linkage::Internal);
    symbols.insert(part);
    {
      mlir::Block *entry = part.addEntryBlock(top);
      mlir::OpBuilder b = mlir::OpBuilder::atBlockEnd(entry);
      llvm::SmallVector<Value> args;
      for (auto [i, t] : llvm::enumerate(held))
        args.push_back(LLVM::LoadOp::create(
            b, loc, t,
            LLVM::GEPOp::create(b, loc, ptr, record, entry->getArgument(0),
                                {LLVM::GEPArg(0), LLVM::GEPArg(int32_t(i))})));
      args.append({entry->getArgument(1), entry->getArgument(2)});
      LLVM::CallOp::create(b, loc, body, args);
      LLVM::ReturnOp::create(b, loc, mlir::ValueRange());
    }

    auto uses = mlir::SymbolTable::getSymbolUses(stand, module);
    for (const mlir::SymbolTable::SymbolUse &use : *uses) {
      auto call = mlir::cast<LLVM::CallOp>(use.getUser());
      auto f = call->getParentOfType<LLVM::LLVMFuncOp>();
      mlir::OpBuilder entry =
          mlir::OpBuilder::atBlockBegin(&f.getBody().front());
      Value size = LLVM::ConstantOp::create(entry, call.getLoc(), word,
                                            entry.getI64IntegerAttr(1));
      Value env =
          LLVM::AllocaOp::create(entry, call.getLoc(), ptr, record, size);
      mlir::OpBuilder b(call);
      auto args = call.getArgOperands();
      for (unsigned i = 0; i < held.size(); ++i)
        LLVM::StoreOp::create(
            b, call.getLoc(), args[i],
            LLVM::GEPOp::create(b, call.getLoc(), ptr, record, env,
                                {LLVM::GEPArg(0), LLVM::GEPArg(int32_t(i))}));
      auto address = [&](Value p) -> Value {
        return LLVM::PtrToIntOp::create(b, call.getLoc(), word, p);
      };
      Value code = LLVM::AddressOfOp::create(b, call.getLoc(), part);
      LLVM::CallOp::create(
          b, call.getLoc(), mlir::TypeRange(), kSpreadRuntime,
          mlir::ValueRange{address(code), address(env), args[held.size()]});
      call.erase();
    }
    stand.erase();
  }
  return mlir::success();
}

} // namespace pia::codegen
