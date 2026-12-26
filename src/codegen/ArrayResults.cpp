#include "codegen/ArrayResults.h"

#include <map>
#include <vector>

#include "dialect/PiaDialect.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/SymbolTable.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/Config/llvm-config.h"

namespace pia::codegen {

using mlir::Type;
using mlir::Value;

namespace {

template <typename Op, typename... Args>
Op make(mlir::OpBuilder &b, mlir::Location loc, Args &&...args) {
#if LLVM_VERSION_MAJOR >= 21
  return Op::create(b, loc, std::forward<Args>(args)...);
#else
  return b.create<Op>(loc, std::forward<Args>(args)...);
#endif
}

// The positions of a function type's array results.
std::vector<unsigned> arrayResults(mlir::FunctionType ft) {
  std::vector<unsigned> out;
  for (unsigned i = 0; i < ft.getNumResults(); ++i)
    if (mlir::isa<ArrayType>(ft.getResult(i))) out.push_back(i);
  return out;
}

// The buffers an array may be when a loop's step ends: which of the
// loop's own carried arrays, and whether it may be one the step made.
struct Sources {
  llvm::BitVector carried;
  bool made = false;
};

// A loop that carries values: `scf.for` or `scf.while`. `args` are the
// carried values as a step starts, and `next` is the terminator operand
// each takes its following value from.
struct CarryingLoop {
  mlir::Operation *op;
  llvm::SmallVector<mlir::OpOperand *> inits;
  llvm::SmallVector<mlir::BlockArgument> args;
  llvm::SmallVector<mlir::OpOperand *> next;
};

CarryingLoop carryingLoop(mlir::Operation *op) {
  CarryingLoop loop{op, {}, {}, {}};
  if (auto f = mlir::dyn_cast<mlir::scf::ForOp>(op)) {
    for (mlir::OpOperand &init : f.getInitArgsMutable())
      loop.inits.push_back(&init);
    llvm::append_range(loop.args, f.getRegionIterArgs());
    for (mlir::OpOperand &v : f.getBody()->getTerminator()->getOpOperands())
      loop.next.push_back(&v);
  } else if (auto w = mlir::dyn_cast<mlir::scf::WhileOp>(op)) {
    for (mlir::OpOperand &init : w.getInitsMutable())
      loop.inits.push_back(&init);
    llvm::append_range(loop.args, w.getBeforeArguments());
    for (mlir::OpOperand &v : w.getYieldOp()->getOpOperands())
      loop.next.push_back(&v);
  }
  return loop;
}

// Follows `v` back to the buffers it may be, through the conditionals and
// inner loops that pass one on.
void findSources(const CarryingLoop &loop, Value v, llvm::DenseSet<Value> &seen,
                 Sources &out) {
  if (!seen.insert(v).second)
    return;
  auto follow = [&](Value from) { findSources(loop, from, seen, out); };
  if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
    mlir::Operation *owner = arg.getOwner()->getParentOp();
    if (auto w = mlir::dyn_cast<mlir::scf::WhileOp>(owner);
        w && arg.getOwner() == w.getAfterBody()) {
      follow(w.getConditionOp().getArgs()[arg.getArgNumber()]);
      return;
    }
    if (owner != loop.op && !loop.op->isProperAncestor(owner))
      return;
    CarryingLoop at = owner == loop.op ? loop : carryingLoop(owner);
    auto it = llvm::find(at.args, arg);
    if (it == at.args.end()) {
      out.made = true;
      return;
    }
    size_t i = it - at.args.begin();
    if (owner == loop.op) {
      out.carried.set(i);
      return;
    }
    follow(at.inits[i]->get());
    follow(at.next[i]->get());
    return;
  }
  auto result = mlir::cast<mlir::OpResult>(v);
  mlir::Operation *def = result.getOwner();
  if (!loop.op->isProperAncestor(def))
    return;
  unsigned i = result.getResultNumber();
  if (auto branch = mlir::dyn_cast<mlir::scf::IfOp>(def)) {
    follow(branch.thenYield().getOperand(i));
    follow(branch.elseYield().getOperand(i));
    return;
  }
  if (auto inner = mlir::dyn_cast<mlir::scf::ForOp>(def)) {
    follow(inner.getInitArgs()[i]);
    follow(inner.getYieldedValues()[i]);
    return;
  }
  if (auto inner = mlir::dyn_cast<mlir::scf::WhileOp>(def)) {
    follow(inner.getConditionOp().getArgs()[i]);
    return;
  }
  out.made = true;
}

// Whether a value at `l` is a local, which `-g` says with its name and type
// (`debugName` in src/irgen/IRGen.cpp).
bool isLocal(mlir::Location l) {
  bool found = false;
  l->walk([&](mlir::Location at) {
    if (auto named = mlir::dyn_cast<mlir::NameLoc>(at))
      if (auto f = mlir::dyn_cast<mlir::FusedLoc>(named.getChildLoc()))
        if (auto meta =
                mlir::dyn_cast_or_null<mlir::DictionaryAttr>(f.getMetadata()))
          found |= bool(meta.get("type"));
    return found ? mlir::WalkResult::interrupt() : mlir::WalkResult::advance();
  });
  return found;
}

// Gives each array the loop carries, and a step replaces, storage of its
// own outside the loop.
void giveStorage(mlir::Operation *op) {
  CarryingLoop loop = carryingLoop(op);
  size_t n = loop.args.size();
  std::vector<Sources> from(n);
  llvm::BitVector kept(n);
  for (size_t i = 0; i < n; ++i) {
    from[i].carried.resize(n);
    if (!mlir::isa<ArrayType>(loop.args[i].getType()))
      continue;
    llvm::DenseSet<Value> seen;
    findSources(loop, loop.next[i]->get(), seen, from[i]);
    if (from[i].made)
      kept.set(i);
  }
  if (kept.none())
    return;
  // An array that takes another's place must not change with it.
  for (bool grew = true; grew;) {
    grew = false;
    for (size_t i = 0; i < n; ++i)
      if (!kept.test(i) && from[i].carried.anyCommon(kept)) {
        kept.set(i);
        grew = true;
      }
  }

  mlir::OpBuilder before(op);
  mlir::OpBuilder end(loop.next.front()->getOwner());
  mlir::Location loc = op->getLoc();
  // Every value a step's end reads from another array's storage is read
  // before any storage is written, as the arrays take their new values at
  // once.
  llvm::SmallVector<Value> values(n);
  for (int i : kept.set_bits()) {
    values[i] = loop.next[i]->get();
    llvm::BitVector others = from[i].carried;
    others.reset(i);
    if (!others.anyCommon(kept))
      continue;
    Value held = make<RegionOp>(end, loc, values[i].getType());
    make<CopyOp>(end, loc, values[i], held);
    values[i] = held;
  }
  for (int i : kept.set_bits()) {
    Value init = loop.inits[i]->get();
    Value storage = make<RegionOp>(before, loc, init.getType());
    make<CopyOp>(before, loc, init, storage);
    // With -g the storage is the local the loop carries, from here on.
    if (mlir::Location local = loop.args[i].getLoc(); isLocal(local))
      make<DebugLocalOp>(before, local, mlir::ValueRange{storage});
    loop.inits[i]->set(storage);
    if (values[i] != loop.args[i])
      make<CopyOp>(end, loc, values[i], storage);
    loop.next[i]->set(storage);
  }
}

} // namespace

void giveCarriedArraysStorage(mlir::ModuleOp module) {
  // Inner loops first: what one hands back is then storage in its outer
  // loop's step.
  module.walk([](mlir::Operation *op) {
    if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(op))
      giveStorage(op);
  });
}

mlir::LogicalResult arrayResultsToBuffers(mlir::ModuleOp module) {
  // The functions to change, with the positions of their array results.
  std::map<std::string, std::vector<unsigned>> changed;
  bool failed = false;
  // An imported declaration nothing calls, such as a library function its
  // metaprograms called at expansion time, needs no calling convention.
  std::vector<mlir::func::FuncOp> unused;
  module.walk([&](mlir::func::FuncOp f) {
    std::vector<unsigned> at = arrayResults(f.getFunctionType());
    if (at.empty()) return;
    if (f.isExternal()) {
      if (mlir::SymbolTable::symbolKnownUseEmpty(f, module)) {
        unused.push_back(f);
        return;
      }
      // A function of another Pia module, by its link symbol: its module
      // compiled the definition through this same pass, so it is called
      // the same way, with the buffers after its parameters (#1562).
      if (!f.getSymName().starts_with("__pia$")) {
        f.emitError("a foreign function cannot return an array yet: '")
            << f.getSymName() << "'";
        failed = true;
        return;
      }
    }
    changed[f.getSymName().str()] = at;
  });
  if (failed) return mlir::failure();
  for (mlir::func::FuncOp f : unused)
    f.erase();
  if (changed.empty()) return mlir::success();

  // Each function takes one output buffer per array result, after its
  // own parameters, and each return copies into them.
  module.walk([&](mlir::func::FuncOp f) {
    auto it = changed.find(f.getSymName().str());
    if (it == changed.end()) return;
    const std::vector<unsigned> &at = it->second;
    mlir::FunctionType ft = f.getFunctionType();
    llvm::SmallVector<int64_t> where(at.begin(), at.end());
    if (f.isExternal()) {
      // A declaration: only its type changes.
      llvm::SmallVector<Type> inputs(ft.getInputs().begin(),
                                     ft.getInputs().end());
      llvm::SmallVector<Type> results;
      for (unsigned i = 0; i < ft.getNumResults(); ++i) {
        bool isArray = false;
        for (unsigned r : at)
          isArray |= r == i;
        if (isArray)
          continue;
        results.push_back(ft.getResult(i));
      }
      for (unsigned r : at)
        inputs.push_back(ft.getResult(r));
      llvm::SmallVector<mlir::DictionaryAttr> argAttrs;
      for (unsigned i = 0; i < ft.getNumInputs(); ++i)
        argAttrs.push_back(f.getArgAttrDict(i));
      llvm::SmallVector<mlir::DictionaryAttr> resAttrs;
      for (unsigned i = 0; i < ft.getNumResults(); ++i) {
        bool isArray = false;
        for (unsigned r : at)
          isArray |= r == i;
        if (!isArray)
          resAttrs.push_back(f.getResultAttrDict(i));
      }
      for (unsigned k = 0; k < at.size(); ++k)
        argAttrs.push_back(mlir::DictionaryAttr::get(f.getContext()));
      f.setFunctionType(
          mlir::FunctionType::get(f.getContext(), inputs, results));
      f.setAllArgAttrs(argAttrs);
      f.setAllResultAttrs(resAttrs);
      f->setAttr("pia.array_results",
                 mlir::DenseI64ArrayAttr::get(f.getContext(), where));
      return;
    }
    mlir::Block &entry = f.getBody().front();
    std::vector<Value> outs;
    llvm::SmallVector<unsigned> argIndices;
    llvm::SmallVector<Type> argTypes;
    llvm::SmallVector<mlir::DictionaryAttr> argAttrs;
    llvm::SmallVector<mlir::Location> argLocs;
    for (unsigned r : at) {
      argIndices.push_back(ft.getNumInputs());
      argTypes.push_back(ft.getResult(r));
      argAttrs.push_back(mlir::DictionaryAttr::get(f.getContext()));
      argLocs.push_back(f.getLoc());
    }
    (void)f.insertArguments(argIndices, argTypes, argAttrs, argLocs);
    for (unsigned k = 0; k < at.size(); ++k)
      outs.push_back(entry.getArgument(ft.getNumInputs() + k));
    llvm::BitVector drop(ft.getNumResults());
    for (unsigned r : at) drop.set(r);
    f.walk([&](mlir::func::ReturnOp ret) {
      mlir::OpBuilder b(ret);
      llvm::SmallVector<Value> keep;
      for (unsigned i = 0; i < ret.getNumOperands(); ++i) {
        if (!drop.test(i)) {
          keep.push_back(ret.getOperand(i));
          continue;
        }
        unsigned k = 0;
        while (at[k] != i) ++k;
        make<CopyOp>(b, ret.getLoc(), ret.getOperand(i), outs[k]);
      }
      make<mlir::func::ReturnOp>(b, ret.getLoc(), keep);
      ret.erase();
    });
    (void)f.eraseResults(drop);
    // Where the arrays were among the results, for a box's entry, which
    // calls the function through its new convention (Codegen.cpp).
    f->setAttr("pia.array_results",
               mlir::DenseI64ArrayAttr::get(f.getContext(), where));
  });

  // Each call makes the buffers in its caller's frame and reads the
  // arrays from them.
  module.walk([&](mlir::func::CallOp call) {
    auto it = changed.find(call.getCallee().str());
    if (it == changed.end()) return;
    const std::vector<unsigned> &at = it->second;
    mlir::OpBuilder b(call);
    llvm::SmallVector<Value> args(call.getOperands().begin(),
                                  call.getOperands().end());
    std::vector<Value> bufs;
    for (unsigned r : at) {
      Value buf = make<RegionOp>(b, call.getLoc(), call.getResult(r).getType());
      bufs.push_back(buf);
      args.push_back(buf);
    }
    llvm::SmallVector<Type> types;
    for (unsigned i = 0; i < call.getNumResults(); ++i) {
      bool isArray = false;
      for (unsigned r : at) isArray |= r == i;
      if (!isArray) types.push_back(call.getResult(i).getType());
    }
    auto next = make<mlir::func::CallOp>(b, call.getLoc(), call.getCallee(),
                                         types, args);
    next->setAttrs(call->getAttrs());
    unsigned kept = 0;
    for (unsigned i = 0; i < call.getNumResults(); ++i) {
      unsigned k = 0;
      bool isArray = false;
      for (; k < at.size(); ++k)
        if (at[k] == i) { isArray = true; break; }
      call.getResult(i).replaceAllUsesWith(isArray ? bufs[k]
                                                   : next.getResult(kept++));
    }
    call.erase();
  });
  return mlir::success();
}

} // namespace pia::codegen
