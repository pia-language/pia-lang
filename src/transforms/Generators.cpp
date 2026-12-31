#include "transforms/Generators.h"

#include <utility>

#include "dialect/ContractDialect.h"
#include "dialect/PiaDialect.h"
#include "mlir/Conversion/ControlFlowToSCF/ControlFlowToSCF.h"
#include "mlir/Conversion/SCFToControlFlow/SCFToControlFlow.h"
#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/ControlFlow/IR/ControlFlowOps.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/IR/Dominance.h"
#include "mlir/IR/IRMapping.h"
#include "mlir/IR/SymbolTable.h"
#include "mlir/Interfaces/ControlFlowInterfaces.h"
#include "mlir/Transforms/DialectConversion.h"
#include "mlir/Transforms/RegionUtils.h"
#include "support/Cat.h"
#include "transforms/ScalarizeRecords.h"
#include "transforms/SpecState.h"
#include "transforms/WaitLoc.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SetVector.h"

namespace pia::transforms {

namespace {

using mlir::Block;
using mlir::Location;
using mlir::OpBuilder;
using mlir::Operation;
using mlir::Type;
using mlir::Value;

// The bits a range type stores its bounds in.
constexpr unsigned kBoundWidth = 128;

constexpr llvm::StringLiteral kYielded = "pia.yielded";

// The states of a frame that are not a yield, which are numbered from 1.
constexpr uint32_t kDone = 0;
constexpr uint32_t kStart = 0xffffffff;

// Ops are created with the builder API of the LLVM in use.
template <typename Op, typename... Args>
Op make(OpBuilder &b, Location loc, Args &&...args) {
#if LLVM_VERSION_MAJOR >= 21
  return Op::create(b, loc, std::forward<Args>(args)...);
#else
  return b.create<Op>(loc, std::forward<Args>(args)...);
#endif
}

IntType stateType(mlir::MLIRContext *ctx) {
  return IntType::get(ctx, llvm::APInt(kBoundWidth, 0),
                      llvm::APInt(kBoundWidth, 0xffffffffu));
}

IntType usizeType(mlir::MLIRContext *ctx) {
  return IntType::get(ctx, llvm::APInt(kBoundWidth, 0),
                      llvm::APInt::getMaxValue(64).zext(kBoundWidth));
}

// The type a value is kept in the frame as: a loop's counter is a `usize`.
Type kept(Type t) {
  return mlir::isa<mlir::IndexType>(t) ? Type(usizeType(t.getContext())) : t;
}

// Whether the frame can keep a value of type `t`: a plain number or bool, or
// an array, whose elements the frame holds.
bool plain(Type t) {
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return plain(a.getElementType());
  return mlir::isa<IntType, mlir::FloatType, mlir::IndexType>(t) ||
         t.isInteger(1);
}

// What only the proof reads goes: contracts, and calls made in them.
void eraseProof(mlir::func::FuncOp f) {
  llvm::SmallVector<Operation *> ops;
  f.walk<mlir::WalkOrder::PreOrder>([&](Operation *op) {
    if (mlir::isa<contract::ContractDialect>(op->getDialect()) ||
        op->hasAttr("pia.in_contract")) {
      ops.push_back(op);
      return mlir::WalkResult::skip();
    }
    return mlir::WalkResult::advance();
  });
  for (Operation *op : llvm::reverse(ops))
    if (op->use_empty() && !op->hasTrait<mlir::OpTrait::IsTerminator>())
      op->erase();
}

// Each yield as one op, and no count of them: the writes to the proof's
// buffer, one for each field, end with the count's increment (Generators.h
// in src/irgen).
void gatherYields(mlir::func::FuncOp f) {
  llvm::SmallVector<AddOp> counts;
  f.walk([&](AddOp add) {
    if (add->hasAttr(kYielded))
      counts.push_back(add);
  });
  for (AddOp add : counts) {
    llvm::SmallVector<StoreOp> stores;
    for (Operation *op = add->getPrevNode(); op; op = op->getPrevNode()) {
      if (mlir::isa<AddOp>(op) && op->hasAttr(kYielded))
        break;
      auto store = mlir::dyn_cast<StoreOp>(op);
      if (store && (store->hasAttr(kYielded)))
        stores.push_back(store);
    }
    llvm::SmallVector<Value> values;
    for (StoreOp s : llvm::reverse(stores))
      values.push_back(s.getValue());
    OpBuilder b(add);
    make<GeneratorYieldOp>(b, add.getLoc(), values);
    for (StoreOp s : stores)
      s.erase();
    add.getResult().replaceAllUsesWith(add.getLhs());
    add.erase();
  }
  f.walk([](mlir::func::ReturnOp r) { r->setOperands({}); });
}

// On a `pia.debug_local` that names one value, a local or a field of one,
// from where it stands on.
constexpr llvm::StringLiteral kHere = "pia.here";
// On a `pia.debug_local` that says what a local in scope at a yield holds
// there, beside those an assignment leaves.
constexpr llvm::StringLiteral kAtYield = "pia.at_yield";

// A local in scope at a yield, or one field of it, for the debugger: a
// location named `q` or `q.x`, whose metadata has the whole local's type
// (`debugName` in src/irgen/Gen.cpp).
struct Named {
  Location loc;
  Type type; // of the field, or of the local
};

// `t`'s fields that are no records, as ScalarizeRecords lists them.
void fieldsOf(Type t, const std::string &name,
              llvm::SmallVectorImpl<std::pair<std::string, Type>> &out) {
  auto r = mlir::dyn_cast<RecordType>(t);
  if (!r) {
    out.push_back({name, t});
    return;
  }
  for (auto [field, type] : llvm::zip(r.getFieldNames(), r.getFieldTypes()))
    fieldsOf(type, cat(name, ".", field.getValue().str()), out);
}

// `loc`, a place in a waited function whose code stands where it is waited
// on, and that wait: src/transforms/WaitLoc.h.
Location ownPlace(Location loc) {
  WaitedAt w = waitedAt(loc);
  return w ? w.own : loc;
}

// `to`, at the same depth of waits as `loc`.
Location asDeepAs(Location loc, Location to) {
  WaitedAt w = waitedAt(loc);
  return w ? inWait(to, w.function, w.wait) : to;
}

// The name and type of each operand of `op`.
llvm::SmallVector<Named> namesOf(DebugLocalOp op) {
  auto n = mlir::dyn_cast<mlir::NameLoc>(ownPlace(op.getLoc()));
  auto f =
      n ? mlir::dyn_cast<mlir::FusedLoc>(n.getChildLoc()) : mlir::FusedLoc();
  auto meta = f ? mlir::dyn_cast_or_null<mlir::DictionaryAttr>(f.getMetadata())
                : mlir::DictionaryAttr();
  auto type = meta ? meta.getAs<mlir::TypeAttr>("type") : mlir::TypeAttr();
  if (!type)
    return {};
  llvm::SmallVector<std::pair<std::string, Type>> fields;
  fieldsOf(type.getValue(), n.getName().str(), fields);
  // A waited function's parameter is named for each field by itself.
  if (op.getValues().size() == 1 && (op->hasAttr(kHere) || fields.size() != 1))
    return {{op.getLoc(), op.getValues()[0].getType()}};
  if (fields.size() != op.getValues().size())
    return {};
  llvm::SmallVector<Named> out;
  for (auto &[name, t] : fields)
    out.push_back(
        {asDeepAs(op.getLoc(),
                  mlir::NameLoc::get(
                      mlir::StringAttr::get(op.getContext(), name), f)),
         t});
  return out;
}

// `loc` without the names it carries.
Location unnamed(Location loc) {
  if (WaitedAt w = waitedAt(loc))
    return inWait(unnamed(w.own), w.function, w.wait);
  if (!loc->findInstanceOf<mlir::NameLoc>())
    return loc;
  if (auto at = loc->findInstanceOf<mlir::FileLineColLoc>())
    return at;
  return mlir::UnknownLoc::get(loc.getContext());
}

constexpr llvm::StringLiteral kWaited = "pia.waited";
constexpr llvm::StringLiteral kMaySuspend = "pia.suspends";
constexpr llvm::StringLiteral kStatic = "pia.static";
constexpr llvm::StringLiteral kPerThread = "pia.per_thread";

// The foreign function that stands for stopping until something resumes the
// task, `pause` of Pia.Task. No such function exists: the splitter puts a
// suspension point in place of each call.
constexpr llvm::StringLiteral kPause = "pia_task_pause";

// With -g, the ops before `call` that name the locals in scope there.
llvm::SmallVector<DebugLocalOp> namesBefore(mlir::func::CallOp call) {
  llvm::SmallVector<DebugLocalOp> out;
  for (Operation *op = call->getPrevNode(); op; op = op->getPrevNode()) {
    auto d = mlir::dyn_cast<DebugLocalOp>(op);
    if (!d || !d->hasAttr(kAtYield))
      break;
    out.push_back(d);
  }
  std::reverse(out.begin(), out.end());
  return out;
}

// With -g, names each parameter of a waited function, `args`, which `b` is
// at the start of, and gives each place in `body` the wait `at` it stands
// at.
void placeInWait(Block &body, mlir::func::FuncOp callee, Location at,
                 llvm::ArrayRef<DebugLocalOp> around) {
  mlir::MLIRContext *ctx = callee.getContext();
  mlir::Attribute function =
      waitedFunction(callee.getSymName(), callee.getLoc());
  at = unnamed(at);
  body.walk([&](Operation *op) {
    op->setLoc(inWait(op->getLoc(), function, at));
    for (mlir::Region &r : op->getRegions())
      for (Block &b : r)
        for (mlir::BlockArgument a : b.getArguments())
          a.setLoc(inWait(a.getLoc(), function, at));
  });
  llvm::SmallVector<std::pair<Value, Location>> params;
  std::map<std::string, int64_t> numbers;
  for (mlir::BlockArgument a : body.getArguments()) {
    auto n = mlir::dyn_cast<mlir::NameLoc>(a.getLoc());
    auto f =
        n ? mlir::dyn_cast<mlir::FusedLoc>(n.getChildLoc()) : mlir::FusedLoc();
    auto meta =
        f ? mlir::dyn_cast_or_null<mlir::DictionaryAttr>(f.getMetadata())
          : mlir::DictionaryAttr();
    if (!meta || !meta.get("type") || a.use_empty())
      continue;
    std::string root = n.getName().getValue().split('.').first.str();
    int64_t number =
        numbers.try_emplace(root, int64_t(numbers.size()) + 1).first->second;
    mlir::Builder b(ctx);
    llvm::SmallVector<mlir::NamedAttribute> more(meta.getValue());
    more.push_back(b.getNamedAttr("arg", b.getI64IntegerAttr(number)));
    params.push_back(
        {a,
         inWait(mlir::NameLoc::get(n.getName(), mlir::FusedLoc::get(
                                                    ctx, f.getLocations(),
                                                    b.getDictionaryAttr(more))),
                function, at)});
  }
  auto name = [&](OpBuilder &b) {
    for (auto &[v, loc] : params)
      make<DebugLocalOp>(b, loc, mlir::ValueRange{v})
          ->setAttr(kHere, b.getUnitAttr());
  };
  // Where it stops, the locals of what waits on it are in scope too.
  body.walk([&](mlir::func::CallOp c) {
    if (!c->hasAttr(kWaited))
      return;
    OpBuilder b(c);
    for (auto &[v, loc] : params)
      make<DebugLocalOp>(b, loc, mlir::ValueRange{v})
          ->setAttr(kAtYield, b.getUnitAttr());
    for (DebugLocalOp d : around)
      b.clone(*d.getOperation());
  });
  OpBuilder b = OpBuilder::atBlockBegin(&body);
  name(b);
}

// Puts what each waited call runs in its place, and what that waits on, so
// that one frame holds them all and resuming goes straight to where the
// innermost one stopped. No function waits on itself (Suspends.h), so this
// ends.
mlir::LogicalResult inlineWaits(mlir::func::FuncOp f, mlir::ModuleOp module) {
  for (;;) {
    mlir::func::CallOp call;
    f.walk([&](mlir::func::CallOp c) {
      if (!c->hasAttr(kWaited))
        return mlir::WalkResult::advance();
      call = c;
      return mlir::WalkResult::interrupt();
    });
    if (!call)
      return mlir::success();
    OpBuilder b(call);
    auto callee = module.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
    if (!callee)
      return mlir::failure();
    if (auto c = callee->getAttrOfType<mlir::StringAttr>("pia.extern")) {
      if (c.getValue() != kPause || call->getNumResults() != 0)
        return mlir::failure();
      make<GeneratorYieldOp>(b, call.getLoc(), mlir::ValueRange{});
      call.erase();
      continue;
    }
    if (callee.isExternal() || !callee.getBody().hasOneBlock())
      return mlir::failure();
    mlir::func::FuncOp copy = callee.clone();
    eraseProof(copy);
    Block &body = copy.getBody().front();
    bool named = call.getLoc()->findInstanceOf<mlir::NameLoc>() ||
                 mlir::isa_and_nonnull<DebugLocalOp>(call->getPrevNode()) ||
                 llvm::any_of(body.getArguments(), [](mlir::BlockArgument a) {
                   return mlir::isa<mlir::NameLoc>(a.getLoc());
                 });
    if (named)
      placeInWait(body, callee, call.getLoc(), namesBefore(call));
    auto ret = mlir::cast<mlir::func::ReturnOp>(body.getTerminator());
    if (ret->getNumOperands() != call->getNumResults()) {
      copy.erase();
      return mlir::failure();
    }
    for (auto [arg, v] :
         llvm::zip_equal(body.getArguments(), call->getOperands()))
      arg.replaceAllUsesWith(v);
    llvm::SmallVector<Value> results(ret->getOperands());
    call->replaceAllUsesWith(results);
    ret.erase();
    call->getBlock()->getOperations().splice(call->getIterator(),
                                             body.getOperations());
    if (auto n = mlir::dyn_cast<mlir::NameLoc>(ownPlace(call.getLoc()));
        n && results.size() == 1 && !results[0].use_empty() &&
        mlir::isa<mlir::FusedLoc>(n.getChildLoc()))
      make<DebugLocalOp>(b, call.getLoc(), mlir::ValueRange(results))
          ->setAttr(kHere, b.getUnitAttr());
    call.erase();
    copy.erase();
  }
}

bool suspends(Operation *op) {
  return op
      ->walk([](GeneratorYieldOp) { return mlir::WalkResult::interrupt(); })
      .wasInterrupted();
}

// Loops and branches that hold a yield become blocks; the rest stay as
// they are, so what LLVM knows of them does too.
mlir::LogicalResult openLoops(mlir::func::FuncOp f) {
  mlir::ConversionTarget target(*f.getContext());
  target.markUnknownOpDynamicallyLegal([](Operation *) { return true; });
  target.addDynamicallyLegalDialect<mlir::scf::SCFDialect>([](Operation *op) {
    Operation *of =
        op->hasTrait<mlir::OpTrait::IsTerminator>() ? op->getParentOp() : op;
    return !mlir::isa<mlir::scf::SCFDialect>(of->getDialect()) || !suspends(of);
  });
  mlir::RewritePatternSet patterns(f.getContext());
  mlir::populateSCFToControlFlowConversionPatterns(patterns);
  return mlir::applyPartialConversion(f, target, std::move(patterns));
}

// The op of `region` itself that `op` is in.
Operation *topOp(mlir::Region &region, Operation *op) {
  while (op->getParentRegion() != &region)
    op = op->getParentOp();
  return op;
}

// Whether only proofs read a value of type `t`, such as an `int`, which is
// nothing in code.
bool proofOnly(Type t) {
  return mlir::isa<UnboundedIntType, RealType, SortType, NamesType>(t);
}

// Whether `v` is cheaper to compute again than to keep: a constant, or a
// parameter's length, or a conversion of one.
bool recomputed(Value v, Block *entry) {
  if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v))
    return arg.getOwner() == entry;
  Operation *op = v.getDefiningOp();
  if (op->hasTrait<mlir::OpTrait::ConstantLike>())
    return true;
  return mlir::isa<LenOp, FromIndexOp, ToIndexOp, ErasedOp>(op) &&
         llvm::all_of(op->getOperands(),
                      [&](Value o) { return recomputed(o, entry); });
}

// A copy of `v` for `at`, in its block.
Value recompute(Value v, OpBuilder &b, Block *entry) {
  if (mlir::isa<mlir::BlockArgument>(v))
    return v;
  Operation *op = v.getDefiningOp();
  mlir::IRMapping map;
  for (Value o : op->getOperands())
    map.map(o, recompute(o, b, entry));
  Operation *copy = b.clone(*op, map);
  return copy->getResult(mlir::cast<mlir::OpResult>(v).getResultNumber());
}

// Whether `v` is the buffer of a static, which is the program's and which the
// function takes after its own parameters.
bool isStatic(Value v) {
  auto arg = mlir::dyn_cast<mlir::BlockArgument>(v);
  if (!arg || !arg.getOwner()->isEntryBlock())
    return false;
  auto f = mlir::dyn_cast<mlir::func::FuncOp>(arg.getOwner()->getParentOp());
  return f && f.getArgAttr(arg.getArgNumber(), kStatic);
}

unsigned staticsOf(mlir::func::FuncOp f) {
  return llvm::count_if(f.getArguments(), isStatic);
}

// The slices in `f` that may view an array `f` holds, whose storage is in its
// frame. A slice an op makes may view whatever the op was given.
llvm::DenseSet<Value> slicesOfLocals(mlir::func::FuncOp f) {
  llvm::DenseSet<Value> inside;
  bool changed = true;
  auto add = [&](Value v) {
    if (mlir::isa<SliceType>(v.getType()))
      changed |= inside.insert(v).second;
  };
  auto local = [&](Value v) {
    // What stands for a `spec` argument has no storage to view.
    return (mlir::isa<ArrayType>(v.getType()) && !isStatic(v) &&
            !v.getDefiningOp<ErasedOp>()) ||
           inside.contains(v);
  };
  while (changed) {
    changed = false;
    f.walk([&](Operation *op) {
      if (auto branch = mlir::dyn_cast<mlir::BranchOpInterface>(op)) {
        for (unsigned i = 0; i < op->getNumSuccessors(); ++i)
          for (auto [from, to] : llvm::zip_equal(
                   branch.getSuccessorOperands(i).getForwardedOperands(),
                   op->getSuccessor(i)->getArguments()))
            if (local(from))
              add(to);
        return;
      }
      if (llvm::none_of(op->getOperands(), local))
        return;
      llvm::for_each(op->getResults(), add);
      for (mlir::Region &r : op->getRegions())
        for (Block &b : r)
          llvm::for_each(b.getArguments(), add);
      // What a store writes, a load from the same buffer may read.
      if (mlir::isa<StoreOp>(op))
        llvm::for_each(op->getOperands(), add);
      // What a loop or an `if` ends with is its result, and may be what its
      // next turn starts with.
      if (op->hasTrait<mlir::OpTrait::IsTerminator>() &&
          op->getParentOp() != f) {
        llvm::for_each(op->getParentOp()->getResults(), add);
        for (mlir::Region &r : op->getParentOp()->getRegions())
          for (Block &b : r)
            llvm::for_each(b.getArguments(), add);
      }
    });
  }

  return inside;
}

// A generator's body as blocks, each yield followed by a branch to the
// block it resumes at. The body starts at a block, resumes at some, and goes
// on at others that it reaches from two of these: each is a state, and
// every other block belongs to the one state it is reached from. What a state
// reads and does not make, besides the parameters, its first block takes as
// arguments (#1984).
struct Blocks {
  mlir::func::FuncOp f;
  // Whether it is a function run as a task, which stops with no value and
  // returns one.
  bool task = false;
  struct Yield {
    GeneratorYieldOp op;
    Block *after;
    // With -g, the locals the arguments of `after` are.
    llvm::SmallVector<std::pair<unsigned, Named>> locals;
  };
  llvm::SmallVector<Yield> yields;
  // The states that are neither the start nor after a yield.
  llvm::SmallVector<Block *> joins;
  // The type of each slot that keeps a value between states: first those of
  // the frame, which a yield needs, then more that only joins do.
  llvm::SmallVector<Type> slots;
  size_t frameSlots = 0;
  // The slot of each argument of a state's first block.
  llvm::DenseMap<Block *, llvm::SmallVector<unsigned>> slotsOf;
  // With -g, the local each argument of a loop's block is.
  llvm::SmallVector<std::pair<mlir::BlockArgument, Location>> carried;

  ~Blocks() {
    if (f)
      f->erase();
  }

  mlir::LogicalResult build(mlir::func::FuncOp body) {
    f = mlir::cast<mlir::func::FuncOp>(body->clone());
    auto module = body->getParentOfType<mlir::ModuleOp>();
    eraseProof(f);
    task = body->hasAttr(kMaySuspend);
    // Running a step of it is an ordinary call.
    f->removeAttr(kMaySuspend);
    if (!task)
      gatherYields(f);
    else if (mlir::failed(inlineWaits(f, module)))
      return mlir::failure();
    if (mlir::failed(openLoops(f)))
      return mlir::failure();
    mlir::Region &region = f.getBody();
    Block *entry = &region.front();
    llvm::SmallVector<GeneratorYieldOp> ops(
        region.getOps<GeneratorYieldOp>().begin(),
        region.getOps<GeneratorYieldOp>().end());
    readNames(ops);
    for (GeneratorYieldOp op : ops) {
      Block *from = op->getBlock();
      Block *after = from->splitBlock(std::next(op->getIterator()));
      OpBuilder b = OpBuilder::atBlockEnd(from);
      make<mlir::cf::BranchOp>(b, op.getLoc(), after);
    }
    mlir::IRRewriter rw(f.getContext());
    (void)mlir::eraseUnreachableBlocks(rw, f->getRegions());
    forgetErased();
    recomputeReads(entry);
    // The arguments of blocks that only carry the count around go too.
    (void)mlir::runRegionDCE(rw, f->getRegions());
    forgetErased();
    for (Block &b : region)
      for (mlir::BlockArgument a : b.getArguments())
        if (&b != entry && a.getLoc()->findInstanceOf<mlir::NameLoc>())
          carried.push_back({a, a.getLoc()});
    findStates(entry);
    passLive(entry);
    for (GeneratorYieldOp op : region.getOps<GeneratorYieldOp>()) {
      Yield y{op, op->getBlock()->getSuccessor(0), {}};
      llvm::DenseSet<mlir::Attribute> seen;
      for (auto &[value, named] : names_[op])
        for (auto [i, v] : llvm::enumerate(kept_[y.after]))
          if (v == value &&
              seen
                  .insert(mlir::LocationAttr(asDeepAs(
                      named.loc, mlir::NameLoc::get(mlir::cast<mlir::NameLoc>(
                                                        ownPlace(named.loc))
                                                        .getName()))))
                  .second)
            y.locals.push_back({unsigned(i), named});
      yields.push_back(std::move(y));
    }
    return mlir::success();
  }

  // Chooses the slot of each value a state starts with. The frame has those
  // of `given`, which the proof over type parameters found for a generic one,
  // so an instance may leave some unused; more are added as they are needed.
  void place(llvm::ArrayRef<Type> given) {
    slots.assign(given.begin(), given.end());
    llvm::SmallVector<Block *> resumed;
    for (const Yield &y : yields)
      resumed.push_back(y.after);
    placeValues(resumed);
    frameSlots = slots.size();
    placeValues(joins);
  }

private:
  // The values the locals in scope at each yield hold, by the ops IRGen
  // left before it. The ops go before anything looks at what is live, so
  // the frame is the same with and without -g.
  llvm::DenseMap<Operation *, llvm::SmallVector<std::pair<Value, Named>>>
      names_;
  // What each block that resumes the body was given by `passLive`.
  llvm::DenseMap<Block *, llvm::SmallVector<Value>> kept_;

  // The value each op that names one where it is made is about. The op only
  // marks the place until the frame is settled, so that naming a value
  // never keeps it.
  llvm::DenseMap<Operation *, Value> here_;

  void readNames(llvm::ArrayRef<GeneratorYieldOp> ops) {
    for (GeneratorYieldOp op : ops)
      for (Operation *at = op->getPrevNode();
           at && !mlir::isa<GeneratorYieldOp>(at); at = at->getPrevNode())
        if (auto d = mlir::dyn_cast<DebugLocalOp>(at);
            d && d->hasAttr(kAtYield))
          for (auto [v, named] : llvm::zip(d.getValues(), namesOf(d))) {
            names_[op].push_back({v, named});
            // A loop's counter may stay in the frame as the index it is.
            if (auto i = v.getDefiningOp<FromIndexOp>())
              names_[op].push_back({i->getOperand(0), named});
          }
    f.walk([&](DebugLocalOp d) {
      // What an assignment gives a local, each field of a record by itself.
      if (!d->hasAttr(kAtYield) && !d->hasAttr(kHere)) {
        OpBuilder b(d);
        for (auto [v, named] : llvm::zip(d.getValues(), namesOf(d))) {
          auto one = make<DebugLocalOp>(b, named.loc, mlir::ValueRange{});
          one->setAttr(kHere, b.getUnitAttr());
          here_[one] = v;
        }
      }
      if (!d->hasAttr(kHere)) {
        d.erase();
        return;
      }
      here_[d] = d.getValues()[0];
      d->setOperands({});
    });
  }

  // Drops each value a pass has erased, before another takes its address.
  void forgetErased() {
    if (names_.empty() && here_.empty())
      return;
    llvm::DenseSet<Value> here;
    f.walk([&](Block *b) {
      here.insert(b->args_begin(), b->args_end());
      for (Operation &op : *b)
        here.insert(op.result_begin(), op.result_end());
    });
    for (auto &[op, list] : names_)
      llvm::erase_if(list, [&](auto &n) { return !here.contains(n.first); });
    for (auto &[op, v] : here_)
      if (!here.contains(v))
        v = Value();
  }

  void recomputeReads(Block *entry) {
    mlir::Region &region = f.getBody();
    llvm::SmallVector<mlir::OpOperand *> reads;
    region.walk([&](Operation *op) {
      for (mlir::OpOperand &o : op->getOpOperands())
        reads.push_back(&o);
    });
    for (mlir::OpOperand *o : reads) {
      Value v = o->get();
      Operation *user = topOp(region, o->getOwner());
      if (v.getParentRegion() != &region ||
          v.getParentBlock() == user->getBlock())
        continue;
      OpBuilder b(user);
      if (proofOnly(v.getType())) {
        o->set(make<ErasedOp>(b, v.getLoc(), v.getType()));
        continue;
      }
      if (mlir::isa<mlir::BlockArgument>(v) || !recomputed(v, entry))
        continue;
      o->set(recompute(v, b, entry));
    }
  }

  // The state each block belongs to, by its first block.
  llvm::DenseMap<Block *, Block *> state_;

  void findStates(Block *entry) {
    mlir::Region &region = f.getBody();
    llvm::DenseSet<Block *> states = {entry};
    for (GeneratorYieldOp op : region.getOps<GeneratorYieldOp>())
      states.insert(op->getBlock()->getSuccessor(0));
    for (bool found = true; found;) {
      found = false;
      state_.clear();
      for (Block *b : states)
        state_[b] = b;
      for (bool changed = true; changed;) {
        changed = false;
        for (Block &b : region) {
          if (states.contains(&b))
            continue;
          for (Block *p : b.getPredecessors()) {
            Block *from = state_.lookup(p);
            if (!from)
              continue;
            Block *&to = state_[&b];
            changed |= !to;
            if (!to)
              to = from;
            else if (to != from) {
              found = changed = states.insert(&b).second;
              to = &b;
              joins.push_back(&b);
              break;
            }
          }
        }
      }
    }
  }

  // The values of other blocks, no parameters, that `b` or a block after it
  // reads, in the order they are made.
  using Live = llvm::DenseMap<Block *, llvm::SmallVector<Value>>;

  void passLive(Block *entry) {
    mlir::Region &region = f.getBody();
    llvm::DenseMap<Value, unsigned> order;
    for (Block &b : region) {
      for (Value a : b.getArguments())
        order.try_emplace(a, order.size());
      for (Operation &op : b)
        for (Value r : op.getResults())
          order.try_emplace(r, order.size());
    }
    llvm::DenseMap<Block *, llvm::DenseSet<Value>> live;
    auto add = [&](Block *b, Value v) {
      return v.getParentRegion() == &region && v.getParentBlock() != b &&
             !isParameter(v, entry) && live[b].insert(v).second;
    };
    for (Block &b : region)
      b.walk([&](Operation *op) {
        for (Value v : op->getOperands())
          add(&b, v);
      });
    for (bool changed = true; changed;) {
      changed = false;
      for (Block &b : llvm::reverse(region))
        for (Block *s : b.getSuccessors()) {
          llvm::SmallVector<Value> from(live[s].begin(), live[s].end());
          for (Value v : from)
            changed |= add(&b, v);
        }
    }
    Live sorted;
    llvm::DenseMap<Block *, llvm::DenseMap<Value, Value>> args;
    kept_ = llvm::DenseMap<Block *, llvm::SmallVector<Value>>();
    for (Block &b : region) {
      if (state_.lookup(&b) != &b)
        continue;
      llvm::SmallVector<Value> vs(live[&b].begin(), live[&b].end());
      llvm::sort(vs, [&](Value x, Value y) { return order[x] < order[y]; });
      for (Value v : vs)
        args[&b][v] = b.addArgument(v.getType(), v.getLoc());
      kept_[&b] = vs;
      sorted[&b] = std::move(vs);
    }
    for (Block &b : region) {
      llvm::DenseMap<Value, Value> &here = args[state_.lookup(&b)];
      auto now = [&](Value v) {
        auto it = here.find(v);
        return it == here.end() ? v : it->second;
      };
      b.walk([&](Operation *op) {
        for (mlir::OpOperand &o : op->getOpOperands())
          o.set(now(o.get()));
      });
      for (auto d : llvm::make_early_inc_range(b.getOps<DebugLocalOp>())) {
        Value v = here_.lookup(d);
        if (v && state_.lookup(v.getParentBlock()) != state_.lookup(&b) &&
            !isParameter(v, entry))
          v = here.lookup(v);
        if (v)
          d->setOperands({v});
        else
          d.erase();
      }
      auto branch = mlir::dyn_cast<mlir::BranchOpInterface>(b.getTerminator());
      if (!branch)
        continue;
      for (unsigned i = 0; i < branch->getNumSuccessors(); ++i) {
        llvm::SmallVector<Value> more;
        for (Value v : sorted[branch->getSuccessor(i)])
          more.push_back(now(v));
        branch.getSuccessorOperands(i).append(more);
      }
    }
  }

  // The slot each value took first.
  llvm::DenseMap<Value, unsigned> home_;
  // The values each slot is the home of.
  llvm::SmallVector<llvm::SmallVector<Value>> homeOf_;

  // Gives each value that the states of `blocks` start with a slot, with no
  // more slots than the state that needs most of a type. A value has the same
  // slot in every state where that can be, so that going from one to the next
  // moves only what changed.
  void placeValues(llvm::ArrayRef<Block *> blocks) {
    // What each state starts with, by the values the body made: its first
    // block's own arguments, then what `passLive` gave it.
    llvm::SmallVector<llvm::SmallVector<Value>> starts;
    llvm::DenseMap<Value, llvm::SmallVector<unsigned>> in;
    for (Block *b : blocks) {
      llvm::ArrayRef<Value> given = kept_[b];
      llvm::SmallVector<Value> vs;
      for (Value a : b->getArguments().drop_back(given.size()))
        vs.push_back(a);
      llvm::append_range(vs, given);
      llvm::SmallVector<bool> taken(slots.size(), false);
      for (Value v : vs) {
        in[v].push_back(starts.size());
        unsigned k = 0;
        while (k < taken.size() && (taken[k] || slots[k] != kept(v.getType())))
          ++k;
        if (k == taken.size()) {
          slots.push_back(kept(v.getType()));
          taken.push_back(true);
        }
        taken[k] = true;
      }
      starts.push_back(std::move(vs));
    }
    homeOf_.resize(slots.size());
    for (auto [b, vs] : llvm::zip_equal(blocks, starts)) {
      llvm::SmallVector<bool> taken(slots.size(), false);
      llvm::SmallVector<unsigned> at(vs.size(), slots.size());
      for (auto [i, v] : llvm::enumerate(vs))
        if (auto it = home_.find(v); it != home_.end() && !taken[it->second]) {
          at[i] = it->second;
          taken[at[i]] = true;
        }
      for (auto [i, v] : llvm::enumerate(vs)) {
        if (at[i] != slots.size())
          continue;
        // What is in a state with it, wherever that is.
        llvm::DenseSet<Value> beside;
        for (unsigned s : in[v])
          beside.insert(starts[s].begin(), starts[s].end());
        for (unsigned k = 0; k < slots.size(); ++k) {
          if (taken[k] || slots[k] != kept(v.getType()))
            continue;
          bool alone = llvm::none_of(
              homeOf_[k], [&](Value o) { return beside.contains(o); });
          if (alone || at[i] == slots.size())
            at[i] = k;
          if (alone)
            break;
        }
        taken[at[i]] = true;
        if (home_.try_emplace(v, at[i]).second)
          homeOf_[at[i]].push_back(v);
      }
      slotsOf[b] = std::move(at);
    }
  }

  static bool isParameter(Value v, Block *entry) {
    return mlir::isa<mlir::BlockArgument>(v) && v.getParentBlock() == entry;
  }
};

// Lifts blocks back to structured loops. A value no path has given yet is
// `pia.erased`, which every type of Pia's lowers.
struct Lift : mlir::ControlFlowToSCFTransformation {
  Value getUndefValue(Location loc, OpBuilder &b, Type type) override {
    return make<ErasedOp>(b, loc, type);
  }
};

} // namespace

void eraseProofs(mlir::ModuleOp module) {
  for (auto f : module.getOps<mlir::func::FuncOp>())
    eraseProof(f);
  eraseSpecState(module);
}

std::optional<llvm::SmallVector<Type>>
generatorSlots(mlir::func::FuncOp body, std::optional<GeneratorError> &error) {
  Blocks blocks;
  if (mlir::failed(blocks.build(body))) {
    error = {"this generator's body cannot be split at its yields",
             body.getLoc()};
    return std::nullopt;
  }
  llvm::DenseSet<Value> inside;
  if (blocks.task) {
    inside = slicesOfLocals(blocks.f);
    // A task it spawned, whose handle does not show what it borrows.
    blocks.f.walk([&](mlir::func::CallOp call) {
      if (!error && call->hasAttr("pia.lends_on") &&
          llvm::any_of(call.getOperands(),
                       [&](Value v) { return inside.contains(v); }))
        error = {"a spawned task cannot borrow an array that the function "
                 "that spawns it holds itself: the array is in a frame that "
                 "may move while that function waits; borrow one from the "
                 "caller, or one on the heap",
                 call.getLoc()};
    });
    if (error)
      return std::nullopt;
  }
  for (const Blocks::Yield &y : blocks.yields) {
    for (mlir::BlockArgument a : y.after->getArguments()) {
      if (blocks.task && mlir::isa<SliceType>(a.getType())) {
        if (inside.contains(a)) {
          error = {"a task's frame cannot keep a slice of an array that it "
                   "holds itself across a 'wait': the frame may move while "
                   "the task is stopped; take the slice again after the "
                   "'wait'",
                   a.getLoc()};
          return std::nullopt;
        }
      } else if (!plain(a.getType())) {
        error = {"a generator's frame keeps numbers, bools and arrays across a "
                 "'yield' for now, not a slice taken before it; take the "
                 "slice again after the 'yield'",
                 a.getLoc()};
        return std::nullopt;
      }
    }
  }
  blocks.place({});
  blocks.slots.truncate(blocks.frameSlots);
  return blocks.slots;
}

namespace {

// With -g: says which local each block's arguments are where the block
// starts, and takes the names off the arguments. Lifting the blocks back to
// loops merges the arguments of several blocks into one, which is then none
// of the locals.
void nameLocals(Blocks &blocks) {
  auto here = [](Value v, Location loc) {
    OpBuilder b(v.getContext());
    b.setInsertionPointToStart(v.getParentBlock());
    if (Operation *op = v.getDefiningOp())
      b.setInsertionPointAfter(op);
    make<DebugLocalOp>(b, loc, mlir::ValueRange{v});
  };
  for (auto &[arg, loc] : blocks.carried)
    if (!mlir::isa<mlir::IndexType>(arg.getType()))
      here(arg, loc);
  for (Blocks::Yield &y : blocks.yields)
    for (auto &[i, named] : y.locals) {
      Value v = y.after->getArgument(i);
      // A loop's counter may be the index it is: a conversion would be one
      // more instruction for the optimiser to weigh.
      if (v.getType() == named.type ||
          (mlir::isa<mlir::IndexType>(v.getType()) &&
           mlir::isa<IntType>(named.type)))
        here(v, named.loc);
    }
  for (Block &b : llvm::drop_begin(blocks.f.getBody()))
    for (mlir::BlockArgument a : b.getArguments())
      a.setLoc(unnamed(a.getLoc()));
}

// What the frame of `op`'s generator holds at each of its yields, for the
// debugger (src/codegen/DebugInfo.cpp): the place of each, in the order of
// their states, with the slots in use and the local each one is.
mlir::Attribute debugFrame(GeneratorOp op, const Blocks &blocks) {
  mlir::Builder b(op.getContext());
  llvm::SmallVector<mlir::Attribute> yields;
  for (const Blocks::Yield &y : blocks.yields) {
    llvm::ArrayRef<unsigned> at = blocks.slotsOf.find(y.after)->second;
    llvm::SmallVector<int64_t> used;
    llvm::SmallVector<mlir::Attribute> locals;
    for (auto &[i, named] : y.locals) {
      used.push_back(at[i]);
      locals.push_back(mlir::LocationAttr(named.loc));
    }
    yields.push_back(b.getDictionaryAttr(
        {b.getNamedAttr("at", mlir::LocationAttr(y.op->getLoc())),
         b.getNamedAttr("slots", b.getDenseI64ArrayAttr(used)),
         b.getNamedAttr("locals", b.getArrayAttr(locals))}));
  }
  llvm::SmallVector<mlir::NamedAttribute> out{
      b.getNamedAttr("type", op->getAttr("pia.frame")),
      b.getNamedAttr("yields", b.getArrayAttr(yields))};
  if (blocks.task)
    out.push_back(b.getNamedAttr(
        "task",
        b.getI64IntegerAttr(mlir::func::FuncOp(blocks.f).getNumResults())));
  return b.getDictionaryAttr(out);
}

// The function that is made of f'body: `f.body`, as a debugger shows it, and
// `f.body<u32>` for an instance.
std::string codeName(llvm::StringRef body) {
  auto [name, instance] = body.split("'body");
  return cat(name.str(), ".body", instance.str());
}

// How many values the frame of `body` has for what it yields, or for what a
// task returns. A generator's last parameters are the proof's buffers.
unsigned itemsOf(mlir::func::FuncOp body) {
  if (body->hasAttr(kMaySuspend))
    return body.getNumResults();
  unsigned items = 0;
  for (unsigned i = body.getNumArguments();
       i > 0 && body.getArgAttr(i - 1, "pia.sequence"); --i)
    ++items;
  return items;
}

// f.body, from the frame to the frame, for the body `body` with `params`
// values of parameters. Null after an error.
mlir::func::FuncOp codeOf(mlir::ModuleOp module, mlir::func::FuncOp body,
                          llvm::ArrayRef<Type> frame, llvm::StringRef name,
                          GeneratorOp op,
                          llvm::SmallVectorImpl<mlir::Attribute> &debug) {
  mlir::MLIRContext *ctx = module.getContext();
  Blocks blocks;
  if (mlir::failed(blocks.build(body))) {
    body.emitError("a generator's body could not be split");
    return nullptr;
  }
  mlir::func::FuncOp f = blocks.f;
  mlir::Region &region = f.getBody();
  Block *start = &region.front();
  // The body's parameters are the generator's, then the proof's buffers,
  // one for each field of a value it yields.
  unsigned items = itemsOf(body);
  unsigned statics = blocks.task ? staticsOf(f) : 0;
  unsigned params = f.getNumArguments() - (blocks.task ? statics : items);
  unsigned firstSlot = 1 + items + params;
  if (frame.size() < firstSlot) {
    body.emitError("a generator's frame does not hold its parameters");
    return nullptr;
  }
  blocks.place(frame.drop_front(firstSlot));
  if (frame.size() != firstSlot + blocks.frameSlots) {
    body.emitError("a generator's frame has too few slots");
    return nullptr;
  }

  Location loc = body.getLoc();
  if (op->hasAttr("pia.frame")) {
    debug.push_back(debugFrame(op, blocks));
    nameLocals(blocks);
  }
  auto *dispatch = new Block();
  region.push_front(dispatch);
  llvm::SmallVector<Value> in;
  for (auto [i, t] : llvm::enumerate(frame))
    in.push_back(dispatch->addArgument(
        t, i > items && i <= items + params
               ? start->getArgument(i - 1 - items).getLoc()
               : loc));
  for (unsigned i = 0; i < params; ++i)
    start->getArgument(i).replaceAllUsesWith(in[1 + items + i]);
  // The statics' buffers come after the frame, which does not hold them.
  // They stay marked as statics, so that a step finds its own thread's where
  // each thread has one (PerThread.h).
  llvm::SmallVector<Type> takes(frame);
  llvm::SmallVector<mlir::DictionaryAttr> marks(frame.size(),
                                                mlir::DictionaryAttr::get(ctx));
  for (unsigned i = params; i < params + statics; ++i) {
    mlir::BlockArgument a = start->getArgument(i);
    takes.push_back(a.getType());
    mlir::NamedAttrList mark;
    for (llvm::StringRef name : {kStatic, kPerThread})
      if (mlir::Attribute is = f.getArgAttr(i, name))
        mark.append(name, is);
    marks.push_back(mark.getDictionary(ctx));
    a.replaceAllUsesWith(dispatch->addArgument(a.getType(), a.getLoc()));
  }
  start->eraseArguments(0, start->getNumArguments());

  IntType state = stateType(ctx);
  auto stateIs = [&](OpBuilder &b, uint32_t k) -> Value {
    return make<ConstantOp>(
        b, loc, state,
        b.getIntegerAttr(b.getIntegerType(kBoundWidth), int64_t(k)));
  };
  // Every state is entered from one block, `next`, which takes its number and
  // the values it keeps, in slots that all of them share. So the code grows
  // with the states, whatever loops they stand in (#1984).
  llvm::ArrayRef<Type> shared = blocks.slots;
  auto *next = new Block();
  region.getBlocks().insertAfter(dispatch->getIterator(), next);
  Value number = next->addArgument(state, loc);
  llvm::SmallVector<Value> keeps;
  for (Type t : shared)
    keeps.push_back(next->addArgument(t, loc));
  OpBuilder first = OpBuilder::atBlockEnd(dispatch);
  llvm::SmallVector<Value> nothing;
  for (Type t : shared)
    nothing.push_back(make<ErasedOp>(first, loc, t));
  llvm::SmallVector<Value> resumed = {in[0]};
  for (unsigned k = 0; k < shared.size(); ++k)
    resumed.push_back(k < blocks.frameSlots ? in[firstSlot + k] : nothing[k]);
  make<mlir::cf::BranchOp>(first, loc, next, resumed);

  llvm::SmallVector<mlir::func::ReturnOp> ends(
      region.getOps<mlir::func::ReturnOp>());
  // Each yield returns the frame.
  for (auto [k, y] : llvm::enumerate(blocks.yields)) {
    auto branch = mlir::cast<mlir::cf::BranchOp>(y.op->getNextNode());
    OpBuilder b(branch);
    llvm::SmallVector<Value> out(in);
    llvm::copy(llvm::ArrayRef(keeps).take_front(blocks.frameSlots),
               out.begin() + firstSlot);
    out[0] = stateIs(b, k + 1);
    for (auto [i, v] : llvm::enumerate(y.op.getValues()))
      out[1 + i] = v;
    for (auto [s, v] :
         llvm::zip_equal(blocks.slotsOf[y.after], branch.getDestOperands()))
      out[firstSlot + s] =
          mlir::isa<mlir::IndexType>(v.getType())
              ? Value(make<FromIndexOp>(b, loc, kept(v.getType()), v))
              : Value(v);
    make<mlir::func::ReturnOp>(b, y.op.getLoc(), out);
    branch.erase();
    y.op.erase();
  }
  for (mlir::func::ReturnOp r : ends) {
    OpBuilder b(r);
    llvm::SmallVector<Value> out(in);
    llvm::copy(llvm::ArrayRef(keeps).take_front(blocks.frameSlots),
               out.begin() + firstSlot);
    out[0] = stateIs(b, kDone);
    for (auto [i, v] : llvm::enumerate(r->getOperands()))
      out[1 + i] = v;
    r->setOperands(out);
  }

  struct State {
    uint32_t number;
    Block *first;
    llvm::ArrayRef<unsigned> at;
  };
  llvm::SmallVector<State> states;
  auto addState = [&](uint32_t number, Block *first) {
    states.push_back({number, first, blocks.slotsOf[first]});
  };
  for (auto [k, y] : llvm::enumerate(blocks.yields))
    addState(k + 1, y.after);
  for (Block *b : blocks.joins)
    addState(states.size() + 1, b);

  // What goes on at a join goes there through `next`.
  llvm::DenseMap<Block *, const State *> joins;
  for (const State &to : states)
    if (llvm::is_contained(blocks.joins, to.first))
      joins[to.first] = &to;
  for (Block &b : region) {
    if (&b == next)
      continue;
    auto branch = mlir::dyn_cast<mlir::BranchOpInterface>(b.getTerminator());
    for (unsigned i = 0; branch && i < branch->getNumSuccessors(); ++i) {
      const State *to = joins.lookup(branch->getSuccessor(i));
      if (!to)
        continue;
      OpBuilder c(branch);
      llvm::SmallVector<Value> gives = {stateIs(c, to->number)};
      // What it does not need stays as it is, which moves nothing.
      gives.append(keeps);
      mlir::MutableOperandRange passed =
          branch.getSuccessorOperands(i).getMutableForwardedOperands();
      for (auto [k, o] : llvm::zip_equal(to->at, passed)) {
        Value v = o.get();
        gives[1 + k] = mlir::isa<mlir::IndexType>(v.getType())
                           ? Value(make<FromIndexOp>(c, loc, shared[k], v))
                           : v;
      }
      passed.assign(gives);
      branch->setSuccessor(next, i);
    }
  }

  // Few states are told apart one by one, which LLVM makes a switch of and
  // threads, so that a task run where it is made is straight code. Many are
  // found by halves, since the chain would nest as deep as they are many.
  constexpr size_t kOneByOne = 8;
  std::function<void(Block *, llvm::ArrayRef<State>)> find =
      [&](Block *at, llvm::ArrayRef<State> among) {
        OpBuilder b = OpBuilder::atBlockEnd(at);
        if (among.size() == 1) {
          const State &to = among.front();
          llvm::SmallVector<Value> values;
          for (auto [k, t] :
               llvm::zip_equal(to.at, to.first->getArgumentTypes()))
            values.push_back(mlir::isa<mlir::IndexType>(t)
                                 ? Value(make<ToIndexOp>(b, loc, t, keeps[k]))
                                 : keeps[k]);
          make<mlir::cf::BranchOp>(b, loc, to.first, values);
          return;
        }
        bool one = states.size() <= kOneByOne;
        size_t half = one ? 1 : among.size() / 2;
        auto *low = new Block(), *high = new Block();
        region.getBlocks().insertAfter(at->getIterator(), low);
        region.getBlocks().insertAfter(low->getIterator(), high);
        Value is = make<CmpOp>(
            b, loc, b.getI1Type(), one ? CmpPredicate::eq : CmpPredicate::lt,
            number, stateIs(b, among[one ? 0 : half].number));
        make<mlir::cf::CondBranchOp>(b, loc, is, low, high);
        find(low, among.take_front(half));
        find(high, among.drop_front(half));
      };
  // The start comes first: LLVM knows that a fresh frame is at it.
  if (states.empty()) {
    OpBuilder b = OpBuilder::atBlockEnd(next);
    make<mlir::cf::BranchOp>(b, loc, start);
  } else {
    auto *begin = new Block(), *others = new Block();
    region.getBlocks().insertAfter(next->getIterator(), begin);
    region.getBlocks().insertAfter(begin->getIterator(), others);
    OpBuilder b = OpBuilder::atBlockEnd(next);
    Value is = make<CmpOp>(b, loc, b.getI1Type(), CmpPredicate::eq, number,
                           stateIs(b, kStart));
    make<mlir::cf::CondBranchOp>(b, loc, is, begin, others);
    OpBuilder into = OpBuilder::atBlockEnd(begin);
    make<mlir::cf::BranchOp>(into, loc, start);
    find(others, states);
  }

  f.setFunctionType(mlir::FunctionType::get(ctx, takes, frame));
  f.setAllArgAttrs(marks);
  f.setAllResultAttrs(llvm::SmallVector<mlir::DictionaryAttr>(
      frame.size(), mlir::DictionaryAttr::get(ctx)));
  f.setSymName(name);
  f.setPrivate();
  for (llvm::StringRef a :
       {"pia.apart", "pia.apart_name", "pia.export", "pia.link_name"})
    f->removeAttr(a);
  mlir::IRRewriter rw(ctx);
  (void)mlir::eraseUnreachableBlocks(rw, f->getRegions());
  mlir::DominanceInfo dominance(f);
  Lift lift;
  if (mlir::failed(mlir::transformCFGToSCF(region, lift, dominance)) ||
      !region.hasOneBlock()) {
    body.emitError("a generator's steps could not be made into loops");
    return nullptr;
  }
  module.push_back(f);
  blocks.f = nullptr;
  return f;
}

} // namespace

mlir::LogicalResult splitGenerators(mlir::ModuleOp module) {
  llvm::SmallVector<GeneratorOp> ops;
  module.walk([&](GeneratorOp op) { ops.push_back(op); });
  if (ops.empty() && llvm::none_of(module.getOps<mlir::func::FuncOp>(),
                                   [](mlir::func::FuncOp f) {
                                     return f->hasAttr(kMaySuspend);
                                   }))
    return mlir::success();
  // A module that was not verified may still have whole records.
  if (llvm::any_of(ops, [](GeneratorOp op) {
        return llvm::any_of(op->getResultTypes(), llvm::IsaPred<RecordType>);
      })) {
    if (mlir::failed(scalarizeRecords(module)))
      return mlir::failure();
    ops.clear();
    module.walk([&](GeneratorOp op) { ops.push_back(op); });
  }
  mlir::SymbolTable symbols(module);
  llvm::DenseMap<mlir::StringAttr, mlir::func::FuncOp> codes;
  llvm::SetVector<Operation *> bodies;
  llvm::SmallVector<mlir::Attribute> debug;
  // A body may start others, as a task that spawns tasks does, so the code
  // made from it is walked too.
  for (size_t next = 0; next < ops.size(); ++next) {
    GeneratorOp op = ops[next];
    auto body = symbols.lookup<mlir::func::FuncOp>(op.getBody());
    if (!body)
      return op.emitError("no body for this generator");
    bodies.insert(body);
    llvm::SmallVector<Type> frame(op->getResultTypes());
    mlir::func::FuncOp &code = codes[op.getBodyAttr()];
    if (!code) {
      code = codeOf(module, body, frame, codeName(op.getBody()), op, debug);
      if (!code)
        return mlir::failure();
      code.walk([&](GeneratorOp inner) { ops.push_back(inner); });
    }
    OpBuilder b(op);
    llvm::SmallVector<Value> args(op.getArgs());
    if (op.getStart()) {
      // Suspended before its first statement: the parameters, and nothing
      // else yet.
      args.clear();
      Location loc = op.getLoc();
      // The statics' buffers are not the frame's: each step is given them.
      size_t params = body->hasAttr(kMaySuspend)
                          ? body.getNumArguments() - staticsOf(body)
                          : op.getArgs().size();
      size_t items = itemsOf(body);
      args.push_back(make<ConstantOp>(
          b, loc, frame[0],
          b.getIntegerAttr(b.getIntegerType(kBoundWidth), int64_t(kStart))));
      for (size_t i = 1; i < frame.size(); ++i)
        args.push_back(i > items && i <= items + params
                           ? op.getArgs()[i - 1 - items]
                           : Value(make<ErasedOp>(b, loc, frame[i])));
      // Making a generator runs it to its first value. Making a task runs
      // nothing, so what schedules it chooses when it starts.
      if (body->hasAttr(kMaySuspend)) {
        op.replaceAllUsesWith(args);
        op.erase();
        continue;
      }
    }
    auto call = make<mlir::func::CallOp>(b, op.getLoc(), code, args);
    op.replaceAllUsesWith(call.getResults());
    op.erase();
  }
  // Nothing calls a function that may suspend but the ones that wait on it,
  // whose code is split by now.
  for (auto f : module.getOps<mlir::func::FuncOp>())
    if (f->hasAttr(kMaySuspend))
      bodies.insert(f);
  for (Operation *body : bodies)
    body->erase();
  if (!debug.empty())
    module->setAttr("pia.debug_frames",
                    mlir::ArrayAttr::get(module.getContext(), debug));
  return mlir::success();
}

} // namespace pia::transforms
