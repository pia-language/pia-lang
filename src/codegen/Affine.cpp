#include "codegen/Affine.h"

#include <functional>
#include <optional>

#include "codegen/Raise.h"
#include "codegen/Vectorize.h"
#include "mlir/Analysis/AliasAnalysis.h"
#include "mlir/Conversion/AffineToStandard/AffineToStandard.h"
#include "mlir/Dialect/Affine/Analysis/AffineAnalysis.h"
#include "mlir/Dialect/Affine/Analysis/LoopAnalysis.h"
#include "mlir/Dialect/Affine/Analysis/Utils.h"
#include "mlir/Dialect/Affine/IR/AffineOps.h"
#include "mlir/Dialect/Affine/LoopFusionUtils.h"
#include "mlir/Dialect/Affine/LoopUtils.h"
#include "mlir/Dialect/Affine/Utils.h"
#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/LLVMIR/LLVMAttrs.h"
#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/Dialect/Math/IR/Math.h"
#include "mlir/Dialect/MemRef/IR/MemRef.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/Dialect/UB/IR/UBOps.h"
#include "mlir/Dialect/Utils/StaticValueUtils.h"
#include "mlir/Dialect/Vector/IR/VectorOps.h"
#include "mlir/IR/Dominance.h"
#include "mlir/IR/PatternMatch.h"
#include "mlir/Interfaces/SideEffectInterfaces.h"
#include "mlir/Transforms/DialectConversion.h"
#include "mlir/Transforms/LoopInvariantCodeMotionUtils.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/SmallPtrSet.h"

namespace pia::codegen {
namespace {

using mlir::AffineExpr;
using mlir::Value;
namespace affine = mlir::affine;

// The scalar loop after a vectorised one, which runs fewer iterations than
// a vector has lanes, so LLVM should not vectorise it again.
constexpr llvm::StringLiteral kTail = "pia.affine_tail";

// The lanes of four rows, or columns, share one read of what they have in
// common, without spilling on either target's sixteen or more registers.
constexpr uint64_t kJam = 4;

enum class Leaf { None, Dim, Symbol };

// Builds affine expressions over `dims` (loop variables) and `symbols`
// (values fixed for the whole function), which it collects as it goes.
struct Builder {
  mlir::MLIRContext *ctx;
  std::function<Leaf(Value)> classify;
  // Gives an index-typed symbol for an i64 one; null when only checking.
  std::function<Value(Value)> toIndex;
  llvm::SmallVector<Value> dims, symbols;

  AffineExpr dim(Value v) {
    for (auto [i, d] : llvm::enumerate(dims))
      if (d == v)
        return mlir::getAffineDimExpr(unsigned(i), ctx);
    dims.push_back(v);
    return mlir::getAffineDimExpr(unsigned(dims.size() - 1), ctx);
  }
  AffineExpr symbol(Value v) {
    for (auto [i, s] : llvm::enumerate(symbols))
      if (s == v)
        return mlir::getAffineSymbolExpr(unsigned(i), ctx);
    symbols.push_back(v);
    return mlir::getAffineSymbolExpr(unsigned(symbols.size() - 1), ctx);
  }
  llvm::SmallVector<Value> operands() const {
    llvm::SmallVector<Value> out(dims);
    out.append(symbols);
    return out;
  }
  mlir::AffineMap map(llvm::ArrayRef<AffineExpr> results) const {
    return mlir::AffineMap::get(unsigned(dims.size()), unsigned(symbols.size()),
                                results, ctx);
  }

  // `v`, an index, as an affine expression.
  std::optional<AffineExpr> index(Value v) {
    Leaf leaf = classify(v);
    if (leaf == Leaf::Dim)
      return dim(v);
    if (std::optional<int64_t> c = mlir::getConstantIntValue(v))
      return mlir::getAffineConstantExpr(*c, ctx);
    mlir::Operation *def = v.getDefiningOp();
    if (auto add = mlir::dyn_cast_or_null<mlir::arith::AddIOp>(def)) {
      auto l = index(add.getLhs()), r = index(add.getRhs());
      if (l && r)
        return *l + *r;
    } else if (auto mul = mlir::dyn_cast_or_null<mlir::arith::MulIOp>(def)) {
      auto l = index(mul.getLhs()), r = index(mul.getRhs());
      if (l && r && (l->isSymbolicOrConstant() || r->isSymbolicOrConstant()))
        return *l * *r;
    } else if (auto cast =
                   mlir::dyn_cast_or_null<mlir::arith::IndexCastUIOp>(def)) {
      if (cast.getIn().getType().isInteger(64))
        if (auto e = checked(cast.getIn()))
          return e;
    }
    if (leaf == Leaf::Symbol)
      return symbol(v);
    return std::nullopt;
  }

  // `v`, a usize that Pia's checked arithmetic computed, as an affine
  // expression of index values. Each `nuw` sum and product was proved not
  // to wrap, so it is the sum or product of the integers, which is what
  // the affine expression means.
  std::optional<AffineExpr> checked(Value v) {
    mlir::Operation *def = v.getDefiningOp();
    if (auto cast = mlir::dyn_cast_or_null<mlir::arith::IndexCastUIOp>(def))
      if (cast.getIn().getType().isIndex())
        return index(cast.getIn());
    if (std::optional<int64_t> c = mlir::getConstantIntValue(v))
      if (*c >= 0)
        return mlir::getAffineConstantExpr(*c, ctx);
    auto nuw = [](auto op) {
      return mlir::arith::bitEnumContainsAll(
          op.getOverflowFlags(), mlir::arith::IntegerOverflowFlags::nuw);
    };
    if (auto add = mlir::dyn_cast_or_null<mlir::arith::AddIOp>(def)) {
      if (nuw(add)) {
        auto l = checked(add.getLhs()), r = checked(add.getRhs());
        if (l && r)
          return *l + *r;
      }
    } else if (auto sub = mlir::dyn_cast_or_null<mlir::arith::SubIOp>(def)) {
      if (nuw(sub)) {
        auto l = checked(sub.getLhs()), r = checked(sub.getRhs());
        if (l && r)
          return *l - *r;
      }
    } else if (auto mul = mlir::dyn_cast_or_null<mlir::arith::MulIOp>(def)) {
      if (nuw(mul)) {
        auto l = checked(mul.getLhs()), r = checked(mul.getRhs());
        if (l && r && (l->isSymbolicOrConstant() || r->isSymbolicOrConstant()))
          return *l * *r;
      }
    }
    if (classify(v) != Leaf::Symbol)
      return std::nullopt;
    if (!toIndex)
      return symbol(v);
    return symbol(toIndex(v));
  }
};

bool isEntryValue(Value v, mlir::Block &entry) {
  if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v))
    return arg.getOwner() == &entry;
  return v.getDefiningOp()->getBlock() == &entry;
}

// Whether `v` is a buffer the affine path can index: a parameter of rank
// one holding integers or floats, with unit stride.
bool isPlainBuffer(Value v, mlir::Block &entry) {
  auto arg = mlir::dyn_cast<mlir::BlockArgument>(v);
  if (!arg || arg.getOwner() != &entry)
    return false;
  auto type = mlir::dyn_cast<mlir::MemRefType>(v.getType());
  if (!type || type.getRank() != 1)
    return false;
  mlir::Type element = type.getElementType();
  if (!element.isIntOrFloat() || element.getIntOrFloatBitWidth() < 8)
    return false;
  int64_t offset;
  llvm::SmallVector<int64_t> strides;
  return mlir::succeeded(type.getStridesAndOffset(strides, offset)) &&
         strides[0] == 1;
}

// Whether the nest at `root` fits the affine path (Affine.h).
bool fits(mlir::scf::ForOp root, mlir::Block &entry,
          const llvm::SmallPtrSet<Value, 4> &apart) {
  llvm::SmallPtrSet<Value, 8> ivs;
  root.walk([&](mlir::scf::ForOp loop) { ivs.insert(loop.getInductionVar()); });
  Builder check{root.getContext(),
                [&](Value v) {
                  if (ivs.contains(v))
                    return Leaf::Dim;
                  if (isEntryValue(v, entry))
                    return Leaf::Symbol;
                  return Leaf::None;
                },
                nullptr,
                {},
                {}};
  bool stores = false;
  mlir::WalkResult walk = root.walk([&](mlir::Operation *op) {
    if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(op)) {
      std::optional<int64_t> step = mlir::getConstantIntValue(loop.getStep());
      if (!loop.getInductionVar().getType().isIndex() || step != 1 ||
          !check.index(loop.getLowerBound()) ||
          !check.index(loop.getUpperBound()))
        return mlir::WalkResult::interrupt();
      return mlir::WalkResult::advance();
    }
    if (mlir::isa<mlir::scf::YieldOp>(op))
      return mlir::WalkResult::advance();
    if (auto load = mlir::dyn_cast<mlir::memref::LoadOp>(op)) {
      if (!isPlainBuffer(load.getMemRef(), entry) ||
          !check.index(load.getIndices()[0]))
        return mlir::WalkResult::interrupt();
      return mlir::WalkResult::advance();
    }
    if (auto store = mlir::dyn_cast<mlir::memref::StoreOp>(op)) {
      // A write may reach a read only through the same buffer, which the
      // dependence analysis sees, since the buffer is proved apart.
      if (!isPlainBuffer(store.getMemRef(), entry) ||
          !apart.contains(store.getMemRef()) ||
          !check.index(store.getIndices()[0]))
        return mlir::WalkResult::interrupt();
      stores = true;
      return mlir::WalkResult::advance();
    }
    if (!mlir::isPure(op) || op->getNumRegions() != 0)
      return mlir::WalkResult::interrupt();
    return mlir::WalkResult::advance();
  });
  return stores && !walk.wasInterrupted();
}

// A parameter seen as a buffer with no offset, `memref<?xT>`, which is the
// layout the super-vectoriser takes, and the offset to add to a subscript.
struct Flat {
  Value buffer;
  Value offset; // null when there is none
};

Flat flatten(Value arg, mlir::func::FuncOp f, mlir::RewriterBase &rewriter) {
  auto type = mlir::cast<mlir::MemRefType>(arg.getType());
  if (type.getLayout().isIdentity())
    return {arg, nullptr};
  mlir::Location at = arg.getLoc();
  mlir::OpBuilder::InsertionGuard guard(rewriter);
  rewriter.setInsertionPointToStart(&f.getBody().front());
  auto meta = mlir::memref::ExtractStridedMetadataOp::create(rewriter, at, arg);
  Value offset = meta.getOffset();
  Value extent =
      mlir::arith::AddIOp::create(rewriter, at, offset, meta.getSizes()[0]);
  auto flatType = mlir::MemRefType::get({mlir::ShapedType::kDynamic},
                                        type.getElementType());
  Value flat = mlir::memref::ReinterpretCastOp::create(
      rewriter, at, flatType, meta.getBaseBuffer(), rewriter.getIndexAttr(0),
      llvm::ArrayRef<mlir::OpFoldResult>{extent},
      llvm::ArrayRef<mlir::OpFoldResult>{rewriter.getIndexAttr(1)});
  return {flat, offset};
}

// Rewrites the nest at `root`, which fits, as `affine.for` loops with
// `affine.load` and `affine.store`, and returns the outermost loop.
affine::AffineForOp toAffine(mlir::scf::ForOp root, mlir::func::FuncOp f,
                             llvm::DenseMap<Value, Flat> &flats,
                             mlir::RewriterBase &rewriter) {
  mlir::Block &entry = f.getBody().front();
  llvm::DenseMap<Value, Value> indexOf;
  auto make = [&]() {
    return Builder{f.getContext(),
                   [&](Value v) {
                     if (affine::isAffineForInductionVar(v))
                       return Leaf::Dim;
                     if (isEntryValue(v, entry))
                       return Leaf::Symbol;
                     return Leaf::None;
                   },
                   [&](Value v) {
                     auto [it, fresh] = indexOf.try_emplace(v, Value());
                     if (!fresh)
                       return it->second;
                     mlir::OpBuilder::InsertionGuard guard(rewriter);
                     if (mlir::Operation *def = v.getDefiningOp())
                       rewriter.setInsertionPointAfter(def);
                     else
                       rewriter.setInsertionPointToStart(&entry);
                     it->second = mlir::arith::IndexCastUIOp::create(
                         rewriter, v.getLoc(), rewriter.getIndexType(), v);
                     return it->second;
                   },
                   {},
                   {}};
  };

  llvm::SmallVector<mlir::scf::ForOp> loops;
  root.walk<mlir::WalkOrder::PreOrder>(
      [&](mlir::scf::ForOp loop) { loops.push_back(loop); });
  affine::AffineForOp outer;
  for (mlir::scf::ForOp loop : loops) {
    rewriter.setInsertionPoint(loop);
    Builder lo = make(), hi = make();
    AffineExpr lb = *lo.index(loop.getLowerBound());
    AffineExpr ub = *hi.index(loop.getUpperBound());
    auto next = affine::AffineForOp::create(
        rewriter, loop.getLoc(), lo.operands(), lo.map(lb), hi.operands(),
        hi.map(ub), 1, loop.getInitArgs());
    // A loop proved independent (#806) keeps its parallel accesses.
    if (auto a = loop->getAttr(mlir::LLVM::getLoopAnnotationAttrName()))
      next->setAttr(mlir::LLVM::getLoopAnnotationAttrName(), a);
    mlir::Block *body = next.getBody();
    if (!body->empty())
      rewriter.eraseOp(body->getTerminator());
    rewriter.mergeBlocks(loop.getBody(), body, body->getArguments());
    auto yield = mlir::cast<mlir::scf::YieldOp>(body->getTerminator());
    rewriter.setInsertionPoint(yield);
    affine::AffineYieldOp::create(rewriter, yield.getLoc(),
                                  yield.getOperands());
    rewriter.eraseOp(yield);
    rewriter.replaceOp(loop, next.getResults());
    if (!outer)
      outer = next;
  }

  auto flatOf = [&](Value arg) {
    auto it = flats.find(arg);
    if (it == flats.end())
      it = flats.try_emplace(arg, flatten(arg, f, rewriter)).first;
    return it->second;
  };
  llvm::SmallVector<mlir::Operation *> accesses;
  outer.walk([&](mlir::Operation *op) {
    if (mlir::isa<mlir::memref::LoadOp, mlir::memref::StoreOp>(op))
      accesses.push_back(op);
  });
  for (mlir::Operation *op : accesses) {
    rewriter.setInsertionPoint(op);
    Builder b = make();
    if (auto load = mlir::dyn_cast<mlir::memref::LoadOp>(op)) {
      Flat flat = flatOf(load.getMemRef());
      AffineExpr at = *b.index(load.getIndices()[0]);
      if (flat.offset)
        at = at + b.symbol(flat.offset);
      rewriter.replaceOpWithNewOp<affine::AffineLoadOp>(
          op, flat.buffer, b.map(at), b.operands());
      continue;
    }
    auto store = mlir::cast<mlir::memref::StoreOp>(op);
    Flat flat = flatOf(store.getMemRef());
    AffineExpr at = *b.index(store.getIndices()[0]);
    if (flat.offset)
      at = at + b.symbol(flat.offset);
    rewriter.replaceOpWithNewOp<affine::AffineStoreOp>(
        op, store.getValueToStore(), flat.buffer, b.map(at), b.operands());
  }
  return outer;
}

// The vector lanes for `loop`'s body: as many of the widest element it
// reads or writes as a vector holds. Wider values it computes in between,
// such as a saturating sum's, take more than one register, which LLVM
// splits and often folds back, as into NEON's `uqadd`.
unsigned lanesFor(affine::AffineForOp loop, unsigned vectorBits) {
  unsigned widest = 0;
  loop.walk([&](mlir::Operation *op) {
    Value buffer;
    if (auto load = mlir::dyn_cast<affine::AffineLoadOp>(op))
      buffer = load.getMemRef();
    else if (auto store = mlir::dyn_cast<affine::AffineStoreOp>(op))
      buffer = store.getMemRef();
    else
      return;
    mlir::Type element =
        mlir::cast<mlir::MemRefType>(buffer.getType()).getElementType();
    widest = std::max(widest, element.getIntOrFloatBitWidth());
  });
  return widest ? vectorBits / widest : 0;
}

std::optional<uint64_t> tripsOf(affine::AffineForOp loop) {
  std::optional<llvm::APInt> trips = loop.getStaticTripCount();
  if (!trips)
    return std::nullopt;
  return trips->getZExtValue();
}

// Whether each read and write in `loop` is at one place for the whole loop
// or moves one element an iteration, so a vector of iterations reads and
// writes neighbouring elements.
bool contiguous(affine::AffineForOp loop) {
  Value iv = loop.getInductionVar();
  bool ok = true;
  loop.walk([&](mlir::Operation *op) {
    mlir::AffineMap map;
    mlir::ValueRange operands;
    if (auto load = mlir::dyn_cast<affine::AffineLoadOp>(op)) {
      map = load.getAffineMap();
      operands = load.getMapOperands();
    } else if (auto store = mlir::dyn_cast<affine::AffineStoreOp>(op)) {
      map = store.getAffineMap();
      operands = store.getMapOperands();
    } else if (auto inner = mlir::dyn_cast<affine::AffineForOp>(op)) {
      // An inner loop whose bounds move with this loop would have lanes
      // run different trip counts.
      if (inner != loop)
        for (Value v : inner.getOperands())
          if (v == iv)
            ok = false;
      return;
    } else {
      return;
    }
    AffineExpr e = map.getResult(0), shifted = e;
    for (auto [i, v] : llvm::enumerate(operands)) {
      if (v != iv)
        continue;
      AffineExpr d = mlir::getAffineDimExpr(unsigned(i), loop.getContext());
      shifted = shifted.replace(d, d + 1);
    }
    AffineExpr step = mlir::simplifyAffineExpr(shifted - e, map.getNumDims(),
                                               map.getNumSymbols());
    auto c = mlir::dyn_cast<mlir::AffineConstantExpr>(step);
    if (!c || (c.getValue() != 0 && c.getValue() != 1))
      ok = false;
  });
  return ok;
}

// Splits `loop` into iterations that fill whole vectors of `lanes` and the
// rest, a loop of its own after it, which it returns.
affine::AffineForOp peel(affine::AffineForOp loop, unsigned lanes,
                         mlir::RewriterBase &rewriter) {
  mlir::Location at = loop.getLoc();
  rewriter.setInsertionPoint(loop);
  Value lo = affine::AffineApplyOp::create(
      rewriter, at, loop.getLowerBoundMap(), loop.getLowerBoundOperands());
  Value hi = affine::AffineApplyOp::create(
      rewriter, at, loop.getUpperBoundMap(), loop.getUpperBoundOperands());
  mlir::MLIRContext *ctx = loop.getContext();
  AffineExpr d0 = mlir::getAffineDimExpr(0, ctx),
             d1 = mlir::getAffineDimExpr(1, ctx);
  AffineExpr whole = d0 + (d1 - d0).floorDiv(lanes) * lanes;
  loop.setUpperBound({lo, hi}, mlir::AffineMap::get(2, 0, whole));
  rewriter.setInsertionPointAfter(loop);
  auto rest = mlir::cast<affine::AffineForOp>(rewriter.clone(*loop));
  // A lower bound with two results is their maximum, so a loop that runs
  // no iterations leaves none to the rest.
  rest.setLowerBound({lo, hi}, mlir::AffineMap::get(2, 0, {d0, whole}, ctx));
  rest.setUpperBound({hi}, mlir::AffineMap::get(1, 0, d0));
  rest->setAttr(kTail, rewriter.getUnitAttr());
  return rest;
}

mlir::LLVM::LoopAnnotationAttr noVectorize(mlir::MLIRContext *ctx) {
  auto no = mlir::BoolAttr::get(ctx, true);
  auto vectorize =
      mlir::LLVM::LoopVectorizeAttr::get(ctx, no, {}, {}, {}, {}, {}, {});
  return mlir::LLVM::LoopAnnotationAttr::get(ctx, {}, {}, vectorize, {}, {}, {},
                                             {}, {}, {}, {}, {}, {}, {}, 0, {},
                                             {}, {});
}

// Vectorises the loops of the affine nest at `root`, and returns how many.
unsigned vectorizeNest(affine::AffineForOp root, unsigned vectorBits,
                       mlir::RewriterBase &rewriter) {
  // Innermost first, so the loop chosen in a nest is the deepest that fits.
  llvm::SmallVector<affine::AffineForOp> loops;
  root.walk([&](affine::AffineForOp loop) { loops.push_back(loop); });
  struct Choice {
    affine::AffineForOp loop;
    unsigned lanes;
    affine::AffineForOp jam; // null for none
  };
  llvm::SmallVector<Choice> chosen;
  for (affine::AffineForOp loop : loops) {
    bool nested = llvm::any_of(chosen, [&](const Choice &c) {
      return loop->isProperAncestor(c.loop);
    });
    if (nested || loop.getNumIterOperands() != 0 ||
        !affine::isLoopParallel(loop) || !contiguous(loop))
      continue;
    unsigned lanes = lanesFor(loop, vectorBits);
    std::optional<uint64_t> trips = tripsOf(loop);
    if (lanes < 2 || (trips && *trips < lanes))
      continue;
    // The loop around one that holds a loop of its own, such as a row's
    // sum, is unrolled and jammed when its iterations are independent:
    // the copies then share the reads that do not move with it. Decided
    // now, while its body has only affine reads and writes to analyse.
    affine::AffineForOp jam;
    auto parent = mlir::dyn_cast<affine::AffineForOp>(loop->getParentOp());
    bool holdsLoop = false;
    loop.getBody()->walk([&](affine::AffineForOp) { holdsLoop = true; });
    if (parent && holdsLoop && parent.getNumIterOperands() == 0 &&
        affine::isLoopParallel(parent))
      jam = parent;
    chosen.push_back({loop, lanes, jam});
  }

  unsigned count = 0;
  for (Choice &c : chosen) {
    affine::AffineForOp loop = c.loop;
    std::optional<uint64_t> trips = tripsOf(loop);
    affine::AffineForOp rest;
    if (!trips || *trips % c.lanes != 0)
      rest = peel(loop, c.lanes, rewriter);
    mlir::Operation *before = loop->getPrevNode();
    mlir::Block *block = loop->getBlock();
    affine::VectorizationStrategy strategy;
    strategy.vectorSizes.push_back(c.lanes);
    strategy.loopToVectorDim[loop] = 0;
    std::vector<llvm::SmallVector<affine::AffineForOp, 2>> nest{{loop}};
    if (mlir::failed(affine::vectorizeAffineLoopNest(nest, strategy))) {
      if (rest)
        rest->removeAttr(kTail);
      continue;
    }
    ++count;
    mlir::Operation *vectorised =
        before ? before->getNextNode() : &block->front();
    // Every lane is an iteration of the loop as written, each of whose
    // reads and writes was proved in bounds, so the vector's are too.
    vectorised->walk([&](mlir::VectorTransferOpInterface op) {
      llvm::SmallVector<bool> all(op.getTransferRank(), true);
      op->setAttr(op.getInBoundsAttrName(), rewriter.getBoolArrayAttr(all));
    });
    if (c.jam)
      (void)affine::loopUnrollJamUpToFactor(c.jam, kJam);
  }
  return count;
}

// Takes the affine ops in `f` back to scf, arith and memref, marking each
// loop that holds vector code, or is the rest of one, not to be
// vectorised by LLVM.
void lowerNests(mlir::func::FuncOp f, mlir::RewriterBase &rewriter) {
  mlir::MLIRContext *ctx = f.getContext();
  // Everything but the loops first, so the loops can be rebuilt one by
  // one with their marks.
  mlir::ConversionTarget target(*ctx);
  target.addLegalDialect<mlir::arith::ArithDialect, mlir::memref::MemRefDialect,
                         mlir::scf::SCFDialect, mlir::vector::VectorDialect,
                         mlir::func::FuncDialect, mlir::ub::UBDialect,
                         mlir::math::MathDialect>();
  target.addIllegalDialect<affine::AffineDialect>();
  target.addLegalOp<affine::AffineForOp, affine::AffineYieldOp>();
  mlir::RewritePatternSet patterns(ctx);
  mlir::populateAffineToStdConversionPatterns(patterns);
  (void)mlir::applyPartialConversion(f, target, std::move(patterns));

  llvm::SmallVector<affine::AffineForOp> loops;
  f.walk([&](affine::AffineForOp loop) { loops.push_back(loop); });
  mlir::LLVM::LoopAnnotationAttr no = noVectorize(ctx);
  for (affine::AffineForOp loop : loops) {
    mlir::Location at = loop.getLoc();
    rewriter.setInsertionPoint(loop);
    Value lb = mlir::lowerAffineLowerBound(loop, rewriter);
    Value ub = mlir::lowerAffineUpperBound(loop, rewriter);
    Value step =
        mlir::arith::ConstantIndexOp::create(rewriter, at, loop.getStepAsInt());
    auto next =
        mlir::scf::ForOp::create(rewriter, at, lb, ub, step, loop.getInits());
    mlir::Block *body = next.getBody();
    if (!body->empty())
      rewriter.eraseOp(body->getTerminator());
    rewriter.mergeBlocks(loop.getBody(), body, body->getArguments());
    auto yield = mlir::cast<affine::AffineYieldOp>(body->getTerminator());
    rewriter.setInsertionPoint(yield);
    mlir::scf::YieldOp::create(rewriter, yield.getLoc(), yield.getOperands());
    rewriter.eraseOp(yield);
    bool vector = false;
    next.walk([&](mlir::Operation *op) {
      for (Value v : op->getResults())
        if (mlir::isa<mlir::VectorType>(v.getType()))
          vector = true;
    });
    if (vector || loop->hasAttr(kTail))
      next->setAttr(mlir::LLVM::getLoopAnnotationAttrName(), no);
    else if (auto a = loop->getAttr(mlir::LLVM::getLoopAnnotationAttrName()))
      next->setAttr(mlir::LLVM::getLoopAnnotationAttrName(), a);
    rewriter.replaceOp(loop, next.getResults());
  }
}

// Whether every op at the top of `entry` that reads or writes memory is
// an affine nest. Fusion sees only what the nests read and write, through
// the buffers flatten made, so a loop it does not see that touched the
// same parameter could be reordered past them. An `llvm.assume` from a
// contract (#682) touches no memory a nest does.
bool onlyNests(mlir::Block &entry) {
  for (mlir::Operation &op : entry) {
    if (mlir::isa<affine::AffineForOp, mlir::LLVM::AssumeOp>(op) ||
        op.hasTrait<mlir::OpTrait::IsTerminator>())
      continue;
    if (!mlir::isMemoryEffectFree(&op))
      return false;
  }
  return true;
}

bool sameBounds(affine::AffineForOp a, affine::AffineForOp b) {
  return a.getStepAsInt() == b.getStepAsInt() &&
         a.getLowerBoundMap() == b.getLowerBoundMap() &&
         a.getUpperBoundMap() == b.getUpperBoundMap() &&
         llvm::equal(a.getLowerBoundOperands(), b.getLowerBoundOperands()) &&
         llvm::equal(a.getUpperBoundOperands(), b.getUpperBoundOperands());
}

// Whether `slice` runs exactly one iteration of each of the source's
// first `depth` loops for each iteration of the loops it is fused into,
// and all of the source's loops below them. Fused that way, the fused nest
// does each of the source's iterations once, so the source can go.
bool oneToOne(const affine::ComputationSliceState &slice, unsigned depth) {
  if (slice.ivs.size() < depth)
    return false;
  for (unsigned k = 0; k < slice.ivs.size(); ++k) {
    mlir::AffineMap lb = slice.lbs[k], ub = slice.ubs[k];
    if (k >= depth) {
      if (lb || ub)
        return false;
      continue;
    }
    if (!lb || !ub || lb.getNumResults() != 1 || ub.getNumResults() != 1 ||
        slice.lbOperands[k] != slice.ubOperands[k] ||
        lb.getNumDims() != ub.getNumDims())
      return false;
    AffineExpr width = mlir::simplifyAffineExpr(
        ub.getResult(0) - lb.getResult(0), lb.getNumDims(), lb.getNumSymbols());
    auto c = mlir::dyn_cast<mlir::AffineConstantExpr>(width);
    if (!c || c.getValue() != 1)
      return false;
  }
  return true;
}

// The buffers `nest` reads and the ones it writes.
void accesses(affine::AffineForOp nest, llvm::SmallPtrSetImpl<Value> &reads,
              llvm::SmallPtrSetImpl<Value> &writes) {
  nest.walk([&](mlir::Operation *op) {
    if (auto load = mlir::dyn_cast<affine::AffineLoadOp>(op))
      reads.insert(load.getMemRef());
    else if (auto store = mlir::dyn_cast<affine::AffineStoreOp>(op))
      writes.insert(store.getMemRef());
  });
}

// Whether `dst` writes only buffers `src` does not touch. Then the only
// dependences between them run from what `src` writes to what `dst`
// reads, which the producer-consumer slice accounts for, and nothing
// `dst` does can change what a later iteration of `src` sees.
bool consumerOnly(affine::AffineForOp src, affine::AffineForOp dst) {
  llvm::SmallPtrSet<Value, 4> srcReads, srcWrites, dstReads, dstWrites;
  accesses(src, srcReads, srcWrites);
  accesses(dst, dstReads, dstWrites);
  for (Value w : dstWrites)
    if (srcReads.contains(w) || srcWrites.contains(w))
      return false;
  return true;
}

// Fuses each nest of `f` into the next where their outer loops run over
// the same range and MLIR's affine dependence analysis shows the fused
// loop does what the two did: a consumer that reads what its producer
// wrote at the same iterations then reads it while it is still in a
// register. Every buffer is a parameter, which the caller may read, so a
// producer is fused only when the fused nest does each of its iterations
// once, after which it goes.
void fuse(mlir::func::FuncOp f, mlir::RewriterBase &rewriter) {
  mlir::Block &entry = f.getBody().front();
  bool fused = false;
  for (bool changed = true; changed;) {
    changed = false;
    auto loops = llvm::to_vector(entry.getOps<affine::AffineForOp>());
    for (unsigned i = 0; i + 1 < loops.size() && !changed; ++i) {
      affine::AffineForOp src = loops[i], dst = loops[i + 1];
      llvm::SmallVector<affine::AffineForOp> srcBand, dstBand;
      affine::getPerfectlyNestedLoops(srcBand, src);
      affine::getPerfectlyNestedLoops(dstBand, dst);
      unsigned depth = 0;
      while (depth < srcBand.size() && depth < dstBand.size() &&
             sameBounds(srcBand[depth], dstBand[depth]))
        ++depth;
      if (depth == 0)
        continue;
      if (!consumerOnly(src, dst))
        continue;
      affine::ComputationSliceState slice;
      if (affine::canFuseLoops(src, dst, depth, &slice,
                               affine::FusionStrategy::ProducerConsumer)
                  .value != affine::FusionResult::Success ||
          !oneToOne(slice, depth))
        continue;
      affine::fuseLoops(src, dst, slice);
      rewriter.eraseOp(src);
      changed = fused = true;
    }
  }
  if (!fused)
    return;
  // What the producer stored and the consumer loads at the same place in
  // one iteration is passed on in a register.
  mlir::DominanceInfo dominance(f);
  mlir::PostDominanceInfo postDominance(f);
  mlir::AliasAnalysis aliases(f);
  affine::affineScalarReplace(f, dominance, postDominance, aliases);
}

} // namespace

unsigned vectorizeAffine(mlir::ModuleOp module, unsigned vectorBits) {
  mlir::MLIRContext *ctx = module.getContext();
  ctx->loadDialect<affine::AffineDialect, mlir::vector::VectorDialect,
                   mlir::memref::MemRefDialect, mlir::ub::UBDialect,
                   mlir::LLVM::LLVMDialect>();
  mlir::IRRewriter rewriter(ctx);
  unsigned count = 0;
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    llvm::SmallPtrSet<Value, 4> apart = apartArguments(f);
    if (apart.empty() || !f.getBody().hasOneBlock())
      continue;
    mlir::Block &entry = f.getBody().front();
    llvm::SmallVector<mlir::scf::ForOp> roots;
    for (auto loop : entry.getOps<mlir::scf::ForOp>())
      roots.push_back(loop);
    llvm::DenseMap<Value, Flat> flats;
    llvm::SmallVector<affine::AffineForOp> nests;
    unsigned here = 0;
    for (mlir::scf::ForOp root : roots) {
      // What a loop computes the same way each iteration, such as a row's
      // offset or a length cast to an index, moves out first, as far as
      // the function's top level, where an affine symbol must be.
      llvm::SmallVector<mlir::scf::ForOp> inner;
      root.walk([&](mlir::scf::ForOp loop) { inner.push_back(loop); });
      for (mlir::scf::ForOp loop : inner)
        mlir::moveLoopInvariantCode(
            mlir::cast<mlir::LoopLikeOpInterface>(loop.getOperation()));
      if (!fits(root, entry, apart))
        continue;
      affine::AffineForOp nest = toAffine(root, f, flats, rewriter);
      // The checked arithmetic the subscripts replaced is dead, and would
      // stop the vectoriser, which widens every op in a loop.
      for (bool erased = true; erased;) {
        erased = false;
        llvm::SmallVector<mlir::Operation *> dead;
        nest.walk([&](mlir::Operation *op) {
          if (op != nest && mlir::isOpTriviallyDead(op))
            dead.push_back(op);
        });
        for (mlir::Operation *op : dead)
          rewriter.eraseOp(op);
        erased = !dead.empty();
      }
      nests.push_back(nest);
    }
    if (nests.size() > 1 && onlyNests(entry))
      fuse(f, rewriter);
    for (auto nest : llvm::to_vector(entry.getOps<affine::AffineForOp>()))
      here += vectorizeNest(nest, vectorBits, rewriter);
    if (flats.empty())
      continue;
    lowerNests(f, rewriter);
    if (here)
      finishVectors(f);
    count += here;
  }
  return count;
}

} // namespace pia::codegen
