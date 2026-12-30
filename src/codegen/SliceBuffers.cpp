#include "codegen/SliceBuffers.h"

#include <vector>

#include "dialect/PiaDialect.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/Func/Transforms/FuncConversions.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/Dialect/SCF/Transforms/Patterns.h"
#include "mlir/IR/BuiltinAttributes.h"
#include "mlir/Transforms/DialectConversion.h"
#include "support/Cat.h"
#include "llvm/Config/llvm-config.h"

namespace pia::codegen {

using mlir::Type;
using mlir::Value;

namespace {

// Ops are created with the builder API of the LLVM in use.
template <typename Op, typename... Args>
Op make(mlir::OpBuilder &b, mlir::Location loc, Args &&...args) {
#if LLVM_VERSION_MAJOR >= 21
  return Op::create(b, loc, std::forward<Args>(args)...);
#else
  return b.create<Op>(loc, std::forward<Args>(args)...);
#endif
}

// The slice type a buffer of slices holds, if it holds slices.
SliceType heldSlice(Type t) {
  if (auto s = mlir::dyn_cast<SliceType>(t))
    return mlir::dyn_cast<SliceType>(s.getElementType());
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return mlir::dyn_cast<SliceType>(a.getElementType());
  return {};
}

// How many buffers a slice `e` is once split: one, unless it holds
// slices itself, as a slice of records with a slice field does (#1325),
// when it is its elements' parts' addresses and their lengths.
unsigned partsOf(Type e) {
  auto s = mlir::dyn_cast<SliceType>(e);
  if (!s || !mlir::isa<SliceType>(s.getElementType()))
    return 1;
  return partsOf(s.getElementType()) + 1;
}

// The buffers a buffer of slices `t` becomes: the address of each part of
// its elements, then their lengths, which the parts share.
unsigned splitCount(Type t) { return partsOf(heldSlice(t)) + 1; }

// A buffer of the same shape as `t` whose elements are indices: the
// addresses, or the lengths, of `t`'s elements.
Type indexBuffer(Type t) {
  Type index = mlir::IndexType::get(t.getContext());
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return ArrayType::get(t.getContext(), a.getLength(), index);
  return SliceType::get(t.getContext(), index);
}

class SplitTypes : public mlir::TypeConverter {
public:
  SplitTypes() {
    addConversion([](Type t) { return t; });
    auto split = [](Type t, llvm::SmallVectorImpl<Type> &out)
        -> std::optional<mlir::LogicalResult> {
      if (!heldSlice(t))
        return std::nullopt;
      for (unsigned i = 0; i < splitCount(t); ++i)
        out.push_back(indexBuffer(t));
      return mlir::success();
    };
    addConversion([split](SliceType t, llvm::SmallVectorImpl<Type> &out) {
      return split(t, out);
    });
    addConversion([split](ArrayType t, llvm::SmallVectorImpl<Type> &out) {
      return split(t, out);
    });
  }
};

// `xs.[i]` rebuilds element i from its address and length.
struct LoadLowering : mlir::OpConversionPattern<LoadOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(LoadOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!heldSlice(op.getBuffer().getType()))
      return mlir::failure();
    mlir::ValueRange buffers = adaptor.getBuffer();
    Value index = adaptor.getIndex().front();
    Type indexType = rw.getIndexType();
    unsigned parts = buffers.size() - 1;
    llvm::SmallVector<Value> addrs;
    for (unsigned j = 0; j < parts; ++j)
      addrs.push_back(
          make<LoadOp>(rw, op.getLoc(), indexType, buffers[j], index));
    Value len = make<LoadOp>(rw, op.getLoc(), indexType, buffers[parts], index);
    if (parts == 1) {
      rw.replaceOp(op, make<AtAddressOp>(rw, op.getLoc(), op.getType(),
                                         addrs.front(), len)
                           .getResult());
      return mlir::success();
    }
    // An element that is a buffer of slices itself: each of its parts at
    // its own address, all of the element's length.
    Type part = SliceType::get(rw.getContext(), indexType);
    llvm::SmallVector<Value> views;
    for (Value addr : addrs)
      views.push_back(make<AtAddressOp>(rw, op.getLoc(), part, addr, len));
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(views));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// `xs.[i] <- s` records s's address and length. An element moved out keeps
// its address and gets length 0, as the verifier modelled it.
struct StoreLowering : mlir::OpConversionPattern<StoreOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(StoreOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!heldSlice(op.getBuffer().getType()))
      return mlir::failure();
    mlir::ValueRange buffers = adaptor.getBuffer();
    Value index = adaptor.getIndex().front();
    mlir::ValueRange value = adaptor.getValue();
    Type indexType = rw.getIndexType();
    unsigned parts = buffers.size() - 1;
    if (value.size() != parts)
      return mlir::failure();
    llvm::SmallVector<Value> addrs;
    for (unsigned j = 0; j < parts; ++j)
      addrs.push_back(make<AddressOp>(rw, op.getLoc(), indexType, value[j]));
    Value len = make<LenOp>(rw, op.getLoc(), indexType, value.front());
    for (unsigned j = 0; j < parts; ++j)
      make<StoreOp>(rw, op.getLoc(), addrs[j], buffers[j], index);
    make<StoreOp>(rw, op.getLoc(), len, buffers[parts], index);
    rw.eraseOp(op);
    return mlir::success();
  }
};

// A module state that holds a slice (ADR 0120) is two globals, its address
// and its length, as a buffer of slices is two buffers. A state starts
// empty, so both start at zero.
struct StateLowering : mlir::OpConversionPattern<StateOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(StateOp op, OneToNOpAdaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!heldSlice(op.getType()))
      return mlir::failure();
    Type t = indexBuffer(op.getType());
    unsigned n = splitCount(op.getType());
    llvm::SmallVector<Value> parts;
    for (unsigned j = 0; j < n; ++j) {
      std::string part = j + 1 == n ? "$l" : n == 2 ? "$a" : cat("$a", j);
      parts.push_back(make<StateOp>(
          rw, op.getLoc(), t, rw.getStringAttr(op.getSymbol() + part),
          rw.getArrayAttr({rw.getI64IntegerAttr(0)})));
    }
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(parts));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

struct LenLowering : mlir::OpConversionPattern<LenOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(LenOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!heldSlice(op.getBuffer().getType()))
      return mlir::failure();
    rw.replaceOp(op, make<LenOp>(rw, op.getLoc(), rw.getIndexType(),
                                 adaptor.getBuffer()[0])
                         .getResult());
    return mlir::success();
  }
};

// A view of a buffer of slices is the same view of each of its buffers.
struct SliceLowering : mlir::OpConversionPattern<SliceOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(SliceOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!heldSlice(op.getBuffer().getType()))
      return mlir::failure();
    Value lo = adaptor.getLo().front(), hi = adaptor.getHi().front();
    Type t = SliceType::get(rw.getContext(), rw.getIndexType());
    llvm::SmallVector<Value> views;
    for (Value b : adaptor.getBuffer())
      views.push_back(make<SliceOp>(rw, op.getLoc(), t, b, lo, hi));
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(views));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// A loan of a buffer of slices is a loan of each of its buffers.
struct LoanLowering : mlir::OpConversionPattern<LoanOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(LoanOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!heldSlice(op.getBuffer().getType()))
      return mlir::failure();
    Type t = SliceType::get(rw.getContext(), rw.getIndexType());
    llvm::SmallVector<Value> views;
    for (Value b : adaptor.getBuffer())
      views.push_back(make<LoanOp>(rw, op.getLoc(), t, b));
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(views));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

struct ShareLowering : mlir::OpConversionPattern<ShareOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(ShareOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!heldSlice(op.getBuffer().getType()))
      return mlir::failure();
    for (Value b : adaptor.getBuffer())
      make<ShareOp>(rw, op.getLoc(), b);
    rw.eraseOp(op);
    return mlir::success();
  }
};

struct EmptyLowering : mlir::OpConversionPattern<EmptyOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(EmptyOp op, OneToNOpAdaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!heldSlice(op.getType()))
      return mlir::failure();
    Type t = SliceType::get(rw.getContext(), rw.getIndexType());
    llvm::SmallVector<Value> both;
    for (unsigned j = 0; j < splitCount(op.getType()); ++j)
      both.push_back(make<EmptyOp>(rw, op.getLoc(), t));
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(both));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// A local array of slices, such as a cell holding an allocator: zeroed
// addresses and zeroed lengths, so every element is empty, as the
// verifier models it.
struct RegionLowering : mlir::OpConversionPattern<RegionOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(RegionOp op, OneToNOpAdaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!heldSlice(op.getType()))
      return mlir::failure();
    Type t = indexBuffer(op.getType());
    llvm::SmallVector<Value> both;
    for (unsigned j = 0; j < splitCount(op.getType()); ++j)
      both.push_back(make<RegionOp>(rw, op.getLoc(), t));
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(both));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// Copying an array of slices copies their addresses and their lengths.
struct CopyLowering : mlir::OpConversionPattern<CopyOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(CopyOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!heldSlice(op.getSrc().getType()))
      return mlir::failure();
    auto src = adaptor.getSrc(), dst = adaptor.getDst();
    if (src.size() != dst.size())
      return mlir::failure();
    for (unsigned i = 0; i < src.size(); ++i)
      make<CopyOp>(rw, op.getLoc(), src[i], dst[i]);
    rw.eraseOp(op);
    return mlir::success();
  }
};

// An erased buffer of slices, such as a spec field's in a directory of
// leases of records (ADR 0116): erased addresses and erased lengths.
struct ErasedLowering : mlir::OpConversionPattern<ErasedOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(ErasedOp op, OneToNOpAdaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!heldSlice(op.getType()))
      return mlir::failure();
    Type t = indexBuffer(op.getType());
    llvm::SmallVector<Value> both;
    for (unsigned j = 0; j < splitCount(op.getType()); ++j)
      both.push_back(make<ErasedOp>(rw, op.getLoc(), t));
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(both));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// `cast b` to a buffer of slices, a field of a buffer of leases (ADR
// 0116, step 1): n addresses, then n lengths, each filled with 0, so
// every element is empty. The lengths' view shares the addresses' length
// and sits 8 bytes per element further on.
struct ViewLowering : mlir::OpConversionPattern<ViewOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(ViewOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!heldSlice(op.getType()))
      return mlir::failure();
    Value addr = adaptor.getAddress().front();
    Value len = adaptor.getLength().front();
    Type t = SliceType::get(rw.getContext(), rw.getIndexType());
    auto i64 = rw.getI64Type();
    int64_t offset = 0;
    if (auto o = op->getAttrOfType<mlir::IntegerAttr>("pia.offset"))
      offset = o.getInt();
    auto addrs = make<ViewOp>(rw, op.getLoc(), t, addr, len);
    addrs->setAttrs(op->getAttrs());
    // An `unsafe view` reads the slices that are there.
    const bool raw = op->hasAttr("pia.raw");
    if (!raw)
      addrs->setAttr("pia.fill", rw.getIntegerAttr(i64, 0));
    Value n = make<LenOp>(rw, op.getLoc(), rw.getIndexType(), addrs);
    llvm::SmallVector<Value> views{addrs.getResult()};
    // Elements that are buffers of slices themselves (#1325) have one
    // address per part, each the next 8 bytes per element on.
    for (unsigned j = 1; j < splitCount(op.getType()); ++j) {
      auto next = make<ViewOp>(rw, op.getLoc(), t, addr, n);
      next->setAttr("pia.offset", rw.getIntegerAttr(i64, offset + 8 * j));
      if (!raw)
        next->setAttr("pia.fill", rw.getIntegerAttr(i64, 0));
      views.push_back(next);
    }
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(views));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// The address of a buffer of slices is its addresses' buffer's. In a cast
// back to bytes (`pia.offsets`) its lengths' lie after it, 8 bytes per element
// on, and so on for each part.
struct AddressLowering : mlir::OpConversionPattern<AddressOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(AddressOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!heldSlice(op.getSlice().getType()) &&
        llvm::none_of(op.getRest().getTypes(),
                      [](Type t) { return static_cast<bool>(heldSlice(t)); }))
      return mlir::failure();
    mlir::ValueRange slice = adaptor.getSlice();
    auto starts = op->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.offsets");
    llvm::SmallVector<Value> rest;
    llvm::SmallVector<int64_t> offsets;
    if (starts) {
      auto add = [&](mlir::ValueRange parts, int64_t from, size_t skip) {
        for (size_t k = skip; k < parts.size(); ++k) {
          rest.push_back(parts[k]);
          offsets.push_back(from + 8 * static_cast<int64_t>(k));
        }
      };
      add(slice, 0, 1);
      for (auto [i, parts] : llvm::enumerate(adaptor.getRest()))
        add(parts, starts[i], 0);
    }
    auto at =
        make<AddressOp>(rw, op.getLoc(), rw.getIndexType(), slice[0], rest);
    if (starts)
      at->setAttr("pia.offsets", rw.getDenseI64ArrayAttr(offsets));
    rw.replaceOp(op, at.getResult());
    return mlir::success();
  }
};

// A list of strings passed to C becomes its addresses and its lengths, from
// which the call makes C's list. `pia.string_lists`, the lists' operands,
// then names the addresses, each with the lengths after it.
struct ForeignLowering : mlir::OpConversionPattern<ForeignOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(ForeignOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    llvm::SmallVector<Value> args;
    llvm::SmallVector<int64_t> lists;
    for (mlir::ValueRange a : adaptor.getArgs()) {
      if (a.size() == 2)
        lists.push_back(int64_t(args.size()));
      llvm::append_range(args, a);
    }
    auto call = make<ForeignOp>(rw, op.getLoc(), op.getResultTypes(),
                                op.getSymbolAttr(), args);
    call->setAttrs(op->getAttrs());
    if (!lists.empty())
      call->setAttr(kStringLists, rw.getDenseI64ArrayAttr(lists));
    rw.replaceOp(op, call.getResults());
    return mlir::success();
  }
};

// A closure that captures a buffer of slices holds each of its buffers, in
// order, where a borrowed reference to it is made, read back and stored
// (ADR 0071, section 4).
template <typename Op> struct ClosureLowering : mlir::OpConversionPattern<Op> {
  using mlir::OpConversionPattern<Op>::OpConversionPattern;
  mlir::LogicalResult matchAndRewrite(
      Op op, typename mlir::OpConversionPattern<Op>::OneToNOpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    mlir::OperationState state(op->getLoc(), op->getName());
    for (mlir::ValueRange group : adaptor.getOperands())
      state.addOperands(group);
    llvm::SmallVector<Type> results;
    llvm::SmallVector<size_t> ends;
    for (Type t : op->getResultTypes()) {
      if (mlir::failed(this->getTypeConverter()->convertType(t, results)))
        return mlir::failure();
      ends.push_back(results.size());
    }
    state.addTypes(results);
    state.addAttributes(op->getAttrs());
    mlir::Operation *split = rw.create(state);
    llvm::SmallVector<llvm::SmallVector<Value>> groups;
    size_t next = 0;
    for (size_t end : ends) {
      llvm::SmallVector<Value> group;
      for (; next < end; ++next)
        group.push_back(split->getResult(next));
      groups.push_back(std::move(group));
    }
    rw.replaceOpWithMultiple(op, std::move(groups));
    return mlir::success();
  }
};

bool usesSliceBuffers(mlir::ModuleOp module) {
  bool found = false;
  auto held = [](Type t) { return static_cast<bool>(heldSlice(t)); };
  module.walk([&](mlir::Operation *op) {
    if (llvm::any_of(op->getOperandTypes(), held) ||
        llvm::any_of(op->getResultTypes(), held))
      found = true;
    if (auto f = mlir::dyn_cast<mlir::func::FuncOp>(op))
      if (llvm::any_of(f.getFunctionType().getInputs(), held) ||
          llvm::any_of(f.getFunctionType().getResults(), held))
        found = true;
    return found ? mlir::WalkResult::interrupt() : mlir::WalkResult::advance();
  });
  return found;
}

} // namespace

mlir::LogicalResult splitSliceBuffers(mlir::ModuleOp module) {
  if (!usesSliceBuffers(module))
    return mlir::success();
  mlir::MLIRContext *ctx = module.getContext();

  // Each parameter's attributes and names, to rebuild them after the
  // signature conversion makes new block arguments.
  struct Param {
    Type type;
    mlir::DictionaryAttr attrs;
    mlir::Location loc;
  };
  std::vector<std::pair<mlir::func::FuncOp, std::vector<Param>>> params;
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    if (f.isExternal())
      continue;
    std::vector<Param> ps;
    for (mlir::BlockArgument a : f.getArguments())
      ps.push_back(
          {a.getType(), f.getArgAttrDict(a.getArgNumber()), a.getLoc()});
    params.emplace_back(f, std::move(ps));
  }

  SplitTypes types;
  mlir::ConversionTarget target(*ctx);
  target.markUnknownOpDynamicallyLegal(
      [&](mlir::Operation *op) { return types.isLegal(op); });
  target.addDynamicallyLegalOp<mlir::func::FuncOp>([&](mlir::func::FuncOp f) {
    return types.isSignatureLegal(f.getFunctionType()) &&
           types.isLegal(&f.getBody());
  });
  mlir::RewritePatternSet patterns(ctx);
  patterns
      .add<LoadLowering, StoreLowering, LenLowering, SliceLowering,
           LoanLowering, ShareLowering, EmptyLowering, ErasedLowering,
           ViewLowering, AddressLowering, RegionLowering, CopyLowering,
           StateLowering, ForeignLowering, ClosureLowering<ClosureEnvOp>,
           ClosureLowering<ClosureUnpackOp>, ClosureLowering<ClosureStoreOp>>(
          types, ctx);
  mlir::populateFunctionOpInterfaceTypeConversionPattern<mlir::func::FuncOp>(
      patterns, types);
  mlir::populateCallOpTypeConversionPattern(patterns, types);
  mlir::populateReturnOpTypeConversionPattern(patterns, types);
  mlir::scf::populateSCFStructuralTypeConversionsAndLegality(types, patterns,
                                                             target);
  // The debugger has no description of a buffer of slices, so a local that
  // holds one is not shown.
  module.walk([&](DebugLocalOp op) {
    if (!types.isLegal(op.getOperation()))
      op.erase();
  });
  if (mlir::failed(
          mlir::applyPartialConversion(module, target, std::move(patterns))))
    return mlir::failure();

  // A buffer of slices is now its addresses, then its lengths, which keep
  // its attributes. The lengths buffer shares the addresses' length, and
  // pia.length_of naming an earlier argument moves with it.
  auto lengthOf = PiaDialect::getLengthOfAttrName();
  auto i64 = mlir::IntegerType::get(ctx, 64);
  for (auto &[f, ps] : params) {
    std::vector<unsigned> first;
    unsigned next = 0;
    for (const Param &p : ps) {
      first.push_back(next);
      next += heldSlice(p.type) ? splitCount(p.type) : 1;
    }
    if (next == ps.size())
      continue;
    llvm::SmallVector<mlir::DictionaryAttr> attrs;
    for (auto [i, p] : llvm::enumerate(ps)) {
      mlir::NamedAttrList list(p.attrs);
      if (auto shared = list.get(lengthOf))
        list.set(
            lengthOf,
            mlir::IntegerAttr::get(
                i64, first[mlir::cast<mlir::IntegerAttr>(shared).getInt()]));
      attrs.push_back(list.getDictionary(ctx));
      if (!heldSlice(p.type))
        continue;
      // The lengths share the addresses' length, or what that shares.
      if (mlir::isa<SliceType>(p.type) && !list.get(lengthOf))
        list.set(lengthOf, mlir::IntegerAttr::get(i64, first[i]));
      for (unsigned j = 1; j < splitCount(p.type); ++j) {
        attrs.push_back(list.getDictionary(ctx));
        f.getArgument(first[i] + j).setLoc(p.loc);
      }
    }
    f.setAllArgAttrs(attrs);
  }
  return mlir::success();
}

} // namespace pia::codegen
