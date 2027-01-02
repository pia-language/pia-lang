#include "transforms/ScalarizeRecords.h"

#include <optional>
#include <string>
#include <vector>

#include "dialect/ContractDialect.h"
#include "dialect/PiaDialect.h"
#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/Func/Transforms/FuncConversions.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/Dialect/SCF/Transforms/Patterns.h"
#include "mlir/IR/BuiltinAttributes.h"
#include "mlir/Transforms/DialectConversion.h"
#include "llvm/Config/llvm-config.h"

namespace pia::transforms {

using mlir::Type;
using mlir::Value;

namespace {

// While a generic's proofs over sorts are converted, a record with no
// fields is a stand-in for a type parameter (ADR 0043), which the verifier
// encodes as an uninterpreted sort: a leaf, not a record with no leaves.
thread_local bool keepStandIns = false;

// `t` as a record to replace with its fields, or null.
RecordType asRecord(Type t) {
  auto r = mlir::dyn_cast<RecordType>(t);
  if (r && keepStandIns && r.getFieldTypes().empty())
    return {};
  return r;
}

// What a buffer's elements are, or null where `t` is no buffer.
Type elementIn(Type t) {
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return a.getElementType();
  if (auto s = mlir::dyn_cast<SliceType>(t))
    return s.getElementType();
  return {};
}

// The record a buffer holds, if it holds records.
RecordType elementRecord(Type t) {
  Type e = elementIn(t);
  return e ? asRecord(e) : RecordType();
}

// The type of a buffer's elements, if they are records or buffers of them, at
// any depth (#2196): it is a buffer per field of theirs.
Type elementOfRecords(Type t) {
  Type e = elementIn(t);
  return e && (asRecord(e) || elementOfRecords(e)) ? e : Type();
}

// A box over a concept (ADR 0046, the cache-line amendment) is one cache
// line, `box_C = type { w0 : u64; ... }`, as IRGen makes it: a buffer of
// them is a buffer of lines, `[u64; words]` per element, not a buffer per
// word, so each box's words are together and a box is one row C sees.
// The word type, if `r` is such a line.
Type lineWord(RecordType r) {
  if (!r || !r.getName().starts_with("box_") || r.getFieldTypes().empty())
    return {};
  Type w = r.getFieldTypes().front();
  if (!mlir::isa<IntType>(w))
    return {};
  for (auto [i, name, f] :
       llvm::enumerate(r.getFieldNames(), r.getFieldTypes()))
    if (f != w || name.getValue() != ("w" + llvm::Twine(i)).str())
      return {};
  return w;
}

// A line's row type: `[u64; words]`.
ArrayType lineRow(RecordType r) {
  return ArrayType::get(r.getContext(), r.getFieldTypes().size(), lineWord(r));
}

// Whether no leaf of the record `r` is code's: every field is spec state,
// or `r` has none.
bool onlySpec(RecordType r) {
  return llvm::all_of(llvm::enumerate(r.getFieldTypes()), [&](auto f) {
    if (r.isSpecField(f.index()) ||
        mlir::isa<mlir::NoneType, UnboundedIntType, RealType, SortType,
                  NamesType>(f.value()))
      return true;
    auto inner = asRecord(f.value());
    return inner && onlySpec(inner);
  });
}

// A buffer of records with nothing in code would lose its length with its
// fields' buffers. It has one more leaf, before theirs, that only says how
// long it is (#2000): bytes that nothing loads, stores or copies.
bool lengthOnly(Type t) {
  RecordType r = elementRecord(t);
  return r && onlySpec(r);
}

Type byteType(mlir::MLIRContext *ctx) {
  return IntType::get(ctx, llvm::APInt(128, 0), llvm::APInt(128, 255));
}

// The scalar fields of `t`, depth first: a record's fields, recursively,
// or `t` itself. A buffer of records becomes one buffer per field, struct
// of arrays: `[pixel; 8]` is `[u8; 8]` four times.
void leaves(Type t, llvm::SmallVectorImpl<Type> &out) {
  // `()` holds nothing, as a record with no fields would (#1831).
  if (mlir::isa<mlir::NoneType>(t))
    return;
  if (auto r = asRecord(t)) {
    for (Type f : r.getFieldTypes()) leaves(f, out);
    return;
  }
  if (RecordType r = elementRecord(t); r && lineWord(r)) {
    if (auto a = mlir::dyn_cast<ArrayType>(t))
      out.push_back(ArrayType::get(t.getContext(), a.getLength(), lineRow(r)));
    else
      out.push_back(SliceType::get(t.getContext(), lineRow(r)));
    return;
  }
  if (Type e = elementOfRecords(t)) {
    llvm::SmallVector<Type> fields;
    if (lengthOnly(t))
      fields.push_back(byteType(t.getContext()));
    leaves(e, fields);
    for (Type f : fields) {
      if (auto a = mlir::dyn_cast<ArrayType>(t))
        out.push_back(ArrayType::get(t.getContext(), a.getLength(), f));
      else
        out.push_back(SliceType::get(t.getContext(), f));
    }
    return;
  }
  out.push_back(t);
}

bool hasRecordLeaves(Type t) {
  return mlir::isa<mlir::NoneType>(t) || static_cast<bool>(asRecord(t)) ||
         static_cast<bool>(elementOfRecords(t));
}

unsigned leafCount(Type t) {
  llvm::SmallVector<Type> out;
  leaves(t, out);
  return out.size();
}

// For each of `t`'s leaves, in leaves' order, the leaf whose length it
// shares, counted from `base`, or -1: the field buffers of a buffer of
// records share the first field's length, whether the buffer is `t`
// itself or a field of a record `t` holds (#667).
void leafLengthOf(Type t, unsigned base, llvm::SmallVectorImpl<int> &out) {
  if (auto r = asRecord(t)) {
    for (Type f : r.getFieldTypes())
      leafLengthOf(f, base, out);
    return;
  }
  if (Type e = elementOfRecords(t);
      e && mlir::isa<SliceType>(t) && !lineWord(elementRecord(t))) {
    int first = base + out.size();
    llvm::SmallVector<Type> fields;
    leaves(e, fields);
    for (size_t i = 0, n = fields.size() + lengthOnly(t); i < n; ++i)
      out.push_back(i == 0 ? -1 : first);
    return;
  }
  out.append(leafCount(t), -1);
}

// Which leaves of values of `types` share the length of an earlier one,
// for the verifier (#2001), or null when none does.
mlir::Attribute sharedLengths(mlir::TypeRange types) {
  llvm::SmallVector<int> shares;
  for (Type t : types)
    leafLengthOf(t, 0, shares);
  if (llvm::none_of(shares, [](int i) { return i >= 0; }))
    return {};
  llvm::SmallVector<int64_t> wide(shares.begin(), shares.end());
  return mlir::DenseI64ArrayAttr::get(types[0].getContext(), wide);
}

// The loops of `f`, in order, each with what it carries and, for a while,
// what it gives.
void eachLoop(mlir::func::FuncOp f,
              llvm::function_ref<void(mlir::Operation *, mlir::TypeRange,
                                      mlir::TypeRange)>
                  visit) {
  f.walk<mlir::WalkOrder::PreOrder>([&](mlir::Operation *op) {
    if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(op))
      visit(op, loop.getResultTypes(), {});
    if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(op))
      visit(op, loop.getInits().getTypes(), loop.getResultTypes());
  });
}

// Which of `t`'s leaves, in leaves' order, are spec state: the leaves of
// a spec field, at any depth (ADR 0058).
void leafSpec(Type t, bool spec, llvm::SmallVectorImpl<bool> &out) {
  if (mlir::isa<mlir::NoneType>(t))
    return;
  auto r = asRecord(t);
  if (!r) {
    Type e = elementOfRecords(t);
    if (!e || lineWord(elementRecord(t)) || lengthOnly(t))
      out.push_back(spec);
    if (e && !lineWord(elementRecord(t)))
      leafSpec(e, spec, out);
    return;
  }
  for (auto [i, ft] : llvm::enumerate(r.getFieldTypes()))
    leafSpec(ft, spec || r.isSpecField(i), out);
}

// The names of `t`'s leaves under `prefix`: `p.r`, `p.g`, ...
void leafNames(Type t, const std::string &prefix,
               std::vector<std::string> &out) {
  if (mlir::isa<mlir::NoneType>(t))
    return;
  auto r = asRecord(t);
  if (!r) {
    Type e = elementOfRecords(t);
    if (!e || lineWord(elementRecord(t)) || lengthOnly(t))
      out.push_back(prefix);
    if (e && !lineWord(elementRecord(t)))
      leafNames(e, prefix, out);
    return;
  }
  for (auto [name, ft] : llvm::zip(r.getFieldNames(), r.getFieldTypes()))
    leafNames(ft, (llvm::Twine(prefix) + "." + name.getValue()).str(), out);
}

class RecordTypes : public mlir::TypeConverter {
 public:
  RecordTypes() {
    addConversion([](Type t) { return t; });
    addConversion([](RecordType r, llvm::SmallVectorImpl<Type> &out)
                      -> std::optional<mlir::LogicalResult> {
      leaves(r, out);
      return mlir::success();
    });
    addConversion(
        [](mlir::NoneType, llvm::SmallVectorImpl<Type> &)
            -> std::optional<mlir::LogicalResult> { return mlir::success(); });
    auto buffer = [](Type t, llvm::SmallVectorImpl<Type> &out)
        -> std::optional<mlir::LogicalResult> {
      if (!elementOfRecords(t))
        return std::nullopt;
      leaves(t, out);
      return mlir::success();
    };
    addConversion([buffer](ArrayType t, llvm::SmallVectorImpl<Type> &out) {
      return buffer(t, out);
    });
    addConversion([buffer](SliceType t, llvm::SmallVectorImpl<Type> &out) {
      return buffer(t, out);
    });
  }
};

// Ops are created with the builder API of the LLVM in use.
template <typename Op, typename... Args>
Op make(mlir::OpBuilder &b, mlir::Location loc, Args &&...args) {
#if LLVM_VERSION_MAJOR >= 21
  return Op::create(b, loc, std::forward<Args>(args)...);
#else
  return b.create<Op>(loc, std::forward<Args>(args)...);
#endif
}

Type elementOf(Type buffer) {
  if (auto a = mlir::dyn_cast<ArrayType>(buffer)) return a.getElementType();
  return mlir::cast<SliceType>(buffer).getElementType();
}

// A spec-only field's buffer (ADR 0041) is erased by codegen, so the
// length every field's buffer shares is read from the first field in code.
bool specOnlyLeaf(Type buffer) {
  return mlir::isa<UnboundedIntType, RealType, SortType, NamesType>(
      elementOf(buffer));
}
unsigned lengthCarrier(mlir::ValueRange buffers) {
  for (auto [i, b] : llvm::enumerate(buffers))
    if (!specOnlyLeaf(b.getType())) return i;
  return 0;
}

// The buffers of the fields of a buffer of records `t`, of its leaves
// `buffers`: all but the one that is only its length.
mlir::ValueRange fieldBuffers(Type t, mlir::ValueRange buffers) {
  return lengthOnly(t) ? buffers.drop_front() : buffers;
}

llvm::SmallVector<Value> flatten(llvm::ArrayRef<mlir::ValueRange> ranges) {
  llvm::SmallVector<Value> out;
  for (mlir::ValueRange r : ranges) out.append(r.begin(), r.end());
  return out;
}

struct RecordLowering : mlir::OpConversionPattern<RecordOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult matchAndRewrite(
      RecordOp op, OneToNOpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    // A stand-in's value, such as the payload of a generic `None`, is an
    // unknown value of its sort.
    if (!asRecord(op.getType())) {
      rw.replaceOp(op, make<ArbitraryOp>(rw, op.getLoc(), op.getType()));
      return mlir::success();
    }
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(flatten(adaptor.getFields()));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

struct FieldLowering : mlir::OpConversionPattern<FieldOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult matchAndRewrite(
      FieldOp op, OneToNOpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    RecordType rt = op.getInput().getType();
    unsigned index = op.getIndex(), offset = 0;
    for (unsigned i = 0; i < index; ++i)
      offset += leafCount(rt.getFieldTypes()[i]);
    unsigned count = leafCount(rt.getFieldTypes()[index]);
    mlir::ValueRange all = adaptor.getInput();
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.emplace_back(all.begin() + offset, all.begin() + offset + count);
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// A recursive value (ADR 0047) is a leaf and stays one; a record payload
// is passed to its constructor as its fields, and taken out as them.
struct RecMakeLowering : mlir::OpConversionPattern<RecMakeOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult matchAndRewrite(
      RecMakeOp op, OneToNOpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    auto made = make<RecMakeOp>(rw, op.getLoc(), op.getType(),
                                op.getCtorAttr(), flatten(adaptor.getPayload()));
    if (auto kept = op->getAttr("pia.kept"))
      made->setAttr("pia.kept", kept);
    rw.replaceOp(op, made.getResult());
    return mlir::success();
  }
};

struct RecPayloadLowering : mlir::OpConversionPattern<RecPayloadOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult matchAndRewrite(
      RecPayloadOp op, OneToNOpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    llvm::SmallVector<Type> flat;
    llvm::SmallVector<unsigned> counts;
    for (Type t : op.getResultTypes()) {
      size_t before = flat.size();
      if (mlir::failed(getTypeConverter()->convertType(t, flat)))
        return mlir::failure();
      counts.push_back(flat.size() - before);
    }
    mlir::ValueRange input = adaptor.getInput();
    if (input.size() != 1) return mlir::failure();
    auto taken = make<RecPayloadOp>(rw, op.getLoc(), flat, input[0],
                                    op.getCtorAttr());
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    unsigned at = 0;
    for (unsigned n : counts) {
      results.emplace_back(taken.getResults().begin() + at,
                           taken.getResults().begin() + at + n);
      at += n;
    }
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// An arbitrary record, the result of an imported function (ADR 0039), is
// an arbitrary value per field.
struct ArbitraryLowering : mlir::OpConversionPattern<ArbitraryOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult matchAndRewrite(
      ArbitraryOp op, OneToNOpAdaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    llvm::SmallVector<Type> types;
    leaves(op.getResult().getType(), types);
    llvm::SmallVector<Value> fields;
    for (Type t : types)
      fields.push_back(make<ArbitraryOp>(rw, op.getLoc(), t).getResult());
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(fields));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// An empty buffer of records is an empty buffer of each field.
struct EmptyLowering : mlir::OpConversionPattern<EmptyOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult matchAndRewrite(
      EmptyOp op, OneToNOpAdaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    llvm::SmallVector<Type> types;
    if (mlir::failed(getTypeConverter()->convertType(op.getResult().getType(),
                                                     types)))
      return mlir::failure();
    llvm::SmallVector<Value> fields;
    for (Type t : types)
      fields.push_back(make<EmptyOp>(rw, op.getLoc(), t).getResult());
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(fields));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// `old p` on a record is `old` of each field.
// Whether every bound variable of a quantifier is of a legal type.
bool boundLegal(mlir::Region &body, const mlir::TypeConverter &types) {
  return llvm::all_of(body.front().getArgumentTypes(),
                      [&](Type t) { return types.isLegal(t); });
}

// A quantifier over a record binds each of its leaves instead (#1336), as
// a record parameter becomes one per field.
template <typename Q> struct QuantifierLowering : mlir::OpConversionPattern<Q> {
  using mlir::OpConversionPattern<Q>::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(Q op, typename Q::Adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    const mlir::TypeConverter &types = *this->getTypeConverter();
    if (boundLegal(op.getBody(), types))
      return mlir::failure();
    if (mlir::failed(rw.convertRegionTypes(&op.getBody(), types)))
      return mlir::failure();
    rw.modifyOpInPlace(op, [] {});
    return mlir::success();
  }
};

struct OldLowering : mlir::OpConversionPattern<contract::OldOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult matchAndRewrite(
      contract::OldOp op, OneToNOpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    llvm::SmallVector<Value> fields;
    for (Value v : flatten(adaptor.getOperands())) {
#if LLVM_VERSION_MAJOR >= 21
      fields.push_back(
          contract::OldOp::create(rw, op.getLoc(), v.getType(), v));
#else
      fields.push_back(
          rw.create<contract::OldOp>(op.getLoc(), v.getType(), v));
#endif
    }
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(fields));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// The field buffers of a buffer of records share one length, so a load,
// store or slice copied to each of them is in bounds exactly when the first
// copy is. The copies after the first are marked, and the verifier assumes
// their bound instead of reporting it again.
void shareBounds(mlir::ConversionPatternRewriter &rw, mlir::Operation *op) {
  op->setAttr(PiaDialect::getBoundsSharedAttrName(), rw.getUnitAttr());
}

// A load or store of a field's array is written in place as its record's is.
void keepInPlace(mlir::Operation *record, mlir::Operation *field) {
  if (mlir::Attribute mark = record->getAttr(PiaDialect::getInPlaceAttrName()))
    field->setAttr(PiaDialect::getInPlaceAttrName(), mark);
}

// `xs[i]` on a buffer of records reads element i of each field's buffer.
struct LoadLowering : mlir::OpConversionPattern<LoadOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult matchAndRewrite(
      LoadOp op, OneToNOpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    Type element = elementOfRecords(op.getBuffer().getType());
    if (!element)
      return mlir::failure();
    RecordType r = asRecord(element);
    Value index = adaptor.getIndex().front();
    llvm::SmallVector<Value> fields;
    // A line: its row, then each word of it.
    if (Type word = lineWord(r)) {
      mlir::Location loc = op.getLoc();
      Value row =
          make<LoadOp>(rw, loc, lineRow(r), adaptor.getBuffer().front(), index);
      for (unsigned k = 0; k < r.getFieldTypes().size(); ++k) {
        Value at = make<mlir::arith::ConstantIndexOp>(rw, loc, k);
        auto load = make<LoadOp>(rw, loc, word, row, at);
        shareBounds(rw, load);
        fields.push_back(load);
      }
      llvm::SmallVector<llvm::SmallVector<Value>> results;
      results.push_back(std::move(fields));
      rw.replaceOpWithMultiple(op, std::move(results));
      return mlir::success();
    }
    // The field buffers of a slice of records the element holds are one
    // length, and the verifier is told so (#2213).
    llvm::SmallVector<int> like;
    leafLengthOf(element, 0, like);
    auto buffers = fieldBuffers(op.getBuffer().getType(), adaptor.getBuffer());
    for (auto [i, b] : llvm::enumerate(buffers)) {
      Value longAs =
          i < like.size() && like[i] >= 0 ? buffers[like[i]] : Value();
      auto load = make<LoadOp>(rw, op.getLoc(), elementOf(b.getType()), b,
                               index, longAs);
      if (!fields.empty()) shareBounds(rw, load);
      // Its slices are the element's, or only shared by it (#1715).
      if (mlir::Attribute shared = op->getAttr("pia.shared"))
        load->setAttr("pia.shared", shared);
      if (mlir::Attribute owns = op->getAttr("pia.owns"))
        load->setAttr("pia.owns", owns);
      // Only an array is written through; a scalar is read as any other.
      if (mlir::isa<ArrayType>(load.getType()))
        keepInPlace(op, load);
      fields.push_back(load);
    }
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(fields));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// `xs[i] <- v` writes each field of v to its own buffer.
struct StoreLowering : mlir::OpConversionPattern<StoreOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult matchAndRewrite(
      StoreOp op, OneToNOpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    Type element = elementOfRecords(op.getBuffer().getType());
    if (!element)
      return mlir::failure();
    RecordType r = asRecord(element);
    Value index = adaptor.getIndex().front();
    // A line: its words into a row, and the row into the buffer.
    if (lineWord(r)) {
      mlir::Location loc = op.getLoc();
      auto row = make<RegionOp>(rw, loc, lineRow(r));
      for (auto [k, v] : llvm::enumerate(adaptor.getValue())) {
        Value at = make<mlir::arith::ConstantIndexOp>(rw, loc, k);
        shareBounds(rw, make<StoreOp>(rw, loc, v, row, at));
      }
      auto store = make<StoreOp>(rw, loc, row.getResult(),
                                 adaptor.getBuffer().front(), index);
      for (llvm::StringRef mark : {"pia.moved_out", "pia.fills", "pia.yielded"})
        if (op->hasAttr(mark))
          store->setAttr(mark, op->getAttr(mark));
      rw.eraseOp(op);
      return mlir::success();
    }
    bool first = true;
    // A slice of records is several slices that share the first one's
    // length, so only that one is checked to own nothing when filled.
    llvm::SmallVector<int> shares;
    leafLengthOf(element, 0, shares);
    unsigned k = 0;
    for (auto [v, b] : llvm::zip_equal(
             adaptor.getValue(),
             fieldBuffers(op.getBuffer().getType(), adaptor.getBuffer()))) {
      bool sharer = k < shares.size() && shares[k] >= 0;
      ++k;
      // A field read back from the same place, as `xs.[i].r <- v` leaves
      // the other fields, needs no write.
      // Not a move out of a linear element, whose mark the verifier reads
      // on the first store (#1227).
      // Nor an array that was written through.
      auto load = v.getDefiningOp<LoadOp>();
      bool written = load && load->hasAttr(PiaDialect::getInPlaceAttrName());
      if (load && load.getBuffer() == b && load.getIndex() == index &&
          !written && !op->hasAttr("pia.moved_out"))
        continue;
      // The first store written carries the bounds goal, whichever field
      // it is.
      auto store = make<StoreOp>(rw, op.getLoc(), v, b, index);
      // The store that empties an element moved out stays spec-only.
      for (llvm::StringRef mark : {"pia.moved_out", "pia.fills", "pia.yielded"})
        if (op->hasAttr(mark) && !(sharer && mark == "pia.fills"))
          store->setAttr(mark, op->getAttr(mark));
      if (written)
        keepInPlace(op, store);
      if (!first) shareBounds(rw, store);
      first = false;
    }
    rw.eraseOp(op);
    return mlir::success();
  }
};

// A local array of records, `let t : [handler; 4] = [...]`, is a region
// per field, as a parameter's buffer of records is a buffer per field.
struct RegionLowering : mlir::OpConversionPattern<RegionOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(RegionOp op, OneToNOpAdaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!elementOfRecords(op.getType()))
      return mlir::failure();
    llvm::SmallVector<Type> types;
    leaves(op.getType(), types);
    llvm::SmallVector<Value> fields;
    for (Type t : types) {
      auto region = make<RegionOp>(rw, op.getLoc(), t);
      region->setAttrs(op->getAttrDictionary());
      fields.push_back(region);
    }
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(fields));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// A specification's array of records, `[f for i < 2]`, is an array of each of
// their fields (#2616).
struct ArrayOfLowering : mlir::OpConversionPattern<ArrayOfOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(ArrayOfOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    Type element = elementOfRecords(op.getType());
    if (!element)
      return mlir::failure();
    mlir::Location loc = op.getLoc();
    llvm::SmallVector<Type> types;
    leaves(op.getType(), types);
    llvm::SmallVector<Value> fields;
    // The leaf that only says how long the array is.
    if (lengthOnly(op.getType())) {
      llvm::SmallVector<mlir::Attribute> zeros(
          op.getType().getLength(),
          rw.getIntegerAttr(rw.getIntegerType(128), 0));
      fields.push_back(make<ConstArrayOp>(
          rw, loc, types.front(), rw.getArrayAttr(zeros), mlir::StringAttr()));
    }
    // A line is one leaf, a row of its words.
    const bool lines = lineWord(asRecord(element)) != Type();
    for (unsigned k = 0; fields.size() < types.size(); ++k) {
      llvm::SmallVector<Value> of;
      for (mlir::ValueRange e : adaptor.getElements())
        of.push_back(
            lines ? make<ArrayOfOp>(rw, loc, lineRow(asRecord(element)), e)
                        .getResult()
                  : e[k]);
      fields.push_back(make<ArrayOfOp>(rw, loc, types[fields.size()], of));
    }
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(fields));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// A state that each thread has its own of (transforms/PerThread.h) is named
// on its op and on each argument that takes it, and leaf `i` of a record is
// named with it.
constexpr llvm::StringLiteral kPerThread = "pia.per_thread";
mlir::StringAttr threadLeaf(mlir::DictionaryAttr d, unsigned i) {
  auto key = d ? d.getAs<mlir::StringAttr>(kPerThread) : mlir::StringAttr();
  return key ? mlir::StringAttr::get(key.getContext(),
                                     key.getValue() + "$" + llvm::Twine(i))
             : key;
}
void markThreadLeaf(mlir::DictionaryAttr from, unsigned i,
                    mlir::Operation &to) {
  if (mlir::StringAttr key = threadLeaf(from, i))
    to.setAttr(kPerThread, key);
}

// A module state that holds a record (ADR 0120) is one global per field,
// `__pia_state_p$0`, `__pia_state_p$1`, as a buffer of records is a buffer
// per field. Its initial scalars are the fields' in the same order; a
// record state's value is computed at run time, so they are zero.
struct StateLowering : mlir::OpConversionPattern<StateOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(StateOp op, OneToNOpAdaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!elementOfRecords(op.getType()))
      return mlir::failure();
    llvm::SmallVector<Type> types;
    leaves(op.getType(), types);
    llvm::SmallVector<Value> fields;
    mlir::ArrayAttr init = op.getInit();
    for (auto [i, t] : llvm::enumerate(types)) {
      mlir::Attribute v = i < init.size() && init.size() == types.size()
                              ? init[i]
                              : rw.getI64IntegerAttr(0);
      auto field =
          make<StateOp>(rw, op.getLoc(), t,
                        rw.getStringAttr(op.getSymbol() + "$" + llvm::Twine(i)),
                        rw.getArrayAttr({v}));
      markThreadLeaf(op->getAttrDictionary(), i, *field);
      if (auto starts = op->getAttr("pia.starts"))
        field->setAttr("pia.starts", starts);
      fields.push_back(field);
    }
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(fields));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// Copying an array of records copies each field's buffer.
struct CopyLowering : mlir::OpConversionPattern<CopyOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(CopyOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!elementOfRecords(op.getSrc().getType()))
      return mlir::failure();
    for (auto [src, dst] :
         llvm::zip_equal(fieldBuffers(op.getSrc().getType(), adaptor.getSrc()),
                         fieldBuffers(op.getDst().getType(), adaptor.getDst())))
      make<CopyOp>(rw, op.getLoc(), src, dst)
          ->setAttrs(op->getAttrDictionary());
    rw.eraseOp(op);
    return mlir::success();
  }
};

// A spread iteration forgets the cells others own in each field's buffer
// of a buffer of records it writes (ADR 0060), as `join` over a buffer of
// monoid records does (ADR 0106).
struct HavocOthersLowering
    : mlir::OpConversionPattern<contract::HavocOthersOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(contract::HavocOthersOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!elementOfRecords(op.getBuffer().getType()))
      return mlir::failure();
    Value iv = adaptor.getIv().front();
    Value owner = op.getOwner() ? adaptor.getOwner().front() : Value();
    Value base = op.getBase() ? adaptor.getBase().front() : Value();
    Value size = op.getSize() ? adaptor.getSize().front() : Value();
    Value lead = op.getLead() ? adaptor.getLead().front() : Value();
    // `pia.written` names the buffer `iv` holds the new contents of, so
    // each field's buffer is written from the same field's (#1735).
    bool written = op->hasAttr("pia.written");
    for (auto [k, b] : llvm::enumerate(adaptor.getBuffer()))
      make<contract::HavocOthersOp>(rw, op.getLoc(), b,
                                    written ? adaptor.getIv()[k] : iv, owner,
                                    base, size, lead)
          ->setAttrs(op->getAttrDictionary());
    rw.eraseOp(op);
    return mlir::success();
  }
};

// A view of a buffer of records is the same view of each field's buffer.
struct SliceLowering : mlir::OpConversionPattern<SliceOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult matchAndRewrite(
      SliceOp op, OneToNOpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    if (!elementOfRecords(op.getBuffer().getType()))
      return mlir::failure();
    Value lo = adaptor.getLo().front(), hi = adaptor.getHi().front();
    llvm::SmallVector<Value> views;
    for (Value b : adaptor.getBuffer()) {
      auto view = make<SliceOp>(
          rw, op.getLoc(), SliceType::get(rw.getContext(), elementOf(b.getType())),
          b, lo, hi);
      if (!views.empty()) shareBounds(rw, view);
      views.push_back(view);
    }
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(views));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// A loan of a buffer of records is a loan of each field's buffer.
struct LoanLowering : mlir::OpConversionPattern<LoanOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(LoanOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!elementOfRecords(op.getBuffer().getType()))
      return mlir::failure();
    llvm::SmallVector<Value> views;
    for (Value b : adaptor.getBuffer())
      views.push_back(make<LoanOp>(
          rw, op.getLoc(),
          SliceType::get(rw.getContext(), elementOf(b.getType())), b));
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
    if (!elementOfRecords(op.getBuffer().getType()))
      return mlir::failure();
    for (Value b : adaptor.getBuffer())
      make<ShareOp>(rw, op.getLoc(), b);
    rw.eraseOp(op);
    return mlir::success();
  }
};

// The bytes an element of a field's buffer takes when a cast lays a
// buffer of records over bytes (ADR 0116, step 1): a slice is its address
// and its length, 16 bytes, and an integer its storage. IRGen's
// recordBytes sums the same sizes. 0 for anything else.
uint64_t castLeafBytes(Type leaf) {
  Type e = elementOf(leaf);
  // A fixed array of scalars (#1325) is a row of its elements.
  if (auto a = mlir::dyn_cast<ArrayType>(e)) {
    auto it = mlir::dyn_cast<IntType>(a.getElementType());
    if (!it)
      return 0;
    return a.getLength() *
           llvm::PowerOf2Ceil(std::max(1u, (it.getStorageWidth() + 7) / 8));
  }
  // A slice: its address and length. A slice of slices, a slice field of
  // a slice of records in an element (#1325), is the address of each of
  // its parts and their length.
  if (auto s = mlir::dyn_cast<SliceType>(e)) {
    uint64_t parts = 1;
    for (auto in = mlir::dyn_cast<SliceType>(s.getElementType()); in;
         in = mlir::dyn_cast<SliceType>(in.getElementType()))
      ++parts;
    return 8 * (parts + 1);
  }
  if (auto it = mlir::dyn_cast<IntType>(e))
    return llvm::PowerOf2Ceil(std::max(1u, (it.getStorageWidth() + 7) / 8));
  if (auto ft = mlir::dyn_cast<mlir::FloatType>(e))
    return ft.getWidth() / 8;
  if (auto it = mlir::dyn_cast<mlir::IntegerType>(e))
    return llvm::PowerOf2Ceil(std::max(1u, (it.getWidth() + 7) / 8));
  // A function reference is its address; only an `unsafe view` has one.
  if (mlir::isa<mlir::FunctionType>(e))
    return 8;
  return 0;
}

// The alignment a field's buffer needs in a cast: its bytes, which are a
// power of two, except for a fixed array's, which is aligned as its
// element. The cast lays the most aligned first, so every field stays
// aligned whatever the count.
uint64_t castLeafAlign(Type leaf) {
  uint64_t b = castLeafBytes(leaf);
  if (auto a = mlir::dyn_cast<ArrayType>(elementOf(leaf)))
    return a.getLength() == 0 ? 0 : b / a.getLength();
  return b;
}

// The order a cast lays the fields' buffers in, given the bytes an element of
// each takes: the most aligned first, and those that take none last.
llvm::SmallVector<unsigned> castOrder(llvm::ArrayRef<Type> leafTypes,
                                      llvm::ArrayRef<uint64_t> bytes) {
  llvm::SmallVector<unsigned> order(leafTypes.size());
  llvm::SmallVector<uint64_t> aligns;
  for (auto [i, t] : llvm::enumerate(leafTypes)) {
    order[i] = i;
    aligns.push_back(bytes[i] == 0 ? 0 : castLeafAlign(t));
  }
  std::stable_sort(order.begin(), order.end(), [&](unsigned a, unsigned b) {
    return aligns[a] > aligns[b];
  });
  return order;
}

// `cast b` to a buffer of records: a view of each field's buffer over the
// bytes, largest fields first so that each is aligned, field j at the
// address plus n times the sizes before it. The first view checks the
// alignment and says how many elements there are; the others share its
// length. Each is filled: slices empty, integers with their default, so a
// buffer of leases owns nothing until something is stored in it. An
// `unsafe view` (`pia.raw`) lays its elements out the same way and fills
// nothing: they are there already.
struct ViewLowering : mlir::OpConversionPattern<ViewOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(ViewOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!elementOfRecords(op.getType()))
      return mlir::failure();
    llvm::SmallVector<Type> leafTypes;
    leaves(op.getType(), leafTypes);
    // A spec-only field (ADR 0041) or a spec field (ADR 0058) takes no
    // bytes: its view is a buffer only the verifier sees, of unknown
    // contents, which codegen erases.
    llvm::SmallVector<bool> spec;
    leafSpec(op.getType(), false, spec);
    // In a proof over sorts, a field of a type parameter's stand-in, a
    // record with no fields, has a size known only at each instance
    // (#1513). The proof is never compiled, and the verifier reads each
    // field's view as a buffer of the view's length, so any size serves.
    auto fn = op->getParentOfType<mlir::func::FuncOp>();
    bool overSorts = fn && fn->hasAttr("pia.generic_proof");
    auto standIn = [&](Type leaf) {
      auto r = mlir::dyn_cast<RecordType>(elementOf(leaf));
      return overSorts && r && r.getFieldTypes().empty();
    };
    const bool raw = op->hasAttr("pia.raw");
    // A cast that fills nothing, to secrets of a plain type (ADR 0104), is
    // the view of their one field: it keeps the bytes and what is known of
    // their alignment.
    if (!raw && !op->hasAttr("pia.fill") && op->hasAttr("pia.within") &&
        leafTypes.size() == 1) {
      auto view = make<ViewOp>(rw, op.getLoc(), leafTypes[0],
                               adaptor.getAddress().front(),
                               adaptor.getLength().front());
      view->setAttrs(op->getDiscardableAttrDictionary());
      rw.replaceOp(op, view.getResult());
      return mlir::success();
    }
    llvm::SmallVector<uint64_t> bytes;
    for (auto [i, t] : llvm::enumerate(leafTypes)) {
      uint64_t b = spec[i] ? 0 : castLeafBytes(t);
      if (b == 0 && !spec[i] && standIn(t))
        b = 1;
      if (b == 0 && !spec[i] && !specOnlyLeaf(t))
        return mlir::failure();
      bytes.push_back(b);
    }
    if (llvm::all_of(bytes, [](uint64_t b) { return b == 0; }))
      return mlir::failure();
    Value addr = adaptor.getAddress().front();
    Value len = adaptor.getLength().front();
    auto i64 = rw.getI64Type();
    llvm::SmallVector<Value> views(leafTypes.size());
    Value shared;
    uint64_t offset = 0;
    for (unsigned j : castOrder(leafTypes, bytes)) {
      auto view = make<ViewOp>(rw, op.getLoc(), leafTypes[j], addr,
                               shared ? shared : len);
      // The first field's view stands for them all: the elements of the record
      // are in the buffer, and each other field is a part of them.
      if (auto each = op->getAttr("pia.each"); each && !shared && bytes[j] != 0)
        view->setAttr("pia.each", each);
      else if (auto none = op->getAttr("pia.no_bytes"); none && !shared)
        view->setAttr("pia.no_bytes", none);
      else if (shared || bytes[j] == 0)
        view->setAttr("pia.part", rw.getUnitAttr());
      if (bytes[j] == 0) {
        if (spec[j])
          view->setAttr(PiaDialect::getSpecStateAttrName(), rw.getUnitAttr());
        views[j] = view;
        continue;
      }
      if (!shared) {
        if (auto a = op->getAttr("pia.align"))
          view->setAttr("pia.align", a);
      } else {
        // n times the bytes before this field, added to the address.
        view->setAttr("pia.offset", rw.getIntegerAttr(i64, offset));
      }
      int64_t fill = 0;
      if (auto it = mlir::dyn_cast<IntType>(elementOf(leafTypes[j])))
        if (!it.contains(llvm::APInt(it.getLo().getBitWidth(), 0)))
          fill = it.getLo().getSExtValue();
      // A type's `where` may ask for other values than these (IRGen's
      // startingLeaves).
      if (auto starts =
              op->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.fill_leaves");
          starts &&
          mlir::isa<mlir::IntegerType, IntType>(elementOf(leafTypes[j])))
        fill = starts[j];
      if (raw) {
        view->setAttr("pia.raw", rw.getUnitAttr());
        view->setAttr("pia.unsafe", rw.getUnitAttr());
        // What is asked of the address is asked once.
        if (auto asks = op->getAttr("pia.asks"); asks && !shared)
          view->setAttr("pia.asks", asks);
        if (auto accepted = op->getAttr("pia.accepted"))
          view->setAttr("pia.accepted", accepted);
        // One field's cells are not all of the source's bytes, so this is not
        // `pia.within`; the trust report still tells whose memory it is.
        if (op->hasAttr("pia.within"))
          view->setAttr("pia.of_buffer", rw.getUnitAttr());
      } else {
        view->setAttr("pia.fill", rw.getIntegerAttr(i64, fill));
      }
      if (!shared)
        shared = make<LenOp>(rw, op.getLoc(), rw.getIndexType(), view);
      views[j] = view;
      offset += bytes[j];
    }
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    results.push_back(std::move(views));
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// The address of a buffer of records, cast back to bytes: its most
// aligned field's, which a cast laid first. The others go with it, since only
// a cast laid them side by side: a part of a longer buffer and a local array
// have them apart (#2397). `unsafe pointer` vouches for that itself.
struct AddressLowering : mlir::OpConversionPattern<AddressOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(AddressOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!elementOfRecords(op.getSlice().getType()))
      return mlir::failure();
    mlir::ValueRange buffers = adaptor.getSlice();
    llvm::SmallVector<bool> spec;
    leafSpec(op.getSlice().getType(), false, spec);
    llvm::SmallVector<Type> leafTypes;
    llvm::SmallVector<uint64_t> bytes;
    for (auto [i, b] : llvm::enumerate(buffers)) {
      leafTypes.push_back(b.getType());
      bytes.push_back(spec[i] ? 0 : castLeafBytes(b.getType()));
    }
    llvm::SmallVector<unsigned> order = castOrder(leafTypes, bytes);
    llvm::SmallVector<Value> rest;
    llvm::SmallVector<int64_t> offsets;
    uint64_t offset = bytes[order.front()];
    const bool vouched = op->hasAttr("pia.bytes") || op->hasAttr("pia.vouched");
    if (!vouched)
      for (unsigned j : llvm::ArrayRef(order).drop_front()) {
        if (bytes[j] == 0)
          continue;
        rest.push_back(buffers[j]);
        offsets.push_back(offset);
        offset += bytes[j];
      }
    auto at = make<AddressOp>(rw, op.getLoc(), rw.getIndexType(),
                              buffers[order.front()], rest);
    if (op->hasAttr("pia.bytes"))
      at->setAttr("pia.bytes", op->getAttr("pia.bytes"));
    if (!vouched)
      at->setAttr("pia.offsets", rw.getDenseI64ArrayAttr(offsets));
    rw.replaceOp(op, at.getResult());
    return mlir::success();
  }
};

// Every field's buffer has the same length; the first one in code is used.
struct LenLowering : mlir::OpConversionPattern<LenOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult matchAndRewrite(
      LenOp op, OneToNOpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    if (!elementOfRecords(op.getBuffer().getType()))
      return mlir::failure();
    mlir::ValueRange buffers = adaptor.getBuffer();
    // Not a spec field's buffer, which codegen erases (ADR 0058).
    llvm::SmallVector<bool> spec;
    leafSpec(op.getBuffer().getType(), false, spec);
    unsigned carrier = lengthCarrier(buffers);
    for (unsigned i = 0; i < buffers.size(); ++i)
      if (!spec[i] && !specOnlyLeaf(buffers[i].getType())) {
        carrier = i;
        break;
      }
    Value len =
        make<LenOp>(rw, op.getLoc(), rw.getIndexType(), buffers[carrier]);
    rw.replaceOp(op, len);
    return mlir::success();
  }
};

// `moved xs.[i]` of a buffer of records (#1227) reads the slot's state on
// the first field's buffer, where the first store of a move or a fill
// keeps it.
struct MovedLowering : mlir::OpConversionPattern<MovedOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(MovedOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    mlir::ValueRange buffers =
        fieldBuffers(op.getBuffer().getType(), adaptor.getBuffer());
    if (!elementOfRecords(op.getBuffer().getType()) || buffers.empty())
      return mlir::failure();
    Value moved = make<MovedOp>(rw, op.getLoc(), rw.getI1Type(),
                                buffers.front(), adaptor.getIndex().front());
    rw.replaceOp(op, moved);
    return mlir::success();
  }
};

// A value a test shows becomes its fields; `type` still says what they make.
struct ShowLowering : mlir::OpConversionPattern<contract::ShowOp> {
  using mlir::OpConversionPattern<contract::ShowOp>::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(contract::ShowOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    llvm::SmallVector<Value> values;
    for (mlir::ValueRange leaves : adaptor.getValues())
      values.append(leaves.begin(), leaves.end());
    make<contract::ShowOp>(rw, op.getLoc(), values, op.getLabel(), op.getType(),
                           op.getVariantsAttr());
    rw.eraseOp(op);
    return mlir::success();
  }
};

// A theory axiom's trigger whose term is a record (#1537): the call that
// computes it is now one result per leaf, and one of them names the same
// application, so the pattern keeps the first leaf of each term. A term
// with no leaves cannot be matched, so the trigger goes and Z3 picks its
// own patterns for the axiom.
struct TriggerLowering : mlir::OpConversionPattern<contract::TriggerOp> {
  using mlir::OpConversionPattern<contract::TriggerOp>::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(contract::TriggerOp op, OneToNOpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    llvm::SmallVector<Value> terms;
    for (mlir::ValueRange leaves : adaptor.getTerms()) {
      if (leaves.empty()) {
        rw.eraseOp(op);
        return mlir::success();
      }
      terms.push_back(leaves.front());
    }
    contract::TriggerOp::create(rw, op.getLoc(), terms);
    rw.eraseOp(op);
    return mlir::success();
  }
};

// A box's own ops (ADR 0046) take the object and the box as values: each
// record operand or result becomes its leaves, in order, and the op keeps
// its attributes, so codegen sees the object's fields and the box's words.
// An `abort ()` where a record is wanted is one of its fields' types, the
// same way (#1744).
constexpr llvm::StringLiteral kPublicResults = "pia.public_results";
constexpr llvm::StringLiteral kPublicCarried = "pia.public_carried";
constexpr llvm::StringLiteral kTold = "pia.told";
constexpr llvm::StringLiteral kMayKeep = "pia.may_keep";

template <typename Op> struct FlattenLowering : mlir::OpConversionPattern<Op> {
  using mlir::OpConversionPattern<Op>::OpConversionPattern;
  mlir::LogicalResult matchAndRewrite(
      Op op, typename mlir::OpConversionPattern<Op>::OneToNOpAdaptor adaptor,
      mlir::ConversionPatternRewriter &rw) const override {
    llvm::SmallVector<Value> operands = flatten(adaptor.getOperands());
    llvm::SmallVector<Type> types;
    llvm::SmallVector<unsigned> counts;
    for (Type t : op->getResultTypes()) {
      size_t before = types.size();
      if (mlir::failed(this->getTypeConverter()->convertType(t, types)))
        return mlir::failure();
      counts.push_back(types.size() - before);
    }
    mlir::OperationState state(op->getLoc(), op->getName());
    state.addOperands(operands);
    state.addTypes(types);
    state.addAttributes(op->getAttrs());
    mlir::Operation *flat = rw.create(state);
    // Which results are public (ADR 0104): each of a record's fields is.
    if (auto marks = op->template getAttrOfType<mlir::DenseBoolArrayAttr>(
            kPublicResults)) {
      llvm::SmallVector<bool> each;
      for (auto [n, is] : llvm::zip(counts, marks.asArrayRef()))
        each.append(n, is);
      flat->setAttr(kPublicResults, rw.getDenseBoolArrayAttr(each));
    }
    // Which operands a call may keep (Gen::noteMayKeep): each of a record's
    // fields is.
    if (auto marks =
            op->template getAttrOfType<mlir::DenseI32ArrayAttr>(kMayKeep)) {
      llvm::SmallVector<uint32_t> bits(marks.size(), 0);
      size_t at = 0;
      for (auto [i, parts] : llvm::enumerate(adaptor.getOperands()))
        for (size_t part = 0; part < parts.size(); ++part, ++at)
          for (auto [to, from] : llvm::zip(bits, marks.asArrayRef()))
            if (uint32_t(from) >> std::min<size_t>(i, 31) & 1)
              to |= uint32_t(1) << std::min<size_t>(at, 31);
      flat->setAttr(kMayKeep,
                    rw.getDenseI32ArrayAttr(llvm::to_vector(llvm::map_range(
                        bits, [](uint32_t b) { return int32_t(b); }))));
    }
    llvm::SmallVector<llvm::SmallVector<Value>> results;
    unsigned next = 0;
    for (unsigned n : counts) {
      llvm::SmallVector<Value> group;
      for (unsigned i = 0; i < n; ++i)
        group.push_back(flat->getResult(next++));
      results.push_back(std::move(group));
    }
    rw.replaceOpWithMultiple(op, std::move(results));
    return mlir::success();
  }
};

// Whether `f` is part of a generic's proof over sorts (ADR 0043).
bool isProof(mlir::func::FuncOp f) {
  return f && f->hasAttr("pia.generic_proof");
}

// `()` as an argument, which passes nothing.
struct UnitLowering : mlir::OpConversionPattern<ErasedOp> {
  using OpConversionPattern::OpConversionPattern;
  mlir::LogicalResult
  matchAndRewrite(ErasedOp op, OneToNOpAdaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    if (!mlir::isa<mlir::NoneType>(op.getType()))
      return mlir::failure();
    llvm::SmallVector<mlir::ValueRange> none(1);
    rw.replaceOpWithMultiple(op, none);
    return mlir::success();
  }
};

// Whether a function of this pass, a proof's when `proofs`, or an op
// outside every function, has records. Each function is skipped or walked
// whole, so no op looks up its function.
bool hasRecords(mlir::ModuleOp module, bool proofs) {
  auto isRecord = [](Type t) { return hasRecordLeaves(t); };
  auto opHas = [&](mlir::Operation *op) {
    return llvm::any_of(op->getOperandTypes(), isRecord) ||
           llvm::any_of(op->getResultTypes(), isRecord);
  };
  for (mlir::Operation &top : *module.getBody()) {
    if (auto f = mlir::dyn_cast<mlir::func::FuncOp>(top)) {
      if (isProof(f) != proofs)
        continue;
      if (llvm::any_of(f.getFunctionType().getInputs(), isRecord) ||
          llvm::any_of(f.getFunctionType().getResults(), isRecord))
        return true;
    }
    bool found = false;
    top.walk([&](mlir::Operation *op) {
      found = opHas(op);
      return found ? mlir::WalkResult::interrupt()
                   : mlir::WalkResult::advance();
    });
    if (found)
      return true;
  }
  return false;
}

// The tag IRGen's `pia.one_address` marks give leaf `leaf` of a value, as
// pairs of a leaf and a tag, or null when it is not an `option` of a
// reference's tag (ADR 0071).
mlir::IntegerAttr oneAddressAt(mlir::DictionaryAttr d, unsigned leaf) {
  auto marks =
      d ? d.getAs<mlir::DenseI64ArrayAttr>(PiaDialect::getOneAddressAttrName())
        : mlir::DenseI64ArrayAttr();
  for (unsigned j = 0; marks && j + 1 < marks.size(); j += 2)
    if (marks[j] == int64_t(leaf))
      return mlir::IntegerAttr::get(mlir::IntegerType::get(d.getContext(), 64),
                                    marks[j + 1]);
  return {};
}

// A block argument's source name, from the NameLoc IRGen gives parameters.
std::string argName(mlir::BlockArgument arg) {
  if (auto n = mlir::dyn_cast<mlir::NameLoc>(arg.getLoc()))
    return n.getName().str();
  return "";
}

// With -g, a loop carries a record in a block argument named for the local
// (`debugName` in src/irgen/Gen.cpp). Its fields are arguments of their
// own now, all with that name: each gets its field's, as `p.x`.
void nameCarriedFields(mlir::Block &block) {
  llvm::MutableArrayRef<mlir::BlockArgument> args = block.getArguments();
  while (!args.empty()) {
    mlir::Location loc = args.front().getLoc();
    auto n = mlir::dyn_cast<mlir::NameLoc>(loc);
    auto f =
        n ? mlir::dyn_cast<mlir::FusedLoc>(n.getChildLoc()) : mlir::FusedLoc();
    auto meta =
        f ? mlir::dyn_cast_or_null<mlir::DictionaryAttr>(f.getMetadata())
          : mlir::DictionaryAttr();
    auto type = meta ? meta.getAs<mlir::TypeAttr>("type") : mlir::TypeAttr();
    std::vector<std::string> names;
    if (type)
      leafNames(type.getValue(), n.getName().str(), names);
    if (names.size() < 2 || names.size() > args.size() ||
        !llvm::all_of(args.take_front(names.size()),
                      [&](auto a) { return a.getLoc() == loc; })) {
      args = args.drop_front();
      continue;
    }
    for (const std::string &name : names) {
      args.front().setLoc(
          mlir::NameLoc::get(mlir::StringAttr::get(loc.getContext(), name), f));
      args = args.drop_front();
    }
  }
}

}  // namespace

// A load or slice of a buffer of records becomes one copy per field, and
// a field nobody reads leaves its copy unused. An unused load would count
// as program code, with a bounds goal of its own, even when the record was
// read only by a contract, which raises none. So the unused copies of each
// group are erased. When the first copy, which carries the goal, is among
// them, the first copy still in use carries it instead. A group with no
// copy in use keeps its first, as a load of a scalar nobody reads keeps
// its goal. Later groups go first: what reads a row may be a field's copy that
// goes itself (#2510).
static void pruneFieldCopies(mlir::ModuleOp module) {
  auto shared = [](mlir::Operation *op) {
    return op->hasAttr(PiaDialect::getBoundsSharedAttrName());
  };
  auto sameBounds = [](mlir::Operation *a, mlir::Operation *b) {
    if (a->getName() != b->getName()) return false;
    // Operand 0 is the field's buffer; the rest are the index or bounds.
    for (unsigned i = 1; i < a->getNumOperands(); ++i)
      if (a->getOperand(i) != b->getOperand(i)) return false;
    return true;
  };
  llvm::SmallVector<llvm::SmallVector<mlir::Operation *>> groups;
  module.walk([&](mlir::Operation *op) {
    if (!mlir::isa<LoadOp, SliceOp>(op) || shared(op)) return;
    llvm::SmallVector<mlir::Operation *> group{op};
    for (mlir::Operation *next = op->getNextNode();
         next && shared(next) && sameBounds(op, next);
         next = next->getNextNode())
      group.push_back(next);
    if (group.size() > 1) groups.push_back(std::move(group));
  });
  for (auto &group : llvm::reverse(groups)) {
    mlir::Operation *carrier = nullptr;
    for (mlir::Operation *op : group)
      if (!op->use_empty()) {
        carrier = op;
        break;
      }
    if (!carrier) carrier = group.front();
    carrier->removeAttr(PiaDialect::getBoundsSharedAttrName());
    for (mlir::Operation *op : group)
      if (op != carrier && op->use_empty()) op->erase();
  }
}

mlir::LogicalResult scalarizeRecordsIn(mlir::ModuleOp module, bool proofs);

// The functions of a generic's proof over sorts keep their stand-in types,
// which the verifier encodes as uninterpreted sorts (ADR 0043), so they
// are converted on their own, after the rest of the module, with a record
// with no fields kept as a leaf. Records over the stand-ins, such as a
// container's `vec<t, a>`, then become their fields like any other (#770).
// The other pass's functions are set aside while one pass converts its
// own, so that no pattern, such as SCF's structural ones, sees them.
mlir::LogicalResult scalarizePass(mlir::ModuleOp module, bool proofs) {
  if (!hasRecords(module, proofs))
    return mlir::success();
  // The module's order, which the report follows, is put back after.
  std::vector<mlir::Operation *> order;
  for (mlir::Operation &op : *module.getBody())
    order.push_back(&op);
  std::vector<mlir::func::FuncOp> others;
  for (auto f : module.getOps<mlir::func::FuncOp>())
    if (isProof(f) != proofs)
      others.push_back(f);
  auto aside = mlir::ModuleOp::create(module.getLoc());
  for (auto f : others) {
    f->remove();
    aside.getBody()->push_back(f);
  }
  mlir::LogicalResult r = scalarizeRecordsIn(module, proofs);
  for (auto f : others) {
    f->remove();
    module.getBody()->push_back(f);
  }
  aside.erase();
  for (mlir::Operation *op : order)
    op->moveBefore(module.getBody(), module.getBody()->end());
  return r;
}

mlir::LogicalResult scalarizeRecords(mlir::ModuleOp module) {
  if (mlir::failed(scalarizePass(module, false)))
    return mlir::failure();
  struct Keep {
    Keep() { keepStandIns = true; }
    ~Keep() { keepStandIns = false; }
  } keep;
  return scalarizePass(module, true);
}

// Converts the functions of one pass, which scalarizePass has found to
// have records, with the other pass's set aside.
mlir::LogicalResult scalarizeRecordsIn(mlir::ModuleOp module, bool proofs) {
  mlir::MLIRContext *ctx = module.getContext();

  // Remember each parameter's name and type, to name its fields after the
  // conversion: the signature conversion makes new block arguments.
  struct Named {
    std::string name;
    Type type;
    mlir::Location loc;
  };
  std::vector<std::pair<mlir::func::FuncOp, std::vector<Named>>> params;
  // For each function's loops, in order, what shares a length (#2001), and
  // which of what it carries is public (ADR 0104).
  struct LoopMarks {
    mlir::Attribute carried, results, open;
  };
  using LoopLengths = std::pair<mlir::func::FuncOp, std::vector<LoopMarks>>;
  std::vector<LoopLengths> loopLengths;
  // The results' leaves that are spec fields (ADR 0058), for every
  // function, declarations included.
  std::vector<std::pair<mlir::func::FuncOp, llvm::SmallVector<bool>>>
      specResults;
  // The leaves of the results that a function makes public (ADR 0104).
  std::vector<std::pair<mlir::func::FuncOp, llvm::SmallVector<bool>>>
      toldResults;
  // The results that are an `option` of a reference, by their first
  // leaf, and the tag of the constructor with the reference (ADR 0071).
  std::vector<
      std::pair<mlir::func::FuncOp,
                llvm::SmallVector<std::pair<unsigned, mlir::Attribute>>>>
      oneAddressResults;
  // A declaration's arguments, likewise.
  std::vector<std::pair<mlir::func::FuncOp, llvm::SmallVector<Type>>> declArgs;
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    if (isProof(f) != proofs)
      continue;
    llvm::SmallVector<bool> rs;
    for (Type t : f.getResultTypes())
      leafSpec(t, false, rs);
    if (llvm::is_contained(rs, true))
      specResults.emplace_back(f, rs);
    llvm::SmallVector<bool> told;
    for (unsigned i = 0; i < f.getNumResults(); ++i)
      told.append(leafCount(f.getResultTypes()[i]),
                  f.getResultAttr(i, kTold) != nullptr);
    if (llvm::is_contained(told, true))
      toldResults.emplace_back(f, std::move(told));
    if (mlir::Attribute a = sharedLengths(f.getResultTypes()))
      f->setAttr("pia.result_lengths", a);
    llvm::SmallVector<std::pair<unsigned, mlir::Attribute>> marks;
    unsigned first = 0;
    for (unsigned i = 0; i < f.getNumResults(); ++i) {
      auto m = mlir::dyn_cast_or_null<mlir::DenseI64ArrayAttr>(
          f.getResultAttr(i, PiaDialect::getOneAddressAttrName()));
      for (unsigned j = 0; m && j + 1 < m.size(); j += 2)
        marks.emplace_back(
            first + m[j],
            mlir::IntegerAttr::get(mlir::IntegerType::get(ctx, 64), m[j + 1]));
      first += leafCount(f.getResultTypes()[i]);
    }
    if (!marks.empty())
      oneAddressResults.emplace_back(f, std::move(marks));
    // The conversion makes each loop anew, in place and without its
    // attributes, so these go on after it.
    LoopLengths &loops =
        loopLengths.emplace_back(f, LoopLengths::second_type{});
    eachLoop(
        f, [&](mlir::Operation *op, mlir::TypeRange in, mlir::TypeRange out) {
          mlir::Attribute open;
          if (auto marks =
                  op->getAttrOfType<mlir::DenseBoolArrayAttr>(kPublicCarried)) {
            llvm::SmallVector<bool> each;
            for (auto [t, is] : llvm::zip(in, marks.asArrayRef()))
              each.append(leafCount(t), is);
            open = mlir::DenseBoolArrayAttr::get(ctx, each);
          }
          loops.second.push_back({sharedLengths(in), sharedLengths(out), open});
        });
    if (f.isExternal())
      declArgs.emplace_back(f, llvm::SmallVector<Type>(f.getArgumentTypes()));
  }
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    // Each pass converts its own functions.
    if (f.isExternal() || isProof(f) != proofs)
      continue;
    std::vector<Named> ps;
    for (mlir::BlockArgument a : f.getArguments()) {
      mlir::Location inner = a.getLoc();
      if (auto n = mlir::dyn_cast<mlir::NameLoc>(inner))
        inner = n.getChildLoc();
      ps.push_back({argName(a), a.getType(), inner});
    }
    params.emplace_back(f, std::move(ps));
  }
  // Argument attributes such as pia.modifiers belong to the whole record;
  // each field keeps them.
  std::vector<std::vector<mlir::DictionaryAttr>> argAttrs;
  for (auto &[f, ps] : params) {
    std::vector<mlir::DictionaryAttr> attrs;
    for (unsigned i = 0; i < ps.size(); ++i) attrs.push_back(f.getArgAttrDict(i));
    argAttrs.push_back(std::move(attrs));
  }

  // A function with a buffer of records gets one buffer per field, whose
  // facts the goal about one field never needs; the verifier slices its
  // goals.
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    if (isProof(f) != proofs)
      continue;
    bool buffers = llvm::any_of(f.getArgumentTypes(), elementOfRecords) ||
                   llvm::any_of(f.getResultTypes(), elementOfRecords);
    if (!buffers && !f.isExternal())
      f.walk([&](mlir::Operation *op) {
        if (llvm::any_of(op->getResultTypes(), elementOfRecords) ||
            llvm::any_of(op->getOperandTypes(), elementOfRecords)) {
          buffers = true;
          return mlir::WalkResult::interrupt();
        }
        return mlir::WalkResult::advance();
      });
    if (buffers)
      f->setAttr(PiaDialect::getRecordBuffersAttrName(),
                 mlir::UnitAttr::get(ctx));
  }

  RecordTypes types;
  mlir::ConversionTarget target(*ctx);
  // The other pass's functions are left as they are.
  auto otherPass = [&](mlir::Operation *op) {
    auto f = mlir::dyn_cast<mlir::func::FuncOp>(op);
    if (!f)
      f = op->getParentOfType<mlir::func::FuncOp>();
    return f && isProof(f) != proofs;
  };
  target.addDynamicallyLegalOp<RecordOp, FieldOp>(otherPass);
  target.addDynamicallyLegalOp<LoadOp, StoreOp, SliceOp, LenOp, MovedOp>(
      [&](mlir::Operation *op) { return otherPass(op) || types.isLegal(op); });
  target.markUnknownOpDynamicallyLegal(
      [&](mlir::Operation *op) { return otherPass(op) || types.isLegal(op); });
  target.addDynamicallyLegalOp<contract::ForallOp, contract::ExistsOp>(
      [&](mlir::Operation *op) {
        return otherPass(op) ||
               (types.isLegal(op) && boundLegal(op->getRegion(0), types));
      });
  target.addDynamicallyLegalOp<mlir::func::FuncOp>([&](mlir::func::FuncOp f) {
    if (otherPass(f))
      return true;
    return types.isSignatureLegal(f.getFunctionType()) &&
           types.isLegal(&f.getBody());
  });

  mlir::RewritePatternSet patterns(ctx);
  patterns
      .add<RecordLowering, FieldLowering, ArbitraryLowering, EmptyLowering,
           HavocOthersLowering, OldLowering, LoadLowering, StoreLowering,
           SliceLowering, LoanLowering, LenLowering, MovedLowering,
           ViewLowering, ShareLowering, AddressLowering, RecMakeLowering,
           RecPayloadLowering, RegionLowering, ArrayOfLowering, StateLowering,
           CopyLowering, TriggerLowering, ShowLowering, UnitLowering,
           FlattenLowering<BoxPackOp>, FlattenLowering<BoxCallOp>,
           FlattenLowering<BoxHoldsOp>, FlattenLowering<BoxUnpackOp>,
           FlattenLowering<BoxEmptyOp>, FlattenLowering<BoxDropOp>,
           FlattenLowering<BoxGiveOp>, FlattenLowering<GeneratorOp>,
           FlattenLowering<DebugLocalOp>, FlattenLowering<MarkOp>,
           FlattenLowering<contract::TellsOp>, FlattenLowering<ClosureEnvOp>,
           FlattenLowering<ClosureUnpackOp>, FlattenLowering<ClosureStoreOp>,
           FlattenLowering<AbortOp>, QuantifierLowering<contract::ForallOp>,
           QuantifierLowering<contract::ExistsOp>>(types, ctx);
  mlir::populateFunctionOpInterfaceTypeConversionPattern<mlir::func::FuncOp>(
      patterns, types);
  // A call keeps its attributes, as a box op does: MLIR's own call
  // conversion drops them, and the verifier reads them, such as
  // `pia.unsafe` and `pia.cost_bound` (#1246).
  patterns.add<FlattenLowering<mlir::func::CallOp>>(types, ctx);
  mlir::populateReturnOpTypeConversionPattern(patterns, types);
  mlir::scf::populateSCFStructuralTypeConversionsAndLegality(types, patterns,
                                                             target);

  if (mlir::failed(
          mlir::applyPartialConversion(module, target, std::move(patterns))))
    return mlir::failure();
  pruneFieldCopies(module);

  for (LoopLengths &loops : loopLengths) {
    size_t k = 0;
    eachLoop(loops.first,
             [&](mlir::Operation *op, mlir::TypeRange, mlir::TypeRange) {
               const LoopMarks &marks = loops.second[k++];
               if (marks.carried)
                 op->setAttr("pia.carried_lengths", marks.carried);
               if (marks.results)
                 op->setAttr("pia.result_lengths", marks.results);
               if (marks.open)
                 op->setAttr(kPublicCarried, marks.open);
             });
  }

  for (auto &p : params)
    p.first.walk([&](mlir::Block *b) {
      if (!b->isEntryBlock() || b->getParentOp() != p.first.getOperation())
        nameCarriedFields(*b);
    });
  for (size_t k = 0; k < params.size(); ++k) {
    auto &[f, ps] = params[k];
    unsigned next = 0;
    llvm::SmallVector<mlir::DictionaryAttr> attrs;
    // Where each parameter's leaves start, for `pia.apart` below.
    llvm::SmallVector<unsigned> starts;
    for (size_t i = 0; i < ps.size(); ++i) {
      starts.push_back(next);
      std::vector<std::string> names;
      leafNames(ps[i].type, ps[i].name, names);
      // The field buffers of a slice of records share one length, which
      // pia.length_of records for the verifier and the C entry point. A
      // record's field that is a slice of records shares the same way.
      unsigned base = next;
      llvm::SmallVector<int> lengthOf;
      leafLengthOf(ps[i].type, base, lengthOf);
      llvm::SmallVector<bool> spec;
      leafSpec(ps[i].type, false, spec);
      // A value of a lowered type (ADR 0074, section 3) is spliced as a
      // view of its buffer, so only the buffer's leaf keeps the splice's
      // name and the view.
      std::optional<unsigned> viewLeaf;
      if (auto view =
              argAttrs[k][i]
                  ? argAttrs[k][i].getAs<mlir::DictionaryAttr>("pia.lower_view")
                  : mlir::DictionaryAttr())
        if (auto rt = mlir::dyn_cast<RecordType>(ps[i].type)) {
          unsigned field =
              mlir::cast<mlir::IntegerAttr>(view.get("field")).getInt();
          llvm::SmallVector<Type> before;
          for (unsigned j = 0; j < field; ++j)
            recordLeaves(rt.getFieldTypes()[j], before);
          viewLeaf = before.size();
        }
      for (const std::string &name : names) {
        mlir::BlockArgument a = f.getArgument(next);
        a.setLoc(name.empty() ? ps[i].loc
                              : mlir::NameLoc::get(
                                    mlir::StringAttr::get(ctx, name),
                                    ps[i].loc));
        mlir::DictionaryAttr d = argAttrs[k][i];
        if (!lengthOf.empty() && lengthOf[next - base] >= 0) {
          mlir::NamedAttrList list(d);
          list.set(PiaDialect::getLengthOfAttrName(),
                   mlir::IntegerAttr::get(mlir::IntegerType::get(ctx, 64),
                                          lengthOf[next - base]));
          d = list.getDictionary(ctx);
        }
        if (viewLeaf && next - base != *viewLeaf) {
          mlir::NamedAttrList list(d);
          list.erase("pia.lower_view");
          list.erase("pia.lower_name");
          list.erase("pia.lower_dest");
          list.erase("pia.lower_access");
          d = list.getDictionary(ctx);
        }
        if (elementOfRecords(ps[i].type))
          if (mlir::StringAttr key = threadLeaf(d, next - base)) {
            mlir::NamedAttrList list(d);
            list.set(kPerThread, key);
            d = list.getDictionary(ctx);
          }
        // An `option` of a reference is one address at the C boundary:
        // its tag's leaf says so, and the reference's leaf follows.
        if (d && d.get(PiaDialect::getOneAddressAttrName())) {
          mlir::NamedAttrList list(d);
          list.erase(PiaDialect::getOneAddressAttrName());
          if (auto tag = oneAddressAt(argAttrs[k][i], next - base))
            list.set(PiaDialect::getOneAddressAttrName(), tag);
          d = list.getDictionary(ctx);
        }
        // The buffers a call may write though it hands none back (#2180).
        if (auto written = d ? d.getAs<mlir::DenseI64ArrayAttr>("pia.may_write")
                             : mlir::DenseI64ArrayAttr()) {
          mlir::NamedAttrList list(d);
          list.erase("pia.may_write");
          if (llvm::is_contained(written.asArrayRef(), int64_t(next - base)))
            list.set("pia.may_write", mlir::UnitAttr::get(ctx));
          d = list.getDictionary(ctx);
        }
        // A spec field's leaf is a spec parameter, which codegen erases.
        if (spec[next - base]) {
          mlir::NamedAttrList list(d);
          list.set(PiaDialect::getSpecStateAttrName(),
                   mlir::UnitAttr::get(ctx));
          d = list.getDictionary(ctx);
        }
        attrs.push_back(d);
        ++next;
      }
    }
    starts.push_back(next);
    f.setAllArgAttrs(attrs);
    // IRGen's `pia.apart` names parameters: it now names their leaves,
    // with the new count first. A record IRGen marked holds one buffer,
    // and codegen marks only the leaves that are buffers.
    if (auto marks = f->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.apart")) {
      llvm::ArrayRef<int64_t> m = marks.asArrayRef();
      if (m.empty() || m[0] != int64_t(ps.size())) {
        f->removeAttr("pia.apart");
        continue;
      }
      llvm::SmallVector<int64_t> leaves{int64_t(next)};
      for (int64_t i : m.drop_front())
        for (unsigned l = starts[i]; l < starts[i + 1]; ++l)
          leaves.push_back(l);
      f->setAttr("pia.apart", mlir::DenseI64ArrayAttr::get(ctx, leaves));
    }
  }
  for (auto &[f, ts] : declArgs) {
    llvm::SmallVector<bool> spec;
    for (Type t : ts)
      leafSpec(t, false, spec);
    for (auto [i, sp] : llvm::enumerate(spec))
      if (sp && i < f.getNumArguments())
        f.setArgAttr(i, PiaDialect::getSpecStateAttrName(),
                     mlir::UnitAttr::get(ctx));
  }
  for (auto &[f, marks] : oneAddressResults) {
    for (unsigned i = 0; i < f.getNumResults(); ++i)
      f.removeResultAttr(
          i, mlir::StringAttr::get(ctx, PiaDialect::getOneAddressAttrName()));
    for (auto &[i, m] : marks)
      f.setResultAttr(i, PiaDialect::getOneAddressAttrName(), m);
  }
  for (auto &[f, rs] : toldResults)
    for (auto [i, is] : llvm::enumerate(rs))
      if (i < f.getNumResults()) {
        if (is)
          f.setResultAttr(i, kTold, mlir::UnitAttr::get(ctx));
        else
          f.removeResultAttr(i, mlir::StringAttr::get(ctx, kTold));
      }
  for (auto &[f, rs] : specResults)
    for (auto [i, sp] : llvm::enumerate(rs))
      if (sp && i < f.getNumResults())
        f.setResultAttr(i, PiaDialect::getSpecStateAttrName(),
                        mlir::UnitAttr::get(ctx));
  return mlir::success();
}

void recordLeaves(Type t, llvm::SmallVectorImpl<Type> &out) { leaves(t, out); }

bool holdsNoCode(RecordType r) { return onlySpec(r); }

std::vector<StoredLeaf> storedLeaves(RecordType r) {
  auto one = SliceType::get(r.getContext(), r);
  llvm::SmallVector<Type> types;
  llvm::SmallVector<bool> spec;
  std::vector<std::string> names;
  leaves(one, types);
  leafSpec(one, false, spec);
  leafNames(one, "", names);
  if (types.size() != spec.size() || types.size() != names.size())
    return {};
  llvm::SmallVector<uint64_t> bytes;
  for (auto [i, t] : llvm::enumerate(types)) {
    bytes.push_back(spec[i] ? 0 : castLeafBytes(t));
    if (bytes.back() == 0 && !spec[i] && !specOnlyLeaf(t))
      return {};
  }
  std::vector<uint64_t> offsets(types.size());
  uint64_t offset = 0;
  for (unsigned j : castOrder(types, bytes)) {
    offsets[j] = offset;
    offset += bytes[j];
  }
  std::vector<StoredLeaf> out;
  for (unsigned i = 0; i < types.size(); ++i)
    if (bytes[i] != 0)
      out.push_back({llvm::StringRef(names[i]).ltrim('.').str(),
                     elementOf(types[i]), offsets[i], bytes[i]});
  return out;
}

}  // namespace pia::transforms
