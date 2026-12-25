#include "verify/RowSeeds.h"

#include <optional>
#include <string>

#include "dialect/ContractDialect.h"
#include "dialect/PiaDialect.h"
#include "transforms/ScalarizeRecords.h"
#include "verify/Verifier.h"
#include "z3++.h"
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/APSInt.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallString.h"

namespace pia::verify {

namespace {

using mlir::Type;

// What Z3 may spend on one property's rows. A count, not a clock, so that
// every machine finds the same ones.
constexpr unsigned kSeedRlimit = 16000000;
// The length that a slice in one is kept to when the requires lets it.
constexpr uint64_t kShort = 12;
// The most choices a seed has, which the harness's PIA_SEED repeats.
constexpr size_t kSeedChoices = 1024;

// A leaf of a value once records are scalarized: a scalar, or a buffer's
// elements with its length and, for a buffer of slices, theirs.
struct Leaf {
  z3::expr value;
  std::optional<z3::expr> length, lengths;
};

// Turns the parameters' values in a model into choices, as Pia.Test.Arb's
// `draw` reads them: an integer is its distance from the value nearest 0.
class Choices {
public:
  Choices(z3::context &ctx, unsigned width) : ctx_(ctx), width_(width) {}

  // Of one model, for the types whose variants are given.
  void start(const z3::model &model, unsigned long long size) {
    model_ = model;
    size_ = size;
    choices_.clear();
    differs_ = ctx_.bool_val(false);
    typed_ = ctx_.bool_val(true);
    outside_ = false;
  }

  // Adds the choices that draw a `t`. False when a `t` is not drawn by
  // choices known here, such as a recursive value's.
  bool add(Type t, mlir::DictionaryAttr variants, llvm::ArrayRef<Leaf> leaves) {
    if (choices_.size() > kSeedChoices)
      return false;
    if (auto r = mlir::dyn_cast<RecordType>(t))
      return addRecord(r, variants, leaves);
    if (leaves.empty())
      return false;
    const Leaf &v = leaves.front();
    if (auto a = mlir::dyn_cast<ArrayType>(t))
      return addElements(a.getElementType(), a.getLength(), variants, leaves);
    if (auto s = mlir::dyn_cast<SliceType>(t)) {
      if (!v.length)
        return false;
      llvm::APInt n = number(*v.length);
      if (n.isNegative() || n.ugt(size_))
        return false;
      choices_.push_back(n.getZExtValue());
      return addElements(s.getElementType(), n.getZExtValue(), variants,
                         leaves);
    }
    if (t.isInteger(1)) {
      z3::expr b = evaluated(v.value);
      choices_.push_back(b.is_true() ? 1 : 0);
      return true;
    }
    if (auto i = mlir::dyn_cast<IntType>(t))
      return addTyped(v.value, i.getLo(), i.getHi());
    if (mlir::isa<mlir::IndexType>(t))
      return addTyped(v.value, llvm::APInt(width_, 0),
                      llvm::APInt::getMaxValue(64).zext(width_));
    if (auto f = mlir::dyn_cast<mlir::FloatType>(t))
      return addFloat(v.value, f);
    return false;
  }

  const std::vector<uint64_t> &choices() const { return choices_; }
  // Whether a model differs from this one in a value it read.
  const z3::expr &differs() const { return differs_; }
  // Whether an integer the model gave is outside its type, which a query says
  // only of the elements it names, and that those read here are inside.
  bool outside() const { return outside_; }
  const z3::expr &typed() const { return typed_; }

private:
  // The model's value of `e`, which the next model may not repeat with all
  // the others.
  z3::expr evaluated(const z3::expr &e) {
    z3::expr v = model_->eval(e, /*model_completion=*/true);
    differs_ = differs_ || e != v;
    return v;
  }

  llvm::APInt number(const z3::expr &e) {
    z3::expr v = evaluated(e);
    unsigned bits = e.get_sort().bv_size();
    std::string text = v.is_numeral() ? v.get_decimal_string(0) : "0";
    // One bit more than the digits need, since they are read unsigned.
    return llvm::APInt(bits + 1, text, 10).trunc(bits);
  }

  z3::expr constant(const llvm::APInt &v) {
    llvm::SmallString<40> text;
    v.sextOrTrunc(width_).toStringSigned(text);
    return ctx_.bv_val(text.c_str(), width_);
  }

  bool addTyped(const z3::expr &e, const llvm::APInt &lo,
                const llvm::APInt &hi) {
    llvm::APInt v = number(e);
    unsigned bits = std::max(lo.getBitWidth(), width_) + 1;
    outside_ |=
        v.sext(bits).slt(lo.sext(bits)) || v.sext(bits).sgt(hi.sext(bits));
    typed_ = typed_ && z3::sle(constant(lo), e) && z3::sle(e, constant(hi));
    return addInteger(v, lo, hi);
  }

  bool addInteger(llvm::APInt v, const llvm::APInt &low,
                  const llvm::APInt &high) {
    unsigned bits =
        std::max({v.getBitWidth(), low.getBitWidth(), high.getBitWidth()}) + 1;
    v = v.sext(bits);
    llvm::APInt lo = low.sext(bits), hi = high.sext(bits);
    llvm::APInt zero(bits, 0);
    llvm::APInt mid = lo.sgt(zero) ? lo : hi.slt(zero) ? hi : zero;
    if (v.slt(lo) || v.sgt(hi))
      v = mid;
    // Both ways from the middle, a choice says which.
    if (lo != mid && hi != mid)
      choices_.push_back(v.slt(mid) ? 1 : 0);
    llvm::APInt far = (v - mid).abs();
    if (far.getActiveBits() > 64)
      return false;
    choices_.push_back(far.getZExtValue());
    return true;
  }

  // A float is a small whole number, or else its bits.
  bool addFloat(const z3::expr &value, mlir::FloatType type) {
    if (!type.isF32() && !type.isF64())
      return false;
    llvm::APInt bits = number(value);
    llvm::APFloat f(type.getFloatSemantics(), bits);
    llvm::APSInt whole(32, /*isUnsigned=*/false);
    bool exact = false;
    if (!(f.isZero() && f.isNegative()) &&
        f.convertToInteger(whole, llvm::APFloat::rmTowardZero, &exact) ==
            llvm::APFloat::opOK &&
        exact) {
      choices_.push_back(0);
      return addInteger(whole, llvm::APInt::getSignedMinValue(32),
                        llvm::APInt::getSignedMaxValue(32));
    }
    choices_.push_back(2);
    choices_.push_back(bits.getZExtValue());
    return true;
  }

  bool addElements(Type t, uint64_t n, mlir::DictionaryAttr variants,
                   llvm::ArrayRef<Leaf> leaves) {
    for (uint64_t i = 0; i < n; ++i) {
      z3::expr at = ctx_.bv_val(i, width_);
      llvm::SmallVector<Leaf> element;
      for (const Leaf &l : leaves) {
        Leaf e{z3::select(l.value, at), std::nullopt, std::nullopt};
        if (l.lengths)
          e.length = z3::select(*l.lengths, at);
        element.push_back(std::move(e));
      }
      if (!add(t, variants, element))
        return false;
    }
    return true;
  }

  bool addRecord(RecordType r, mlir::DictionaryAttr variants,
                 llvm::ArrayRef<Leaf> leaves) {
    llvm::SmallVector<llvm::ArrayRef<Leaf>> fields;
    size_t at = 0;
    for (Type t : r.getFieldTypes()) {
      llvm::SmallVector<Type> own;
      transforms::recordLeaves(t, own);
      if (at + own.size() > leaves.size())
        return false;
      fields.push_back(leaves.slice(at, own.size()));
      at += own.size();
    }
    auto names = variants ? variants.getAs<mlir::ArrayAttr>(r.getName())
                          : mlir::ArrayAttr();
    if (!names) {
      for (auto [t, own] : llvm::zip(r.getFieldTypes(), fields))
        if (!add(t, variants, own))
          return false;
      return true;
    }
    // A variant: its tag, then a field for each payload by its constructor's
    // name. The derived `draw` chooses a constructor with the ones that have
    // no payload first, and makes no choice of one.
    if (fields.empty() || fields.front().empty())
      return false;
    llvm::APInt tag = number(fields.front().front().value);
    if (tag.isNegative() || tag.uge(names.size()))
      return false;
    auto payload = [&](size_t i) {
      return r.fieldIndex(mlir::cast<mlir::StringAttr>(names[i]).getValue());
    };
    size_t chosen = tag.getZExtValue(), place = 0;
    for (size_t i = 0; i < names.size(); ++i) {
      bool bare = !payload(i), chosenBare = !payload(chosen);
      place += bare == chosenBare ? i < chosen : bare;
    }
    if (names.size() > 1)
      choices_.push_back(place);
    std::optional<unsigned> held = payload(chosen);
    return !held || add(r.getFieldTypes()[*held], variants, fields[*held]);
  }

  z3::context &ctx_;
  unsigned width_;
  std::optional<z3::model> model_;
  unsigned long long size_ = 0;
  std::vector<uint64_t> choices_;
  z3::expr differs_{ctx_}, typed_{ctx_};
  bool outside_ = false;
};

// The Z3 constant that a query declares as `name`, for a value of the leaf
// type `t`, or nothing when it has no choices.
std::optional<z3::sort> sortOf(z3::context &ctx, Type t, unsigned width) {
  if (mlir::isa<IntType, mlir::IndexType>(t))
    return ctx.bv_sort(width);
  if (t.isInteger(1))
    return ctx.bool_sort();
  if (auto f = mlir::dyn_cast<mlir::FloatType>(t))
    return ctx.bv_sort(f.getWidth());
  Type element;
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    element = a.getElementType();
  else if (auto s = mlir::dyn_cast<SliceType>(t))
    element = s.getElementType();
  if (!element)
    return std::nullopt;
  std::optional<z3::sort> of = sortOf(ctx, element, width);
  if (!of)
    return std::nullopt;
  return ctx.array_sort(ctx.bv_sort(width), *of);
}

std::optional<Leaf> leafOf(z3::context &ctx, Type t, const ParamSymbols &names,
                           unsigned width) {
  std::optional<z3::sort> sort = sortOf(ctx, t, width);
  if (!sort || names.value.empty())
    return std::nullopt;
  Leaf leaf{ctx.constant(names.value.c_str(), *sort), std::nullopt,
            std::nullopt};
  z3::sort index = ctx.bv_sort(width);
  if (!names.length.empty())
    leaf.length = ctx.constant(names.length.c_str(), index);
  if (!names.lengths.empty())
    leaf.lengths =
        ctx.constant(names.lengths.c_str(), ctx.array_sort(index, index));
  return leaf;
}

struct Param {
  Type type;
  mlir::DictionaryAttr variants;
  llvm::SmallVector<Leaf> leaves;
};

// The parameters drawn as their types are, up to one whose value cannot be
// read from the query.
std::vector<Param> drawnParams(z3::context &ctx, mlir::func::FuncOp prop,
                               mlir::func::FuncOp draw,
                               const CallRequires &query,
                               unsigned long long drawn) {
  // Each parameter is shown by its name, in order, and then the result.
  llvm::SmallVector<contract::ShowOp> shows;
  draw.walk([&](contract::ShowOp s) { shows.push_back(s); });
  std::vector<Param> params;
  for (size_t i = 0; i < shows.size() && i < 64; ++i) {
    if (!(drawn >> i & 1))
      continue;
    Param p{shows[i].getType(), shows[i].getVariantsAttr(), {}};
    std::string name = shows[i].getLabel().str();
    llvm::SmallVector<Type> types;
    transforms::recordLeaves(p.type, types);
    for (mlir::BlockArgument arg : prop.getArguments()) {
      auto loc = mlir::dyn_cast<mlir::NameLoc>(arg.getLoc());
      llvm::StringRef rest = loc ? loc.getName().getValue() : "";
      if (!rest.consume_front(name) || !(rest.empty() || rest[0] == '.'))
        continue;
      std::optional<Leaf> leaf = leafOf(
          ctx, arg.getType(), query.params[arg.getArgNumber()], query.width);
      if (!leaf || p.leaves.size() == types.size() ||
          arg.getType() != types[p.leaves.size()])
        return params;
      p.leaves.push_back(std::move(*leaf));
    }
    if (p.leaves.size() != types.size())
      return params;
    params.push_back(std::move(p));
  }
  return params;
}

} // namespace

std::vector<std::vector<uint64_t>> rowSeeds(mlir::ModuleOp module,
                                            mlir::func::FuncOp prop,
                                            mlir::func::FuncOp draw,
                                            const SeedOptions &options) {
  std::vector<std::vector<uint64_t>> seeds;
  if (!options.drawn || !options.rows)
    return seeds;
  std::optional<CallRequires> query = callRequires(module, prop);
  if (!query)
    return seeds;
  z3::context ctx;
  try {
    std::vector<Param> params =
        drawnParams(ctx, prop, draw, *query, options.drawn);
    if (params.empty())
      return seeds;
    z3::solver solver(ctx);
    z3::params p(ctx);
    p.set("rlimit", kSeedRlimit / (2 * options.rows));
    // A quantifier's model is searched for round by round, and one that
    // takes many is seldom found.
    p.set("mbqi.max_iterations", 16u);
    solver.set(p);
    solver.from_string(query->script.c_str());
    auto atMost = [&](uint64_t size) {
      z3::expr all = ctx.bool_val(true);
      z3::expr most = ctx.bv_val(size, query->width);
      for (const Param &param : params)
        for (const Leaf &l : param.leaves)
          if (l.length)
            all = all && z3::ule(*l.length, most);
      return all;
    };
    solver.add(atMost(options.size));
    // Short buffers are soon solved, so long ones are only for a requires
    // that asks for them.
    solver.push();
    solver.add(atMost(kShort));
    if (solver.check() != z3::sat)
      solver.pop();
    Choices row(ctx, query->width);
    // Twice as many questions as rows, for the models that are asked again.
    for (unsigned k = 0; k < 2 * options.rows && seeds.size() < options.rows;
         ++k) {
      z3::params vary(ctx);
      vary.set("random_seed",
               static_cast<unsigned>(options.seed + k) & 0x7fffffffu);
      solver.set(vary);
      if (solver.check() != z3::sat)
        break;
      row.start(solver.get_model(), options.size);
      // The rest of a row past what is known here is drawn at random.
      for (const Param &param : params)
        if (!row.add(param.type, param.variants, param.leaves))
          break;
      solver.add(row.typed());
      if (row.outside() && k < options.rows)
        continue;
      if (!row.choices().empty() && row.choices().size() <= kSeedChoices &&
          !llvm::is_contained(seeds, row.choices()))
        seeds.push_back(row.choices());
      solver.add(row.differs());
    }
  } catch (const z3::exception &) {
    // The rows found before it are as good as any.
  }
  return seeds;
}

} // namespace pia::verify
