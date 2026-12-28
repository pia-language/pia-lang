// The value that memory of a type with a `where` starts with (#2262).
//
// A `cast` fills its view, since bytes need not be values of the new type.
// Zeros, each integer the nearest its range allows, are the first choice. A
// type may say more of its fields, `where lo < hi`, which zeros break, so this
// looks for the first combination of small fields that meets it. Nothing rests
// on the search being right: what it finds is a goal like any value's.
#include "irgen/Gen.h"

namespace pia::irgen {

namespace {

// How many combinations are tried, and how many values for each field.
constexpr unsigned kMaxTries = 20000;
constexpr unsigned kMaxChoices = 12;

// What the record that `f` reads was made with there, if it was made here.
Value fieldOf(FieldOp f) {
  Value from = f.getInput();
  if (auto outer = from.getDefiningOp<FieldOp>())
    from = fieldOf(outer);
  auto made = from ? from.getDefiningOp<RecordOp>() : RecordOp();
  if (!made)
    return Value();
  auto i = mlir::cast<RecordType>(made.getType()).fieldIndex(f.getField());
  return i ? made.getFields()[*i] : Value();
}

// Works out predicates over constants. Nothing for an operation it does not
// know, or whose result is outside its type.
class Evaluator {
public:
  llvm::DenseMap<Value, llvm::APInt> fields;

  void restart() { known_ = fields; }

  std::optional<bool> holds(Value v) {
    std::optional<llvm::APInt> r = value(v);
    if (!r)
      return std::nullopt;
    return !r->isZero();
  }

  std::optional<llvm::APInt> number(Value v) { return value(v); }

private:
  llvm::DenseMap<Value, llvm::APInt> known_;

  std::optional<llvm::APInt> value(Value v) {
    if (auto it = known_.find(v); it != known_.end())
      return it->second;
    mlir::Operation *op = v.getDefiningOp();
    std::optional<llvm::APInt> r = op ? compute(op) : std::nullopt;
    if (r)
      known_.insert({v, *r});
    return r;
  }

  static llvm::APInt truth(bool b) { return llvm::APInt(kWidth, b); }

  std::optional<llvm::APInt> compute(mlir::Operation *op) {
    if (auto c = mlir::dyn_cast<ConstantOp>(op))
      return c.getValue().sextOrTrunc(kWidth);
    if (auto c = mlir::dyn_cast<mlir::arith::ConstantOp>(op)) {
      auto b = mlir::dyn_cast<mlir::IntegerAttr>(c.getValue());
      if (!b || !b.getType().isInteger(1))
        return std::nullopt;
      return truth(!b.getValue().isZero());
    }
    if (auto f = mlir::dyn_cast<FieldOp>(op)) {
      Value from = fieldOf(f);
      return from ? value(from) : std::nullopt;
    }
    // An element of a fixed array, which starts with its default everywhere.
    if (auto load = mlir::dyn_cast<LoadOp>(op)) {
      auto f = load.getOperand(0).getDefiningOp<FieldOp>();
      Value array = f ? fieldOf(f) : Value();
      if (!array || !array.getDefiningOp())
        return std::nullopt;
      if (mlir::isa<RegionOp>(array.getDefiningOp()))
        return truth(false);
      auto data = array.getDefiningOp<ConstArrayOp>();
      if (!data || data.getValues().empty())
        return std::nullopt;
      auto first = mlir::dyn_cast<mlir::IntegerAttr>(data.getValues()[0]);
      return first ? std::optional(first.getValue().sextOrTrunc(kWidth))
                   : std::nullopt;
    }
    if (op->getNumOperands() != 2 && !mlir::isa<ConvertOp>(op))
      return std::nullopt;
    std::optional<llvm::APInt> a = value(op->getOperand(0));
    if (auto c = mlir::dyn_cast<ConvertOp>(op))
      return a ? inType(*a, c.getType()) : std::nullopt;
    std::optional<llvm::APInt> b = value(op->getOperand(1));
    // One side may decide it.
    if (mlir::isa<mlir::arith::AndIOp>(op)) {
      if ((a && a->isZero()) || (b && b->isZero()))
        return truth(false);
      return a && b ? std::optional(truth(true)) : std::nullopt;
    }
    if (mlir::isa<mlir::arith::OrIOp>(op)) {
      if ((a && !a->isZero()) || (b && !b->isZero()))
        return truth(true);
      return a && b ? std::optional(truth(false)) : std::nullopt;
    }
    if (!a || !b)
      return std::nullopt;
    if (mlir::isa<mlir::arith::XOrIOp>(op))
      return truth(*a != *b);
    if (auto c = mlir::dyn_cast<mlir::arith::CmpIOp>(op)) {
      if (c.getPredicate() == mlir::arith::CmpIPredicate::eq)
        return truth(*a == *b);
      if (c.getPredicate() == mlir::arith::CmpIPredicate::ne)
        return truth(*a != *b);
      return std::nullopt;
    }
    if (auto c = mlir::dyn_cast<CmpOp>(op)) {
      switch (c.getPredicate()) {
      case CmpPredicate::eq:
        return truth(*a == *b);
      case CmpPredicate::ne:
        return truth(*a != *b);
      case CmpPredicate::lt:
        return truth(a->slt(*b));
      case CmpPredicate::le:
        return truth(a->sle(*b));
      case CmpPredicate::gt:
        return truth(a->sgt(*b));
      case CmpPredicate::ge:
        return truth(a->sge(*b));
      }
      return std::nullopt;
    }
    bool over = false;
    llvm::APInt r;
    if (mlir::isa<AddOp>(op))
      r = a->sadd_ov(*b, over);
    else if (mlir::isa<SubOp>(op))
      r = a->ssub_ov(*b, over);
    else if (mlir::isa<MulOp>(op))
      r = a->smul_ov(*b, over);
    else if (mlir::isa<DivOp>(op) && !b->isZero())
      r = a->sdiv_ov(*b, over);
    else if (mlir::isa<RemOp>(op) && !b->isZero())
      r = a->srem(*b);
    else
      return std::nullopt;
    if (over)
      return std::nullopt;
    return inType(r, op->getResult(0).getType());
  }

  static std::optional<llvm::APInt> inType(const llvm::APInt &v, Type t) {
    auto it = mlir::dyn_cast<IntType>(t);
    if (it && !it.contains(v))
      return std::nullopt;
    return v;
  }
};

// Claims about the fields `read`, and the numbers they compare those with.
struct Group {
  llvm::SmallVector<Value> claims;
  llvm::SetVector<Value> read;
  llvm::SmallVector<llvm::APInt> numbers;
};

// What `claim` reads of `made`. A number is a side of a comparison as zeros
// have it, so `n < 0 - 5` gives -5.
Group readBy(Value claim, llvm::ArrayRef<Value> made, Evaluator &zeros) {
  Group g;
  llvm::SmallVector<Value> work{claim};
  llvm::DenseSet<Value> seen;
  while (!work.empty()) {
    Value x = work.pop_back_val();
    mlir::Operation *op = x.getDefiningOp();
    if (!seen.insert(x).second || !op)
      continue;
    if (llvm::is_contained(made, x))
      g.read.insert(x);
    else if (mlir::isa<ConstantOp>(op))
      g.numbers.push_back(*zeros.number(x));
    if (mlir::isa<CmpOp>(op))
      for (Value side : op->getOperands())
        if (std::optional<llvm::APInt> n = zeros.number(side))
          g.numbers.push_back(*n);
    if (auto f = mlir::dyn_cast<FieldOp>(op))
      if (Value from = fieldOf(f)) {
        work.push_back(from);
        continue;
      }
    work.append(op->operand_begin(), op->operand_end());
  }
  return g;
}

// The values to try for a field of type `t`, its zero first.
llvm::SmallVector<int64_t> choicesFor(Type t, int64_t zero,
                                      llvm::ArrayRef<llvm::APInt> numbers) {
  llvm::SmallVector<int64_t> can{zero};
  if (t.isInteger(1))
    can.push_back(1);
  auto it = mlir::dyn_cast<IntType>(t);
  if (!it)
    return can;
  auto add = [&](const llvm::APInt &n) {
    if (it.contains(n) && n.isSignedIntN(64) && can.size() < kMaxChoices &&
        !llvm::is_contained(can, n.getSExtValue()))
      can.push_back(n.getSExtValue());
  };
  add(llvm::APInt(kWidth, 1));
  add(llvm::APInt(kWidth, 2));
  for (const llvm::APInt &n : numbers) {
    add(n);
    add(n + 1);
    add(n - 1);
  }
  add(it.getHi().sextOrTrunc(kWidth));
  return can;
}

// Sets the leaves `vary` of `found` to the first of `choices` with which every
// one of `claims` holds.
bool firstMeeting(llvm::ArrayRef<Value> claims, llvm::ArrayRef<Value> made,
                  llvm::ArrayRef<unsigned> vary,
                  llvm::ArrayRef<llvm::SmallVector<int64_t>> choices,
                  Evaluator &eval, llvm::SmallVectorImpl<int64_t> &found) {
  llvm::SmallVector<unsigned> at(vary.size(), 0);
  for (unsigned tries = 0; tries < kMaxTries; ++tries) {
    for (unsigned j = 0; j < vary.size(); ++j) {
      found[vary[j]] = choices[j][at[j]];
      eval.fields.insert_or_assign(
          made[vary[j]],
          llvm::APInt(kWidth, static_cast<uint64_t>(found[vary[j]]),
                      /*isSigned=*/true));
    }
    eval.restart();
    if (llvm::all_of(claims, [&](Value c) { return eval.holds(c) == true; }))
      return true;
    // The next combination, the last field first.
    unsigned j = vary.size();
    while (j > 0 && ++at[j - 1] == choices[j - 1].size())
      at[--j] = 0;
    if (j == 0)
      return false;
  }
  return false;
}

} // namespace

// `t` made of `leaves`, in the order ScalarizeRecords gives them: an integer
// or a bool is the value there, and anything else its default.
Value Gen::fromLeaves(Location l, Type t, llvm::ArrayRef<int64_t> &leaves,
                      llvm::SmallVectorImpl<Value> *made) {
  if (auto rt = mlir::dyn_cast<RecordType>(t)) {
    llvm::SmallVector<Value> fields;
    for (Type ft : rt.getFieldTypes()) {
      Value f = fromLeaves(l, ft, leaves, made);
      if (!f)
        return Value();
      fields.push_back(f);
    }
    return create<RecordOp>(l, rt, fields).getResult();
  }
  if (leaves.empty())
    return Value();
  int64_t v = leaves.front();
  leaves = leaves.drop_front();
  Value out;
  if (mlir::isa<IntType>(t))
    out = create<ConstantOp>(
        l, t,
        b_.getIntegerAttr(b_.getIntegerType(kWidth),
                          llvm::APInt(kWidth, static_cast<uint64_t>(v),
                                      /*isSigned=*/true)));
  else if (isBool(t))
    out = boolConst(l, v != 0);
  else
    out = defaultValue(l, t);
  if (made)
    made->push_back(out);
  return out;
}

// The leaves of a value that memory of type `t` may start with: zeros, or
// where they break what `t` says of its fields, the first small values found
// that meet it. Zeros when none do, or when `t` has none: the goal then fails.
llvm::SmallVector<int64_t> Gen::startingLeaves(Location l, Type t) {
  llvm::SmallVector<Type> types;
  transforms::recordLeaves(t, types);
  llvm::SmallVector<int64_t> zeros;
  for (Type leaf : types) {
    auto it = mlir::dyn_cast<IntType>(leaf);
    zeros.push_back(it && !it.contains(llvm::APInt(kWidth, 0))
                        ? it.getLo().sextOrTrunc(kWidth).getSExtValue()
                        : 0);
  }
  // One with slices starts with them empty, as a slot whose element was moved
  // out: nobody counts on its `where` (slotHeld).
  if (!mlir::isa<RecordType>(t) || !holdsRefined(t) || viewsStorage(t))
    return zeros;

  // What `t` says of a value, in a block of its own that goes when this ends.
  Block scratch;
  OpBuilder::InsertionGuard guard(b_);
  b_.setInsertionPointToStart(&scratch);
  llvm::SmallVector<Value> made, facts;
  llvm::ArrayRef<int64_t> rest = zeros;
  Value v = fromLeaves(l, t, rest, &made);
  if (!v || made.size() != types.size() || !typeFacts(v, t, facts) ||
      facts.empty())
    return zeros;

  // Each claim with the fields it reads. Claims that share a field are met
  // together, and the others apart, so many fields stay cheap.
  Evaluator eval;
  eval.restart();
  std::vector<Group> groups;
  while (!facts.empty()) {
    Value claim = facts.pop_back_val();
    if (auto both = claim.getDefiningOp<mlir::arith::AndIOp>()) {
      facts.push_back(both.getLhs());
      facts.push_back(both.getRhs());
      continue;
    }
    Group g = readBy(claim, made, eval);
    g.claims.push_back(claim);
    llvm::erase_if(groups, [&](Group &other) {
      if (llvm::none_of(other.read,
                        [&](Value x) { return g.read.contains(x); }))
        return false;
      g.claims.append(other.claims);
      g.read.insert_range(other.read);
      g.numbers.append(other.numbers);
      return true;
    });
    groups.push_back(std::move(g));
  }

  llvm::SmallVector<int64_t> found = zeros;
  for (const Group &g : groups) {
    llvm::SmallVector<unsigned> vary;
    llvm::SmallVector<llvm::SmallVector<int64_t>> choices;
    for (unsigned i = 0; i < types.size(); ++i)
      if (g.read.contains(made[i])) {
        vary.push_back(i);
        choices.push_back(choicesFor(types[i], zeros[i], g.numbers));
      }
    if (!firstMeeting(g.claims, made, vary, choices, eval, found))
      return zeros;
  }
  return found;
}

} // namespace pia::irgen
