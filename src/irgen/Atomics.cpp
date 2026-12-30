// Gen's methods for atomics.
#include "irgen/Gen.h"

namespace pia::irgen {

bool Gen::isAtomicBuiltin(const std::string &name) {
  static const std::set<std::string> names = {
      "atomic_new", "atomic_load", "atomic_store", "atomic_swap", "atomic_cas",
      "atomic_add", "atomic_sub",  "atomic_and",   "atomic_or",   "atomic_xor",
      "atomic_min", "atomic_max",  "fence",
  };
  return names.count(name) != 0;
}

const char *Gen::orderName(MemoryOrder o) {
  switch (o) {
  case MemoryOrder::relaxed:
    return "relaxed";
  case MemoryOrder::acquire:
    return "acquire";
  case MemoryOrder::release:
    return "release";
  case MemoryOrder::acq_rel:
    return "acq_rel";
  case MemoryOrder::seq_cst:
    return "seq_cst";
  }
  return "?";
}

// "relaxed, acquire or seq_cst".
std::string Gen::orderList(llvm::ArrayRef<MemoryOrder> orders) {
  std::string out;
  for (size_t i = 0; i < orders.size(); ++i) {
    if (i)
      out += i + 1 == orders.size() ? " or " : ", ";
    out += orderName(orders[i]);
  }
  return out;
}

// The order written at `n`, which must be one of the five constants by
// name: an order is fixed when the program is compiled, so it can never
// be a run-time value that a compiler would have to treat as `seq_cst`.
// The name is read here alone, so it means the order even where a
// function of the same name exists (ADR 0052, section 2).
std::optional<MemoryOrder> Gen::orderOf(const Node &n, const std::string &op,
                                        llvm::ArrayRef<MemoryOrder> allowed,
                                        const char *which) {
  std::optional<MemoryOrder> o;
  if (n.kind == NodeKind::Name)
    o = symbolizeMemoryOrder(n.text);
  if (!o) {
    fail(n, cat("the ", std::string(which), "order of '", op,
                "' must be one of the constants ", orderList(allowed),
                ", written in place: an order is fixed when the program "
                "is compiled"));
    return std::nullopt;
  }
  if (!llvm::is_contained(allowed, *o)) {
    fail(n, cat("'", op, "' takes the ", std::string(which), "order ",
                orderList(allowed), ", not ", orderName(*o),
                " (ADR 0052, section 2)"));
    return std::nullopt;
  }
  return o;
}

// A cell of a range type narrower than its machine integer, such as
// `atomic int{0..64}`, is refined: the range is an invariant of the cell
// across every task, proved one store at a time (ADR 0052, section 3).
bool Gen::refinedCell(AtomicType cell) {
  auto t = mlir::dyn_cast<IntType>(cell.getElementType());
  if (!t)
    return false;
  unsigned w = t.getStorageWidth();
  llvm::APInt lo = t.getLo().sextOrTrunc(kWidth);
  llvm::APInt hi = t.getHi().sextOrTrunc(kWidth);
  if (lo.isZero() && hi == llvm::APInt::getMaxValue(w).zext(kWidth))
    return false;
  return !(lo == llvm::APInt::getSignedMinValue(w).sext(kWidth) &&
           hi == llvm::APInt::getSignedMaxValue(w).sext(kWidth));
}

// Whether `m` can be the measure of a loop or a recursion: one integer.
bool Gen::isMeasure(const TV &m, const Node &n) {
  if (mlir::isa<IntType, UnboundedIntType>(m.type))
    return true;
  fail(n, cat("'decreases' takes one integer, found ", typeName(m.type),
              "; two measures, one inside the other, are one number, as in "
              "'decreases outer * n + inner'"));
  return false;
}

// `n` where a cell is named and not read: `c.[i]` is a cell of the buffer
// `c`. Another task may name it too, so no loan or tile is asked of it.
R Gen::genPlace(const Node &n) {
  if (n.kind != NodeKind::Index || n.kids[1]->kind == NodeKind::Range)
    return genExpr(n, Type());
  R buf = genExpr(*n.kids[0], Type());
  if (!buf)
    return buf;
  unconsume(*n.kids[0]);
  auto cell = mlir::dyn_cast_or_null<AtomicType>(elementType(buf->type));
  if (!cell) {
    fail(n, cat("only a buffer of atomic cells, such as '[atomic u64]', has "
                "a cell to name here, found ",
                typeName(buf->type)));
    return std::nullopt;
  }
  std::optional<Value> at = genIndexValue(*n.kids[1]);
  if (!at)
    return std::nullopt;
  Location l = loc(n);
  Value len = create<LenOp>(l, b_.getIndexType(), buf->value);
  auto within = create<contract::AssertOp>(
      l, cmp(l, CmpPredicate::lt, create<FromIndexOp>(l, types_.usize(), *at),
             create<FromIndexOp>(l, types_.usize(), len)));
  within->setAttr("pia.claim",
                  b_.getStringAttr("the cell's index is within its buffer"));
  return TV{create<AtomicAtOp>(l, cell, buf->value, *at), cell};
}

// The type of the cells of `c`, and what the first one starts as.
std::optional<std::pair<AtomicType, int64_t>>
Gen::cellsStart(const sema::CellState &c) {
  auto cell = mlir::dyn_cast_or_null<AtomicType>(types_.resolve(*c.cell));
  if (!cell)
    return std::nullopt;
  auto held = mlir::dyn_cast<IntType>(cell.getElementType());
  auto wrong = [&](const Node &at, const std::string &what) {
    fail(at, cat(what, " does not fit in ", typeName(cell.getElementType())));
    return std::nullopt;
  };
  if (!c.first) {
    if (held && !held.contains(llvm::APInt(128, 0)))
      return wrong(*c.cell, "a table of cells starts as zeros, and 0");
    return std::make_pair(cell, int64_t(0));
  }
  const bool negative = c.first->kind == NodeKind::Neg;
  const Node &lit = negative ? *c.first->kids[0] : *c.first;
  if (lit.kind == NodeKind::BoolLit) {
    if (held)
      return wrong(*c.first, lit.text);
    return std::make_pair(cell, int64_t(lit.text == "true"));
  }
  auto v = sema::parseIntLiteral(lit.text);
  if (!v)
    return wrong(*c.first, lit.text);
  llvm::APInt x = negative ? -v->value : v->value;
  if (!held || !held.contains(x))
    return wrong(*c.first, llvm::toString(x, 10, true));
  return std::make_pair(cell, x.sextOrTrunc(64).getSExtValue());
}

// A state made of atomic cells, `hits` or `box.inbox t`: its global, as the
// one cell or as a slice of them.
R Gen::genCells(const Node &n) {
  const sema::CellState &c = options_.moduleState->cells.at(n.text);
  StaticInstance inst{n.text, {}};
  for (const syntax::NodePtr &a : n.kids) {
    syntax::NodePtr tn = typeNodeOf(*a);
    Type t = tn ? types_.resolve(*keep(std::move(tn))) : Type();
    if (!t)
      return fail(*a, cat("'", n.text, "' takes types, and this is not one"));
    noteApplied(t);
    inst.args.push_back(t);
  }
  auto start = cellsStart(c);
  if (!start)
    return std::nullopt;
  auto [cell, first] = *start;
  // A table for each instance is one for the program, whichever objects use
  // it; the others are this module's alone.
  std::string prefix = moduleName_;
  std::replace(prefix.begin(), prefix.end(), '.', '$');
  std::string symbol =
      inst.args.empty() ? cat("__pia_state_",
                              (prefix.empty() ? "" : cat(prefix, "$")), n.text)
                        : staticSymbol(c.module, staticKey(inst));
  Location l = loc(n);
  Type slice = SliceType::get(&ctx_, cell);
  Value cells =
      create<CellsOp>(l, slice, b_.getStringAttr(symbol),
                      b_.getI64IntegerAttr(static_cast<int64_t>(c.count)),
                      b_.getI64IntegerAttr(first));
  if (c.table)
    return TV{cells, slice};
  Value at = create<mlir::arith::ConstantIndexOp>(l, 0);
  return TV{create<AtomicAtOp>(l, cell, cells, at), cell};
}

// The cell an atomic op names. Naming it only borrows it.
std::optional<std::pair<Value, AtomicType>>
Gen::genCell(const Node &n, const std::string &op) {
  R c = genPlace(n);
  if (!c)
    return std::nullopt;
  unconsume(n);
  auto cell = mlir::dyn_cast<AtomicType>(c->type);
  if (!cell) {
    fail(n, cat("'", op, "' needs an atomic cell, found ", typeName(c->type)));
    return std::nullopt;
  }
  return std::make_pair(c->value, cell);
}

// A value to store in `cell`, or to combine with what it holds: it must
// be of the cell's type, so a refined cell's range is a goal here.
std::optional<Value> Gen::genCellValue(const Node &n, AtomicType cell) {
  Type elem = cell.getElementType();
  R v = genExpr(n, elem);
  if (!v)
    return std::nullopt;
  R cv = coerce(*v, elem, n);
  if (!cv)
    return std::nullopt;
  return cv->value;
}

// `atomic_new v`, `atomic_load o c`, `atomic_store o c v`, `atomic_swap o
// c v`, `atomic_cas ok fail c expected desired`, the read-modify-writes
// and `fence o` (ADR 0052, section 2). `mode` is the overflow mode stated
// on this very expression, as in `@wrap (atomic_add o c v)`.
R Gen::genAtomic(const Node &n, const std::string &name, Type expected,
                 std::optional<OverflowMode> mode) {
  if (contract_ || ghost_)
    return fail(n, cat("'", name,
                       "' is not allowed in a contract or ghost "
                       "code: what another task may write is not a value a "
                       "specification can name (ADR 0052, section 3)"));
  using O = MemoryOrder;
  const O all[] = {O::relaxed, O::acquire, O::release, O::acq_rel, O::seq_cst};
  size_t argc = n.kids.size() - 1;
  auto arity = [&](size_t k, const char *form) -> bool {
    if (argc == k)
      return true;
    fail(n, cat("'", name, "' takes ", k, " argument", (k == 1 ? "" : "s"),
                ", as in '", form, "'"));
    return false;
  };
  Location l = loc(n);
  if (name == "fence") {
    if (!arity(1, "fence seq_cst"))
      return std::nullopt;
    auto o = orderOf(*n.kids[1], name,
                     {O::acquire, O::release, O::acq_rel, O::seq_cst});
    if (!o)
      return std::nullopt;
    create<FenceOp>(l, *o);
    return unit();
  }
  if (name == "atomic_new") {
    if (!arity(1, "atomic_new 0"))
      return std::nullopt;
    auto want = mlir::dyn_cast_or_null<AtomicType>(expected);
    R v = genExpr(*n.kids[1], want ? want.getElementType() : Type());
    if (!v)
      return v;
    if (want) {
      v = coerce(*v, want.getElementType(), *n.kids[1]);
      if (!v)
        return v;
    }
    if (!mlir::isa<IntType>(v->type) && !isBool(v->type))
      return fail(*n.kids[1], cat("an atomic cell holds an integer or bool, "
                                  "not ",
                                  typeName(v->type)));
    auto cell = want ? want : AtomicType::get(&ctx_, v->type);
    return TV{create<AtomicNewOp>(l, cell, v->value).getResult(), cell};
  }
  if (name == "atomic_load") {
    if (!arity(2, "atomic_load acquire c"))
      return std::nullopt;
    auto o = orderOf(*n.kids[1], name, {O::relaxed, O::acquire, O::seq_cst});
    if (!o)
      return std::nullopt;
    auto c = genCell(*n.kids[2], name);
    if (!c)
      return std::nullopt;
    Type elem = c->second.getElementType();
    auto load = create<AtomicLoadOp>(l, elem, *o, c->first);
    // `@ordered` asks for what acquire and seq_cst already give.
    if (orderedNode_ == &n && *o == O::relaxed)
      load.setOrdered(true);
    return TV{load.getResult(), elem};
  }
  if (name == "atomic_store") {
    if (!arity(3, "atomic_store release c v"))
      return std::nullopt;
    auto o = orderOf(*n.kids[1], name, {O::relaxed, O::release, O::seq_cst});
    if (!o)
      return std::nullopt;
    auto c = genCell(*n.kids[2], name);
    if (!c)
      return std::nullopt;
    auto v = genCellValue(*n.kids[3], c->second);
    if (!v)
      return std::nullopt;
    create<AtomicStoreOp>(l, *o, *v, c->first);
    wroteCells(*n.kids[2], c->first);
    return unit();
  }
  if (name == "atomic_cas") {
    if (!arity(5, "atomic_cas acq_rel acquire c expected desired"))
      return std::nullopt;
    auto ok = orderOf(*n.kids[1], name, all, "success ");
    if (!ok)
      return std::nullopt;
    // The failure order only reads, and it may not be stronger than the
    // success order, so the cases C leaves undefined cannot be written.
    llvm::SmallVector<O> fails = {O::relaxed};
    if (*ok == O::acquire || *ok == O::acq_rel || *ok == O::seq_cst)
      fails.push_back(O::acquire);
    if (*ok == O::seq_cst)
      fails.push_back(O::seq_cst);
    auto bad = orderOf(*n.kids[2], name, fails, "failure ");
    if (!bad)
      return std::nullopt;
    auto c = genCell(*n.kids[3], name);
    if (!c)
      return std::nullopt;
    auto e = genCellValue(*n.kids[4], c->second);
    if (!e)
      return std::nullopt;
    auto d = genCellValue(*n.kids[5], c->second);
    if (!d)
      return std::nullopt;
    Type elem = c->second.getElementType();
    Value old = create<AtomicCasOp>(l, elem, *ok, *bad, c->first, *e, *d);
    wroteCells(*n.kids[3], c->first);
    return TV{old, elem};
  }
  return genAtomicRmw(n, name, mode);
}

R Gen::genAtomicRmw(const Node &n, const std::string &name,
                    std::optional<OverflowMode> mode) {
  static const std::map<std::string, RmwKind> kinds = {
      {"atomic_swap", RmwKind::swap}, {"atomic_add", RmwKind::add},
      {"atomic_sub", RmwKind::sub},   {"atomic_and", RmwKind::band},
      {"atomic_or", RmwKind::bor},    {"atomic_xor", RmwKind::bxor},
      {"atomic_min", RmwKind::min},   {"atomic_max", RmwKind::max},
  };
  RmwKind kind = kinds.at(name);
  if (n.kids.size() != 4)
    return fail(n, cat("'", name, "' takes 3 arguments, as in '", name,
                       " acq_rel c v'"));
  using O = MemoryOrder;
  auto o =
      orderOf(*n.kids[1], name,
              {O::relaxed, O::acquire, O::release, O::acq_rel, O::seq_cst});
  if (!o)
    return std::nullopt;
  auto c = genCell(*n.kids[2], name);
  if (!c)
    return std::nullopt;
  AtomicType cell = c->second;
  Type elem = cell.getElementType();
  bool refined = refinedCell(cell);
  bool arith = kind == RmwKind::add || kind == RmwKind::sub;
  bool bitwise =
      kind == RmwKind::band || kind == RmwKind::bor || kind == RmwKind::bxor;
  if (isBool(elem) && (arith || kind == RmwKind::min || kind == RmwKind::max))
    return fail(n, cat("'", name, "' needs a cell of an integer type, found ",
                       typeName(cell)));
  // Nothing is known of the result of a bitwise op on a value that any
  // task may have left there, so none can be proved to meet a range.
  if (refined && bitwise)
    return fail(n, cat("'", name, "' is not allowed on the refined cell ",
                       typeName(cell),
                       ", since its result cannot be "
                       "proved to stay in the range; use a compare-and-"
                       "swap loop that checks the new value (ADR 0052, "
                       "section 3)"));
  OverflowMode overflow = OverflowMode::proof;
  if (arith) {
    // An atomic add states its own overflow handling, never the
    // function's: nothing is assumed of what the hardware does.
    if (!mode)
      return fail(n, cat("'", name,
                         "' must state its overflow mode on the "
                         "expression itself, as in '@wrap (",
                         name,
                         " o c v)', or '@trap', '@saturate' or '@proof'; "
                         "an enclosing @overflow(...) does not apply "
                         "(ADR 0052, section 2)"));
    overflow = *mode;
    if (refined && overflow != OverflowMode::proof)
      return fail(n, cat("'", name, "' on the refined cell ", typeName(cell),
                         " must be '@proof', with a goal "
                         "that the result stays in the range for every "
                         "value the cell may hold (ADR 0052, section 3)"));
    if (!refined && overflow == OverflowMode::proof)
      return fail(n, cat("'@proof' on '", name,
                         "' needs a refined cell, "
                         "such as 'atomic int{0..64}': another task may "
                         "have left any value of ",
                         typeName(elem),
                         " in this one, so the result cannot be proved "
                         "to fit"));
  }
  auto v = genCellValue(*n.kids[3], cell);
  if (!v)
    return std::nullopt;
  Location l = loc(n);
  Value old = create<AtomicRmwOp>(l, elem, kind, *o, c->first, *v, overflow);
  wroteCells(*n.kids[2], c->first);
  // The goal of `@proof`: from any value the range allows, the result
  // stays in it. `old` is such a value, and nothing else is known of it.
  // The sum itself is only checked; codegen drops it.
  if (arith && overflow == OverflowMode::proof) {
    auto pm = OverflowModeAttr::get(&ctx_, OverflowMode::proof);
    if (kind == RmwKind::add)
      create<AddOp>(l, elem, old, *v, pm);
    else
      create<SubOp>(l, elem, old, *v, pm);
  }
  return TV{old, elem};
}

// `@wrap e`, `@trap e`, `@saturate e`, `@proof e`: `e` under that
// overflow mode (docs/design.md). The parser writes it `#overflow m e`.
// `@ordered (atomic_load relaxed c)`: the load is ordered before every
// later access of its thread (ADR 0052, notes from step 3). The parser
// writes it `#ordered e`, and it applies to an atomic load only.
R Gen::genOrderedExpr(const Node &n, Type expected) {
  const Node &inner = *n.kids[1];
  if (inner.kind != NodeKind::Apply || inner.kids.empty() ||
      inner.kids[0]->kind != NodeKind::Name ||
      inner.kids[0]->text != "atomic_load")
    return fail(n, "'@ordered' applies to an atomic load, as in "
                   "'@ordered (atomic_load relaxed c)'");
  const Node *saved = orderedNode_;
  orderedNode_ = &inner;
  R r = genExpr(inner, expected);
  orderedNode_ = saved;
  return r;
}

} // namespace pia::irgen
