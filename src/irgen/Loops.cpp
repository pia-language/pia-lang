// Gen's methods for if, for, ranges and pipelines.
#include "irgen/Gen.h"
#include "irgen/Suspends.h"

namespace pia::irgen {

R Gen::genIf(const Node &n, Type expected) {
  Location l = loc(n);
  R c = genExpr(*n.kids[0], boolType());
  if (!c)
    return c;
  if (!isBool(c->type))
    return fail(*n.kids[0], cat("an 'if' condition must be a bool, found ",
                                typeName(c->type)));
  const Node &thenNode = *n.kids[1];
  const Node *elseNode = n.kids.size() > 2 && n.kids[2]->kind != NodeKind::None
                             ? n.kids[2].get()
                             : nullptr;
  std::vector<BindingPtr> vars = carried({&thenNode, elseNode});
  llvm::SmallVector<Value> before = values(vars);

  auto thenBlock = std::make_unique<Block>();
  auto elseBlock = std::make_unique<Block>();
  TV tv, ev = unit();
  llvm::SmallVector<Value> thenVars, elseVars;
  {
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToEnd(thenBlock.get());
    std::map<BindingPtr, Move> movedBefore = moved_;
    pushScope();
    R t = [&] {
      Addresses here(addresses_, addresses_);
      DebugRegion region(debugRegion_, &thenNode);
      return genExpr(thenNode, expected);
    }();
    popScope();
    if (!t)
      return t;
    tv = *t;
    thenVars = values(vars);
    restoreValues(vars, before);
    std::map<BindingPtr, Move> movedThen = std::move(moved_);
    moved_ = std::move(movedBefore);
    if (elseNode) {
      b_.setInsertionPointToEnd(elseBlock.get());
      pushScope();
      Addresses here(addresses_, addresses_);
      DebugRegion region(debugRegion_, elseNode);
      R e = genExpr(*elseNode, expected ? expected : tv.type);
      popScope();
      if (!e)
        return e;
      ev = *e;
    }
    elseVars = values(vars);
    restoreValues(vars, before);
    mergeMoves(movedThen);
  }

  Type rt;
  if (!elseNode) {
    if (!isUnit(tv.type))
      return fail(thenNode, cat("an 'if' without 'else' must have type unit, "
                                "found ",
                                typeName(tv.type)));
    rt = unitType();
  } else if (tv.type == ev.type) {
    rt = tv.type;
  } else if (mlir::isa<IntType>(tv.type) && mlir::isa<IntType>(ev.type)) {
    rt = join(mlir::cast<IntType>(tv.type), mlir::cast<IntType>(ev.type));
  } else if (!frames_.empty() && frames_.back().function == kMainResult &&
             n.kids[0]->kind == NodeKind::Apply &&
             n.kids[0]->kids[0]->text == "#is" && isUnit(tv.type)) {
    // The `if` of a `?` in a `main` with no type (genTry).
    const sema::Instance *made = types_.instanceOf(ev.type);
    return fail(n, cat("'main' passes on errors with '?', so it returns ",
                       typeName(ev.type),
                       ", and here it ends with unit; "
                       "write its type, ': result unit ",
                       made ? typeName(made->args[1]) : "e",
                       "', and end it with 'Ok'"));
  } else {
    return fail(n, cat("the branches of 'if' have different types: ",
                       typeName(tv.type), " and ", typeName(ev.type)));
  }

  auto finish = [&](Block *block, TV v, const Node &at,
                    llvm::SmallVector<Value> &vs) -> bool {
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToEnd(block);
    llvm::SmallVector<Value> yields;
    if (!isUnit(rt)) {
      R cv = coerce(v, rt, at);
      if (!cv)
        return false;
      yields.push_back(cv->value);
    }
    yields.append(vs.begin(), vs.end());
    create<mlir::scf::YieldOp>(l, yields);
    return true;
  };
  if (!finish(thenBlock.get(), tv, thenNode, thenVars))
    return std::nullopt;
  if (!finish(elseBlock.get(), ev, elseNode ? *elseNode : n, elseVars))
    return std::nullopt;

  llvm::SmallVector<Type> types;
  if (!isUnit(rt))
    types.push_back(rt);
  for (const BindingPtr &b : vars)
    types.push_back(b->type);
  auto ifOp =
      makeIf(l, types, c->value, std::move(thenBlock), std::move(elseBlock));
  size_t first = isUnit(rt) ? 0 : 1;
  setValues(vars, ifOp.getResults().drop_front(first));
  debugMerged(vars, ifOp, elseNode ? *elseNode : thenNode);
  if (isUnit(rt))
    return unit();
  return TV{ifOp.getResult(0), rt};
}

// The bounds of `lo..hi`, joined to one range type. Two literals count
// as usize, the type loops and quantifiers most often range over, unless
// one is below zero: `-2 .. 3` ranges over int{-2..3} (#2565).
std::optional<std::pair<TV, TV>> Gen::genRange(const Node &range) {
  const Node &lo = *range.kids[0], &hi = *range.kids[1];
  std::optional<llvm::APInt> loInt = unsuffixedInt(lo);
  std::optional<llvm::APInt> hiInt = unsuffixedInt(hi);
  const bool below =
      (loInt && loInt->isNegative()) || (hiInt && hiInt->isNegative());
  Type expected;
  if (loInt && hiInt && below)
    expected = join(IntType::get(&ctx_, *loInt, *loInt),
                    IntType::get(&ctx_, *hiInt, *hiInt));
  else if (isLiteral(lo) && isLiteral(hi))
    expected = types_.usize();
  std::optional<std::pair<TV, TV>> ops;
  // An integer literal beside a bound of range type joins it rather than
  // taking its type, so `0 .. n` with `n : int{1..31}` ranges over
  // int{0..31} (#491). So does one below zero beside a literal with a
  // suffix, as in `-2 .. 3i32`.
  if (loInt && !hiInt && (below || !isLiteral(hi)))
    ops = genLiteralBound(lo, *loInt, hi, true);
  else if (hiInt && !loInt && (below || !isLiteral(lo)))
    ops = genLiteralBound(hi, *hiInt, lo, false);
  else
    ops = genOperands(lo, hi, expected);
  if (!ops)
    return std::nullopt;
  auto at = mlir::dyn_cast<IntType>(ops->first.type);
  auto ct = mlir::dyn_cast<IntType>(ops->second.type);
  if (!at || !ct) {
    fail(range,
         cat("a range needs integer bounds, found ", typeName(ops->first.type),
             " and ", typeName(ops->second.type)));
    return std::nullopt;
  }
  IntType j = join(at, ct);
  R a = coerce(ops->first, j, lo);
  R c = coerce(ops->second, j, hi);
  if (!a || !c)
    return std::nullopt;
  return std::make_pair(*a, *c);
}

// The value of `n` if it is a literal, as unsuffixedInt, or the bound of
// a type, `max u8`.
std::optional<llvm::APInt> Gen::literalValue(const Node &n) {
  if (n.kind == NodeKind::Apply && n.kids.size() == 2 &&
      boundName(*n.kids[0]) &&
      (n.kids[0]->text == "min" || n.kids[0]->text == "max"))
    if (auto t = mlir::dyn_cast_or_null<IntType>(boundOperandType(*n.kids[1])))
      return widen(n.kids[0]->text == "min" ? t.getLo() : t.getHi());
  return unsuffixedInt(n);
}

// The value of `n` if it is an integer literal with no suffix, such as
// `0` or `-1`.
std::optional<llvm::APInt> Gen::unsuffixedInt(const Node &n) {
  bool neg = n.kind == NodeKind::Neg && n.kids.size() == 1;
  const Node &k = neg ? *n.kids[0] : n;
  if (k.kind != NodeKind::IntLit)
    return std::nullopt;
  std::optional<sema::IntLiteral> lit = sema::parseIntLiteral(k.text);
  if (!lit || !lit->suffix.empty())
    return std::nullopt;
  llvm::APInt v = widen(lit->value);
  return neg ? -v : v;
}

// A range's bounds where `lit`, of value `v`, is a literal and `other`
// is not: other is lowered first, and the literal takes other's type
// widened to hold v, so neither bound has to fit the other's range.
// `litFirst` says which side the literal is on.
std::optional<std::pair<TV, TV>> Gen::genLiteralBound(const Node &lit,
                                                      const llvm::APInt &v,
                                                      const Node &other,
                                                      bool litFirst) {
  R o = genExpr(other, Type());
  if (!o)
    return std::nullopt;
  o = throughRef(other, *o);
  if (!o)
    return std::nullopt;
  Type want = o->type;
  if (auto ot = mlir::dyn_cast<IntType>(o->type))
    want = join(ot, IntType::get(&ctx_, v, v));
  R l = genExpr(lit, want);
  if (!l)
    return std::nullopt;
  return litFirst ? std::make_pair(*l, *o) : std::make_pair(*o, *l);
}

bool Gen::genLoopAnnots(const Node &annots) {
  for (const syntax::NodePtr &a : annots.kids) {
    if (a->kind == NodeKind::Invariant) {
      bool savedOk = spentOk_;
      spentOk_ = true;
      R p = genPredicate(*a->kids[0]);
      spentOk_ = savedOk;
      if (!p)
        return false;
      create<contract::InvariantOp>(loc(*a), p->value);
    } else if (a->kind == NodeKind::Decreases) {
      R m = genContractExpr(*a->kids[0], Type());
      if (!m || !isMeasure(*m, *a->kids[0]))
        return false;
      create<contract::DecreasesOp>(loc(*a), m->value);
    }
  }
  return true;
}

// `for e in m do body done`, or `for e in all m`, over a container that
// is Iterable (ADR 0105, section 2): the module that defines m's type
// gives a cursor's `begin m`, `more m c`, `item m c`, `advance m c` and
// `left m c`, and the spec `cursor m c` its invariant. The walk is a
// `while` over a hidden cursor:
//
//   let #walkN : mutable = begin m in
//   while more m #walkN
//     invariant cursor m #walkN && <the loop's own invariants>
//     decreases left m #walkN
//   do (let e = item m #walkN in body); #walkN <- advance m #walkN done
// The number of the set operation `a & b`, `a - b`, `a | b` or `a ^ b`
// that `n` is, 0 to 3, or -1: the prelude spells them `band`, `sub`,
// `bor` and `bxor` (ADR 0008), and a container's walk and `extend` take
// the number (ADR 0105, section 4).
int Gen::setOpOf(const Node &n) {
  if (n.kind != NodeKind::Apply || n.kids.size() != 3 ||
      n.kids[0]->kind != NodeKind::Name || n.kids[0]->flags != "prelude")
    return -1;
  static const std::pair<const char *, int> ops[] = {
      {"band", 0}, {"sub", 1}, {"bor", 2}, {"bxor", 3}};
  for (auto [text, code] : ops)
    if (n.kids[0]->text == text)
      return code;
  return -1;
}

// A function that takes a key range view, `m.[lo .. hi]`, apart into
// its map and bounds: `splice` and `move` (`~>`), qualified or not.
bool Gen::isRangeMove(llvm::StringRef f) {
  return f == "splice" || f == "move" || f.ends_with(".splice") ||
         f.ends_with(".move");
}

const char *Gen::stageName(StageKind k) {
  switch (k) {
  case StageKind::Filter:
    return "filter";
  case StageKind::Map:
    return "map";
  case StageKind::Take:
    return "take";
  case StageKind::Drop:
    return "drop";
  case StageKind::TakeWhile:
    return "take_while";
  case StageKind::Enumerate:
    return "enumerate";
  case StageKind::Zip:
    return "zip";
  case StageKind::Count:
    return "#count";
  }
  return "";
}

std::optional<Gen::Stage> Gen::stageOf(const Node &n, const Node *&next) {
  if (n.kind != NodeKind::Apply)
    return std::nullopt;
  // `filter p v`, or `(filter p) v` as the prelude's `$b $a` may build;
  // `enumerate v` takes no argument.
  const Node *head = nullptr, *fn = nullptr;
  if (n.kids.size() == 3) {
    head = n.kids[0].get();
    fn = n.kids[1].get();
    next = n.kids[2].get();
  } else if (n.kids.size() == 2 && n.kids[0]->kind == NodeKind::Apply &&
             n.kids[0]->kids.size() == 2) {
    head = n.kids[0]->kids[0].get();
    fn = n.kids[0]->kids[1].get();
    next = n.kids[1].get();
  } else if (n.kids.size() == 2 && n.kids[0]->kind == NodeKind::Name) {
    head = n.kids[0].get();
    next = n.kids[1].get();
  } else {
    return std::nullopt;
  }
  if (head->kind != NodeKind::Name || !head->flags.empty())
    return std::nullopt;
  llvm::StringRef f = head->text;
  f.consume_front("Pia.Range.");
  if (!fn)
    return f == "enumerate"
               ? std::optional<Stage>(Stage{StageKind::Enumerate, nullptr})
               : std::nullopt;
  static const std::pair<const char *, StageKind> kinds[] = {
      {"filter", StageKind::Filter},
      {"map", StageKind::Map},
      {"take", StageKind::Take},
      {"drop", StageKind::Drop},
      {"take_while", StageKind::TakeWhile},
      {"zip", StageKind::Zip},
      {"#enumerate", StageKind::Enumerate},
      {"#count", StageKind::Count}};
  for (auto [name, kind] : kinds)
    if (f == name && (name[0] != '#' || head->text == name))
      return Stage{kind, fn};
  return std::nullopt;
}

// `f x` as syntax: a lambda `let (y) => e` is applied by binding y to x
// in e, so the stage inlines into the walk; any other function is
// called.
syntax::NodePtr Gen::applyStage(const Node &f, const std::string &x,
                                syntax::SourceLoc at) {
  if (f.kind == NodeKind::Lambda && !f.kids.empty()) {
    const Node *param = nullptr, *ret = nullptr;
    size_t params = 0;
    for (const syntax::NodePtr &k : f.kids) {
      if (k->kind == NodeKind::LParam) {
        param = k.get();
        ++params;
      } else if (k->kind == NodeKind::RetAnnot) {
        ret = k.get();
      } else if (k->kind == NodeKind::Contracts &&
                 k.get() != f.kids.back().get()) {
        // Inlined, a lambda's requires and ensures would be checked by
        // nothing: name a function with them instead.
        return nullptr;
      }
    }
    if (params == 1 && param->kids.size() == 2 &&
        param->kids[0]->kind == NodeKind::PVar) {
      // `let y : t = x in body`, and `let #r : u = body in #r` for a
      // result type, so the stage's value has the type it says.
      auto bindAs = [&](const std::string &v, const Node &type,
                        syntax::NodePtr value, syntax::NodePtr in) {
        syntax::NodePtr let = syntax::makeNode(NodeKind::LetIn, at, v);
        madeLets_.insert(let.get());
        let->add(syntax::makeNode(NodeKind::Params, at));
        if (type.kind == NodeKind::Annot) {
          syntax::NodePtr r = syntax::makeNode(NodeKind::RetAnnot, at);
          r->add(syntax::clone(type));
          r->add(syntax::makeNode(NodeKind::Attrs, at));
          let->add(std::move(r));
        } else {
          let->add(syntax::clone(type));
        }
        let->add(syntax::makeNode(NodeKind::Contracts, at));
        let->add(std::move(value));
        let->add(std::move(in));
        return let;
      };
      syntax::NodePtr bodyExpr = syntax::clone(*f.kids.back());
      if (ret) {
        std::string r = cat(x, "r");
        bodyExpr = bindAs(r, *ret, std::move(bodyExpr),
                          syntax::makeNode(NodeKind::Name, at, r));
      }
      return bindAs(param->kids[0]->text, *param->kids[1],
                    syntax::makeNode(NodeKind::Name, at, x),
                    std::move(bodyExpr));
    }
  }
  syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, at);
  c->add(syntax::clone(f));
  c->add(syntax::makeNode(NodeKind::Name, at, x));
  return c;
}

// The field of a stage's view that holds its argument, or null.
const char *Gen::viewArgField(StageKind k) {
  switch (k) {
  case StageKind::Filter:
  case StageKind::TakeWhile:
    return "pred";
  case StageKind::Map:
    return "func";
  case StageKind::Take:
  case StageKind::Drop:
    return "n";
  case StageKind::Enumerate:
    return "i";
  default:
    return nullptr;
  }
}

// Whether the stage's argument is a closure the walk calls.
bool Gen::callsArg(StageKind k) {
  return k == StageKind::Filter || k == StageKind::Map ||
         k == StageKind::TakeWhile;
}

int Gen::viewKind(Type t) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt)
    return -1;
  const sema::Instance *in = types_.instanceOf(rt);
  if (!in)
    return -1;
  for (int k = 0; k < int(std::size(kViewTypes)); ++k)
    if (in->generic == kViewTypes[k])
      return k;
  return -1;
}

// Whether `t` is a generator's frame, f'gen: a view of what is left of
// the sequence, walked by the functions piac declared over it.
bool Gen::isFrame(Type t) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt)
    return false;
  // `f'gen`, or `f'gen<u32>` of a generic one.
  llvm::StringRef f = rt.getName().split('<').first;
  return f.consume_back("'gen") && !overloadSet(cat(f.str(), "'next")).empty();
}

// The frame of a function run as a task, which runs only when resumed.
bool Gen::isTaskFrame(Type t) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  return rt && rt.getName().ends_with("'frame");
}

// Whether `s` returns a frame. A generic generator has no result type
// until it is instantiated.
bool Gen::makesFrame(const sema::FuncSig &s) {
  return isFrame(s.result) ||
         (s.item && llvm::StringRef(s.item->flags).contains("generator_start"));
}

// Whether the pipeline `v` walks a generator: its stages, and a view
// value's layers, end at a frame, or at a call that returns one.
bool Gen::overFrame(const Node &v) {
  const Node *src = &v;
  for (const Node *next = nullptr; stageOf(*src, next);)
    src = next;
  if (src->kind == NodeKind::Apply)
    return returnsFrame(*src);
  Type t = placeType(*src);
  while (viewKind(t) > 0)
    t = types_.instanceOf(mlir::cast<RecordType>(t))->args[0];
  return isFrame(t);
}

// The parameter and result types of the walk function `what` of `rt`'s
// module that takes `arity` arguments with rt first, instantiated at
// rt's type arguments: `begin m lo hi` gives the key type, `item m lo
// hi c` the element type. Empty when there is none.
std::vector<Type> Gen::walkTypes(RecordType rt, const char *what,
                                 size_t arity) {
  std::string from = moduleOf(rt);
  std::string f = from.empty() ? what : cat(from, ".", what);
  for (sema::FuncSig *s : overloadSet(f)) {
    if (!s->isGeneric()) {
      if (s->params.size() != arity || s->params[0].type != rt || !s->result)
        continue;
      std::vector<Type> out;
      out.reserve(s->params.size() + 1);
      for (const sema::Param &q : s->params)
        out.push_back(q.type);
      out.push_back(s->result);
      return out;
    }
    if (!s->item || s->item->kids.size() < 2 ||
        s->item->kids[0]->kind != NodeKind::Params)
      continue;
    std::vector<const Node *> vps;
    for (const syntax::NodePtr &q : s->item->kids[0]->kids)
      if (q->kind == NodeKind::Param && !sema::isTypeParam(*q) &&
          !llvm::is_contained(s->typeParams, q->text) && !q->kids.empty() &&
          q->kids[0]->kind == NodeKind::Annot)
        vps.push_back(q.get());
    const Node &ret = *s->item->kids[1];
    if (vps.size() != arity || ret.kind != NodeKind::RetAnnot ||
        ret.kids.empty())
      continue;
    std::map<std::string, Type> bound;
    if (!types_.unify(*vps[0]->kids[0], rt, s->typeParams, bound))
      continue;
    std::vector<Type> out;
    out.reserve(vps.size() + 1);
    size_t errors = diags_.count();
    for (const Node *q : vps)
      out.push_back(resolveUnder(*q->kids[0], bound));
    out.push_back(resolveUnder(*ret.kids[0], bound));
    diags_.truncate(errors);
    if (llvm::all_of(out, [](Type t) { return bool(t); }))
      return out;
  }
  return {};
}

// The container `m.[lo .. hi]` walks, when n is a closed key range of a
// named record whose module defines a key range walk.
RecordType Gen::rangeViewSource(const Node &n) {
  if (n.kind != NodeKind::Index || n.kids.size() != 2 ||
      n.kids[1]->kind != NodeKind::Range || n.kids[0]->kind != NodeKind::Name ||
      !n.kids[0]->flags.empty())
    return RecordType();
  const Node &range = *n.kids[1];
  if (range.kids.size() != 2 || range.kids[0]->kind == NodeKind::None ||
      range.kids[1]->kind == NodeKind::None)
    return RecordType();
  BindingPtr b = lookup(n.kids[0]->text);
  auto rt = b ? mlir::dyn_cast<RecordType>(b->type) : RecordType();
  if (!rt || isRefType(rt) || types_.isVariant(rt))
    return RecordType();
  std::string from = moduleOf(rt);
  if (overloadSet(from.empty() ? "begin" : cat(from, ".begin")).empty())
    return RecordType();
  return rt;
}

// Whether `n`, generated as a value, is a view that escapes: a key
// range of a walkable container, or stages over one or over a view.
bool Gen::escapingView(const Node &n) {
  const Node *v = &n;
  size_t stages = 0;
  for (;;) {
    const Node *next = nullptr;
    if (!stageOf(*v, next))
      break;
    v = next;
    ++stages;
  }
  if (rangeViewSource(*v))
    return true;
  if (stages > 0 && overFrame(*v))
    return true;
  if (stages == 0 || v->kind != NodeKind::Name || !v->flags.empty())
    return false;
  BindingPtr b = lookup(v->text);
  return b && viewKind(b->type) >= 0;
}

// The type of the entries a view gives.
Type Gen::viewElement(Type t) {
  auto rt = mlir::cast<RecordType>(t);
  if (isFrame(t))
    return rt.getFieldTypes()[*rt.fieldIndex("gen'item")];
  const sema::Instance *in = types_.instanceOf(rt);
  switch (viewKind(t)) {
  case 0: {
    auto c = mlir::dyn_cast<RecordType>(in->args[0]);
    if (!c)
      return Type();
    std::vector<Type> ts = walkTypes(c, "item", 4);
    return ts.empty() ? Type() : ts.back();
  }
  case 2:
    if (const sema::FuncSig *ap = applyFor(in->args[1], 1))
      return ap->result;
    return Type();
  case 6: {
    Type e = viewElement(in->args[0]);
    return e ? indexed(e, syntax::SourceLoc()) : Type();
  }
  case 7: {
    Type e = viewElement(in->args[0]), f = viewElement(in->args[1]);
    return e && f
               ? types_.instantiate("__pia_tuple2", {e, f}, syntax::SourceLoc())
               : Type();
  }
  case -1:
    return Type();
  default:
    return viewElement(in->args[0]);
  }
}

// An escaping view as a value: the record of each layer, lent from the
// container and from what each stage's closure borrows.
R Gen::genView(const Node &n) {
  syntax::SourceLoc at = n.loc;
  if (RecordType c = rangeViewSource(n)) {
    if (!types_.generic("Pia.Range.range_view"))
      return fail(n, "a key range used as a value, rather than walked "
                     "where it is written, is a Pia.Range.range_view: "
                     "import Pia.Range.Views (ADR 0105, section 5)");
    std::vector<Type> begin = walkTypes(c, "begin", 3);
    if (begin.empty() || begin[1] != begin[2])
      return fail(n, cat(typeName(c), " cannot be viewed by key range: its "
                                      "module defines no 'begin m lo hi' "
                                      "with both bounds of one type"));
    Type vt = types_.instantiate("Pia.Range.range_view", {c, begin[1]}, at);
    if (!vt)
      return std::nullopt;
    const Node &range = *n.kids[1];
    syntax::NodePtr lit = syntax::makeNode(NodeKind::RecordLit, at);
    const std::pair<const char *, const Node *> fields[] = {
        {"src", n.kids[0].get()},
        {"lo", range.kids[0].get()},
        {"hi", range.kids[1].get()}};
    for (auto [name, value] : fields) {
      syntax::NodePtr f = syntax::makeNode(NodeKind::FieldInit, at, name);
      f->add(syntax::clone(*value));
      lit->add(std::move(f));
    }
    const Node &l = *keep(std::move(lit));
    R r = genExpr(l, vt);
    if (r)
      passLenders(n, l);
    return r;
  }
  const Node *next = nullptr;
  std::optional<Stage> st = stageOf(n, next);
  if (!st)
    return fail(n, "not a view");
  R inner = genExpr(*next, Type());
  if (!inner)
    return inner;
  Type elem = viewElement(inner->type);
  if (!elem)
    return fail(*next, cat("cannot tell the type of the entries of ",
                           typeName(inner->type)));
  std::string generic =
      cat(std::string("Pia.Range."), stageName(st->kind), "_view");
  if (!types_.generic(generic))
    return fail(n, "a pipeline used as a value is a Pia.Range view: "
                   "import Pia.Range.Views (ADR 0105, section 5)");
  // `zip w` holds w, a view too.
  if (st->kind == StageKind::Zip) {
    R other = genExpr(*st->fn, Type());
    if (!other)
      return other;
    if (viewKind(other->type) < 0 && !isFrame(other->type))
      return fail(*st->fn, cat("'zip' pairs a view with another view, such as "
                               "'b.[lo .. hi]', and this is ",
                               typeName(other->type)));
    Type vt = types_.instantiate(generic, {inner->type, other->type}, at);
    if (!vt)
      return std::nullopt;
    Value v = create<RecordOp>(loc(n), mlir::cast<RecordType>(vt),
                               mlir::ValueRange{inner->value, other->value});
    Lenders l = lendersOf(*next);
    addLenders(l, lendersOf(*st->fn));
    if (!l.empty())
      lent_[&n] = std::move(l);
    return TV{v, vt};
  }
  // `take n` and `drop n` hold their count, `enumerate` nothing.
  if (!callsArg(st->kind)) {
    llvm::SmallVector<Value> fields{inner->value};
    Lenders l = lendersOf(*next);
    // An enumerate made here starts at position 0.
    syntax::NodePtr zero;
    const Node *arg = st->fn;
    if (!arg && st->kind == StageKind::Enumerate) {
      zero = syntax::makeNode(NodeKind::IntLit, at, "0");
      arg = zero.get();
    }
    if (arg) {
      R count = genExpr(*arg, types_.usize());
      if (count)
        count = coerce(*count, types_.usize(), *arg);
      if (!count)
        return count;
      fields.push_back(count->value);
    }
    Type vt = types_.instantiate(generic, {inner->type}, at);
    if (!vt)
      return std::nullopt;
    Value v = create<RecordOp>(loc(n), mlir::cast<RecordType>(vt), fields);
    if (!l.empty())
      lent_[&n] = std::move(l);
    return TV{v, vt};
  }
  // The stage's function as a closure value. A lambda's untyped
  // parameter takes the entries' type; a named function is wrapped in
  // a lambda that calls it.
  const Node *fn = st->fn;
  BindingPtr local = fn->kind == NodeKind::Name && fn->flags.empty()
                         ? lookup(fn->text)
                         : nullptr;
  if (fn->kind == NodeKind::Lambda) {
    syntax::NodePtr lam = syntax::clone(*fn);
    for (syntax::NodePtr &k : lam->kids)
      if (k->kind == NodeKind::LParam && k->kids.size() == 2 &&
          k->kids[1]->kind == NodeKind::None)
        k->kids[1] = annotOf(
            *syntax::makeNode(NodeKind::TypeName, at,
                              typeAlias(elem, cat("view@", placeOf(*fn)))),
            at);
    fn = keep(std::move(lam));
  } else if (!local) {
    std::string x = cat("#viewx", walkCount_++);
    syntax::NodePtr lam = syntax::makeNode(NodeKind::Lambda, at);
    syntax::NodePtr param = syntax::makeNode(NodeKind::LParam, at);
    param->add(syntax::makeNode(NodeKind::PVar, at, x));
    param->add(
        annotOf(*syntax::makeNode(NodeKind::TypeName, at,
                                  typeAlias(elem, cat("view@", placeOf(*fn)))),
                at));
    lam->add(std::move(param));
    syntax::NodePtr call = syntax::makeNode(NodeKind::Apply, at);
    call->add(syntax::clone(*fn));
    call->add(syntax::makeNode(NodeKind::Name, at, x));
    lam->add(std::move(call));
    fn = keep(std::move(lam));
  }
  R f = genExpr(*fn, Type());
  if (!f)
    return f;
  const sema::FuncSig *ap = applyFor(f->type, 1);
  if (!ap)
    return fail(*st->fn, cat("a stage of a view is a function of one entry, "
                             "and this is ",
                             typeName(f->type)));
  if (ap->params[1].type != elem)
    return fail(*st->fn, cat("this stage takes ", typeName(ap->params[1].type),
                             ", but the view gives ", typeName(elem)));
  if (st->kind != StageKind::Map && !isBool(ap->result))
    return fail(*st->fn,
                cat(std::string("a "), stageName(st->kind),
                    "'s function gives a bool, not ", typeName(ap->result)));
  Type vt = types_.instantiate(generic, {inner->type, f->type}, at);
  if (!vt)
    return std::nullopt;
  Value v = create<RecordOp>(loc(n), mlir::cast<RecordType>(vt),
                             mlir::ValueRange{inner->value, f->value});
  Lenders l = lendersOf(*next);
  addLenders(l, lendersOf(*fn));
  if (!l.empty())
    lent_[&n] = std::move(l);
  return TV{v, vt};
}

Gen::Expanded Gen::expandView(const Node &v, Type t, syntax::SourceLoc at) {
  Expanded e;
  std::string base = cat("#view", walkCount_++);
  syntax::NodePtr path = syntax::clone(v);
  auto field = [&](const syntax::NodePtr &of, const char *name) {
    syntax::NodePtr f = syntax::makeNode(NodeKind::Field, at, name);
    f->add(syntax::clone(*of));
    return f;
  };
  std::vector<std::pair<StageKind, std::string>> layers;
  for (int kind = viewKind(t); kind > 0; kind = viewKind(t)) {
    StageKind k = stageOfView(kind);
    std::string f;
    if (const char *arg = viewArgField(k)) {
      f = cat(base, "f", layers.size());
      e.lets.emplace_back(f, field(path, arg));
    }
    layers.emplace_back(k, f);
    path = field(path, "inner");
    t = types_.instanceOf(t)->args[0];
  }
  if (isFrame(t)) {
    e.lets.emplace_back(base + "src", syntax::clone(*path));
    e.source = syntax::makeNode(NodeKind::Name, at, base + "src");
  } else {
    for (const char *part : {"src", "lo", "hi"})
      e.lets.emplace_back(base + part, field(path, part));
    syntax::NodePtr range = syntax::makeNode(NodeKind::Range, at);
    range->add(syntax::makeNode(NodeKind::Name, at, cat(base, "lo")));
    range->add(syntax::makeNode(NodeKind::Name, at, cat(base, "hi")));
    e.source = syntax::makeNode(NodeKind::Index, at);
    e.source->add(syntax::makeNode(NodeKind::Name, at, cat(base, "src")));
    e.source->add(std::move(range));
  }
  for (auto it = layers.rbegin(); it != layers.rend(); ++it) {
    e.source = stageNode(it->first,
                         it->second.empty()
                             ? nullptr
                             : syntax::makeNode(NodeKind::Name, at, it->second),
                         std::move(e.source), at);
    if (it->first == StageKind::Enumerate && !it->second.empty())
      e.source->kids[0]->text = "#enumerate";
  }
  return e;
}

// `filter f v`, `map f v`, `enumerate v` and so on, as stageOf reads
// them.
syntax::NodePtr Gen::stageNode(StageKind kind, syntax::NodePtr f,
                               syntax::NodePtr v, syntax::SourceLoc at) {
  syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, at);
  c->add(syntax::makeNode(NodeKind::Name, at, stageName(kind)));
  if (f)
    c->add(std::move(f));
  c->add(std::move(v));
  return c;
}

syntax::NodePtr Gen::stageNode(const Stage &st, syntax::NodePtr v,
                               syntax::SourceLoc at) {
  syntax::NodePtr c = stageNode(
      st.kind, st.fn ? syntax::clone(*st.fn) : nullptr, std::move(v), at);
  // An enumerate with a start is a view value's, `#enumerate i v`.
  if (st.kind == StageKind::Enumerate && st.fn)
    c->kids[0]->text = "#enumerate";
  return c;
}

// `let x = value in ... body`, for each of `lets` in order.
syntax::NodePtr
Gen::wrapLets(std::vector<std::pair<std::string, syntax::NodePtr>> &lets,
              syntax::NodePtr body, syntax::SourceLoc at) {
  for (auto it = lets.rbegin(); it != lets.rend(); ++it) {
    syntax::NodePtr let = syntax::makeNode(NodeKind::LetIn, at, it->first);
    madeLets_.insert(let.get());
    let->add(syntax::makeNode(NodeKind::Params, at));
    let->add(syntax::makeNode(NodeKind::None, at));
    let->add(syntax::makeNode(NodeKind::Contracts, at));
    let->add(std::move(it->second));
    let->add(std::move(body));
    body = std::move(let);
  }
  return body;
}

// The type of a local, or of a field of one; null for anything else.
Type Gen::placeType(const Node &v) {
  if (v.kind == NodeKind::Name && v.flags.empty()) {
    BindingPtr b = lookup(v.text);
    return b ? b->type : Type();
  }
  if (v.kind != NodeKind::Field)
    return Type();
  std::vector<std::string> path;
  BindingPtr root = placeOf(v, path);
  if (!root)
    return Type();
  Type t = root->type;
  for (const std::string &p : path) {
    auto rt = mlir::dyn_cast<RecordType>(t);
    std::optional<unsigned> i = rt ? rt.fieldIndex(p) : std::nullopt;
    if (!i)
      return Type();
    t = rt.getFieldTypes()[*i];
  }
  return t;
}

// The view value a walk's or a consumer's source names, after its
// written stages: a local, or a field of one, whose type is a view.
std::optional<Type> Gen::viewValue(const Node &v) {
  Type t = placeType(v);
  return viewKind(t) >= 0 ? std::optional<Type>(t) : std::nullopt;
}

// Whether `v` is a call of a function that returns a view, such as one
// whose result is written `: borrowed(m) view`.
bool Gen::returnsView(const Node &v) {
  return resultsAre(v, [&](const sema::FuncSig *s) {
    if (s->viewResult || viewKind(s->result) >= 0 || makesFrame(*s))
      return true;
    // A `view e` box, as a function an interface shows returns one.
    auto rt = mlir::dyn_cast_or_null<RecordType>(s->result);
    return rt && rt.getName().starts_with("box_view_") &&
           isConceptBox(rt.getName().str());
  });
}

// Whether `v` calls a generator, or a function that returns a frame.
bool Gen::returnsFrame(const Node &v) {
  return resultsAre(v, [&](const sema::FuncSig *s) { return makesFrame(*s); });
}

// Whether `v` calls a function by name and `is` holds of each overload.
bool Gen::resultsAre(const Node &v,
                     llvm::function_ref<bool(const sema::FuncSig *)> is) {
  if (v.kind != NodeKind::Apply || v.kids.empty())
    return false;
  const Node &head = *v.kids[0];
  if (head.kind != NodeKind::Name || !head.flags.empty() || lookup(head.text))
    return false;
  std::vector<sema::FuncSig *> set = overloadSet(head.text);
  return !set.empty() && llvm::all_of(set, is);
}

// `f v` that returns a view, walked or consumed with `stages` after it:
// the call bound to a hidden local first, so the view is a value that
// expandView can take apart, then `replace` of the pipeline over it.
syntax::NodePtr
Gen::bindViewCall(const Node &call, const std::vector<Stage> &stages,
                  llvm::function_ref<syntax::NodePtr(syntax::NodePtr)> replace,
                  syntax::SourceLoc at) {
  std::string x = cat("#viewc", walkCount_++);
  std::vector<std::pair<std::string, syntax::NodePtr>> lets;
  lets.emplace_back(x, syntax::clone(call));
  syntax::NodePtr source = syntax::makeNode(NodeKind::Name, at, x);
  for (const Stage &st : stages)
    source = stageNode(st, std::move(source), at);
  return wrapLets(lets, replace(std::move(source)), at);
}

// Each stage of a view of type `t` holds a closure, applied through its
// `apply`. A view parameter generic over a stage's type must say it is
// one, or the expanded walk has nothing to call.
bool Gen::viewStagesCallable(const Node &at, Type t) {
  for (int kind = viewKind(t); kind > 0; kind = viewKind(t)) {
    const sema::Instance *in = types_.instanceOf(t);
    StageKind k = stageOfView(kind);
    Type f = callsArg(k) ? in->args[1] : Type();
    if (f && !applyFor(f, 1)) {
      Type elem = viewElement(in->args[0]);
      std::string name = typeName(f);
      std::string msg = "this view's ";
      msg += stageName(k);
      msg += " stage has the type '";
      msg += name;
      msg += "', which is not known to be a function, so the walk cannot "
             "call it; constrain it, as in '(";
      msg += name;
      msg += " : type where Function ";
      msg += name;
      msg += " ";
      msg += elem ? typeName(elem) : std::string("t");
      msg += k == StageKind::Map ? " r)'" : " bool)'";
      fail(at, msg);
      return false;
    }
    t = in->args[0];
  }
  return true;
}

// A consumer whose pipeline keeps state (take, drop, take_while,
// enumerate), or `first v`, as a walk of `pipeline`: `what` is 0 for
// count, 1 any, 2 every, 3 first. Its result is a hidden local the walk
// writes: count adds a hidden counting stage, so the count is bounded
// as enumerate's index is; first walks `pipeline |> take 1`.
R Gen::consumeByWalk(const Node &n, const Node &pipeline, int what,
                     const Node *q, Type expected) {
  syntax::SourceLoc at = n.loc;
  std::string r = cat("#consume", walkCount_++);
  std::string x = cat(r, "x");
  auto name = [&](const std::string &t) {
    return syntax::makeNode(NodeKind::Name, at, t);
  };
  auto assign = [&](syntax::NodePtr e) {
    syntax::NodePtr a = syntax::makeNode(NodeKind::Assign, at);
    a->add(name(r));
    a->add(std::move(e));
    return a;
  };
  syntax::NodePtr source = syntax::clone(pipeline);
  syntax::NodePtr body = syntax::makeNode(NodeKind::Unit, at);
  syntax::NodePtr init;
  Type type;
  switch (what) {
  case 0:
    source = stageNode(StageKind::Count, name(r), std::move(source), at);
    init = syntax::makeNode(NodeKind::IntLit, at, "0");
    type = types_.usize();
    break;
  case 1:
  case 2: {
    // any: true once q holds of an entry; every: false once it fails.
    bool any = what == 1;
    if (q->kind == NodeKind::Lambda)
      for (const syntax::NodePtr &k : q->kids)
        if (k->kind == NodeKind::Contracts && k != q->kids.back())
          return fail(*k, "a lambda in a pipeline is inlined, where its "
                          "requires and ensures would be checked by "
                          "nothing; name a function with them");
    init = syntax::makeNode(NodeKind::BoolLit, at, any ? "false" : "true");
    body = syntax::makeNode(NodeKind::If, at);
    body->add(applyStage(*q, x, at));
    if (any)
      body->add(assign(syntax::makeNode(NodeKind::BoolLit, at, "true")));
    else
      body->add(syntax::makeNode(NodeKind::Unit, at));
    if (any)
      body->add(syntax::makeNode(NodeKind::Unit, at));
    else
      body->add(assign(syntax::makeNode(NodeKind::BoolLit, at, "false")));
    type = boolType();
    break;
  }
  default: {
    Type elem = entryType(pipeline);
    if (!elem)
      return fail(pipeline, "cannot tell the type of the entries this "
                            "pipeline gives");
    if (!types_.generic("Pia.Core.Option.option"))
      return fail(n, "'first' gives a Pia.Core.Option.option: import "
                     "Pia.Core.Option.Optional");
    type = types_.instantiate("Pia.Core.Option.option", {elem}, at);
    if (!type)
      return std::nullopt;
    source =
        stageNode(StageKind::Take, syntax::makeNode(NodeKind::IntLit, at, "1"),
                  std::move(source), at);
    init = name("None");
    syntax::NodePtr some = syntax::makeNode(NodeKind::Apply, at);
    some->add(name("Some"));
    some->add(name(x));
    body = assign(std::move(some));
    break;
  }
  }
  syntax::NodePtr annots = syntax::makeNode(NodeKind::LoopAnnots, at);
  if (what == 3) {
    // What the last stages ask of the entry first gives, the filters and
    // take_whiles after the last map or enumerate whose function is a
    // lambda or a named function, holds of it: `match r with | Some z ->
    // p z && ... | _ -> true`. A closure held by a view is not called in
    // a contract.
    syntax::NodePtr holds;
    std::string z = cat(r, "z");
    const Node *v = &pipeline;
    for (;;) {
      const Node *next = nullptr;
      std::optional<Stage> st = stageOf(*v, next);
      if (!st || !st->passes())
        break;
      v = next;
      if (st->kind != StageKind::Filter && st->kind != StageKind::TakeWhile)
        continue;
      if (st->fn->kind != NodeKind::Lambda &&
          (st->fn->kind != NodeKind::Name || !st->fn->flags.empty() ||
           lookup(st->fn->text) ||
           llvm::StringRef(st->fn->text).starts_with("#")))
        continue;
      syntax::NodePtr p = applyStage(*st->fn, z, at);
      if (!p)
        continue;
      if (holds) {
        syntax::NodePtr both = syntax::makeNode(NodeKind::Apply, at);
        both->add(name("and"));
        both->add(std::move(p));
        both->add(std::move(holds));
        p = std::move(both);
      }
      holds = std::move(p);
    }
    if (holds) {
      syntax::NodePtr m = syntax::makeNode(NodeKind::Match, at);
      m->add(name(r));
      syntax::NodePtr some = syntax::makeNode(NodeKind::Arm, at);
      syntax::NodePtr pat = syntax::makeNode(NodeKind::PCtor, at, "Some");
      pat->add(syntax::makeNode(NodeKind::PVar, at, z));
      some->add(std::move(pat));
      some->add(std::move(holds));
      syntax::NodePtr none = syntax::makeNode(NodeKind::Arm, at);
      none->add(syntax::makeNode(NodeKind::PVar, at, "_"));
      none->add(syntax::makeNode(NodeKind::BoolLit, at, "true"));
      m->add(std::move(some));
      m->add(std::move(none));
      syntax::NodePtr inv = syntax::makeNode(NodeKind::Invariant, at);
      inv->add(std::move(m));
      annots->add(std::move(inv));
    }
  }
  syntax::NodePtr loop = syntax::makeNode(NodeKind::For, at);
  loop->add(syntax::makeNode(NodeKind::PVar, at, x));
  loop->add(std::move(source));
  loop->add(syntax::makeNode(NodeKind::None, at));
  loop->add(std::move(annots));
  loop->add(std::move(body));
  syntax::NodePtr seq = syntax::makeNode(NodeKind::Sequence, at);
  seq->add(std::move(loop));
  seq->add(name(r));
  syntax::NodePtr annot = syntax::makeNode(NodeKind::Annot, at);
  annot->add(syntax::makeNode(NodeKind::Modifiers, at, "mutable"));
  annot->add(syntax::makeNode(NodeKind::TypeName, at,
                              typeAlias(type, cat("consume@", placeOf(n)))));
  annot->add(syntax::makeNode(NodeKind::None, at));
  syntax::NodePtr let = syntax::makeNode(NodeKind::LetIn, at, r);
  madeLets_.insert(let.get());
  let->add(syntax::makeNode(NodeKind::Params, at));
  let->add(retAnnotNode(std::move(annot), at));
  let->add(syntax::makeNode(NodeKind::Contracts, at));
  let->add(std::move(init));
  let->add(std::move(seq));
  return genInstead(n, std::move(let), expected);
}

// `v |> fold` over a pipeline that zips: a walk of it through View
// that combines each entry into a hidden local, from `empty`, with the
// entries' Monoid (Pia.Exec, ADR 0106). The result's type must be
// known, as `let t : total = ...` gives it, and is the entries' type.
R Gen::foldByWalk(const Node &n, const Node &pipeline, Type expected) {
  if (!expected)
    return fail(n, "the result of 'fold' must have a known type, as in "
                   "'let t : total = v |> fold'");
  syntax::SourceLoc at = n.loc;
  std::string r = cat("#fold", walkCount_++);
  std::string x = cat(r, "x");
  auto name = [&](const std::string &t) {
    return syntax::makeNode(NodeKind::Name, at, t);
  };
  syntax::NodePtr add = syntax::makeNode(NodeKind::Apply, at);
  add->add(name("combine"));
  add->add(name(r));
  add->add(name(x));
  syntax::NodePtr body = syntax::makeNode(NodeKind::Assign, at);
  body->add(name(r));
  body->add(std::move(add));
  syntax::NodePtr loop = syntax::makeNode(NodeKind::For, at);
  loop->add(syntax::makeNode(NodeKind::PVar, at, x));
  loop->add(syntax::clone(pipeline));
  loop->add(syntax::makeNode(NodeKind::None, at));
  loop->add(syntax::makeNode(NodeKind::LoopAnnots, at));
  loop->add(std::move(body));
  syntax::NodePtr seq = syntax::makeNode(NodeKind::Sequence, at);
  seq->add(std::move(loop));
  seq->add(name(r));
  syntax::NodePtr annot = syntax::makeNode(NodeKind::Annot, at);
  annot->add(syntax::makeNode(NodeKind::Modifiers, at, "mutable"));
  annot->add(syntax::makeNode(NodeKind::TypeName, at,
                              typeAlias(expected, cat("fold@", placeOf(n)))));
  annot->add(syntax::makeNode(NodeKind::None, at));
  syntax::NodePtr let = syntax::makeNode(NodeKind::LetIn, at, r);
  madeLets_.insert(let.get());
  let->add(syntax::makeNode(NodeKind::Params, at));
  let->add(retAnnotNode(std::move(annot), at));
  let->add(syntax::makeNode(NodeKind::Contracts, at));
  let->add(name("empty"));
  let->add(std::move(seq));
  return genInstead(n, std::move(let), expected);
}

// The type of the entries a walk of `pipeline` gives its body: the walk
// generated once, on its own in a function thrown away after, with a
// body that only names the entry.
Type Gen::entryType(const Node &pipeline) {
  syntax::SourceLoc at = pipeline.loc;
  std::string x = cat("#entry", walkCount_++);
  syntax::NodePtr loop = syntax::makeNode(NodeKind::For, at);
  loop->add(syntax::makeNode(NodeKind::PVar, at, x));
  loop->add(syntax::clone(pipeline));
  loop->add(syntax::makeNode(NodeKind::None, at));
  loop->add(syntax::makeNode(NodeKind::LoopAnnots, at));
  loop->add(syntax::makeNode(NodeKind::Unit, at));
  const Node &walk = *keep(std::move(loop));
  OpBuilder::InsertionGuard guard(b_);
  b_.setInsertionPointToEnd(module_.getBody());
  auto tmp = create<mlir::func::FuncOp>(loc(pipeline), "#entry",
                                        b_.getFunctionType({}, {}));
  Block *entry = tmp.addEntryBlock();
  b_.setInsertionPointToStart(entry);
  auto savedScopes = scopes_;
  auto savedMoved = moved_;
  auto savedLent = lent_;
  auto savedWalking = walking_;
  auto savedFrames = frames_;
  unsigned savedDepth = loopDepth_;
  std::vector<Counter> savedCosts = costs_;
  size_t errors = diags_.count();
  probe_ = x;
  probed_ = Type();
  (void)genExpr(walk, Type());
  probe_.clear();
  diags_.truncate(errors);
  scopes_ = std::move(savedScopes);
  moved_ = std::move(savedMoved);
  lent_ = std::move(savedLent);
  walking_ = std::move(savedWalking);
  frames_ = std::move(savedFrames);
  loopDepth_ = savedDepth;
  costs_ = std::move(savedCosts);
  tmp.erase();
  return probed_;
}

// A consumer of a pipeline over a key range: `count v`, `every q v`,
// `any q v` or `extend s v`, as written or as `v |> count`. Nothing,
// with no error, when n is not one, so the call is resolved as any
// other.
std::optional<R> Gen::genRangeConsumer(const Node &n, Type expected) {
  if (n.kind != NodeKind::Apply)
    return std::nullopt;
  const Node *head = nullptr, *q = nullptr, *v = nullptr;
  if (n.kids.size() == 2) {
    if (n.kids[0]->kind == NodeKind::Apply && n.kids[0]->kids.size() == 2) {
      head = n.kids[0]->kids[0].get();
      q = n.kids[0]->kids[1].get();
    } else {
      head = n.kids[0].get();
    }
    v = n.kids[1].get();
  } else if (n.kids.size() == 3) {
    head = n.kids[0].get();
    q = n.kids[1].get();
    v = n.kids[2].get();
  } else {
    return std::nullopt;
  }
  if (head->kind != NodeKind::Name || !head->flags.empty())
    return std::nullopt;
  llvm::StringRef what = head->text;
  bool isCount = what == "count" && !q;
  bool isEvery = what == "every" && q;
  bool isAny = what == "any" && q;
  // `extend s v` inserts the entries v keeps into s; q is s.
  bool isExtend = what == "extend" && q;
  // `first v` gives the first entry of a pipeline, or None.
  bool isFirst = what == "first" && !q;
  // `fold v` combines the values v gives, in key order, with their
  // type's Monoid: each map stage gives the next value, and an entry a
  // filter rejects gives `empty`.
  bool isFold = what == "fold" && !q;
  if (!isCount && !isEvery && !isAny && !isExtend && !isFirst && !isFold)
    return std::nullopt;
  const Node *full = v;
  std::vector<Stage> stages;
  for (;;) {
    const Node *next = nullptr;
    std::optional<Stage> st = stageOf(*v, next);
    if (!st)
      break;
    stages.push_back(*st);
    v = next;
  }
  std::reverse(stages.begin(), stages.end());
  // A pipeline that zips is a view value, consumed by Pia.Range's
  // consumers, proved once over View (ADR 0105, step 3).
  // So is one over a generator, for the exact answer its laws give;
  // without Pia.Range it is a walk, which bounds a count only.
  bool zips = pipelineZips(*full);
  if (zips || overFrame(*full)) {
    if (isExtend)
      return R(fail(n, zips ? "'extend' inserts the entries of a container's "
                              "range through filters only, and a zip pairs "
                              "two views; walk it and insert each pair"
                            : "'extend' inserts the entries of a container's "
                              "range, and this is a generator; walk it and "
                              "insert each value"));
    if (isFold)
      return foldByWalk(n, *full, expected);
    if (!zips && overloadSet("Pia.Range.count_view").empty())
      return consumeByWalk(n, *full,
                           isCount   ? 0
                           : isAny   ? 1
                           : isEvery ? 2
                                     : 3,
                           q, expected);
    if (overloadSet("Pia.Range.count_view").empty())
      return R(fail(*full, "a zip is consumed through Pia.Range's View "
                           "concept: import Pia.Range.Laws (ADR 0105, "
                           "step 3)"));
    // `first`: the view's first pair, `Some (item z)` when it has one.
    if (isFirst) {
      if (!types_.generic("Pia.Core.Option.option"))
        return R(fail(n, "'first' gives a Pia.Core.Option.option: import "
                         "Pia.Core.Option.Optional"));
      syntax::SourceLoc at = n.loc;
      std::string z = cat("#zipf", walkCount_++);
      auto name = [&](const std::string &text) {
        return syntax::makeNode(NodeKind::Name, at, text);
      };
      auto call = [&](const char *f) {
        syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, at);
        c->add(name(f));
        c->add(name(z));
        return c;
      };
      syntax::NodePtr some = syntax::makeNode(NodeKind::Apply, at);
      some->add(name("Some"));
      some->add(call("Pia.Range.item"));
      syntax::NodePtr cond = syntax::makeNode(NodeKind::If, at);
      cond->add(call("Pia.Range.more"));
      cond->add(std::move(some));
      cond->add(name("None"));
      std::vector<std::pair<std::string, syntax::NodePtr>> lets;
      lets.emplace_back(z, syntax::clone(*full));
      return genInstead(n, wrapLets(lets, std::move(cond), at), expected);
    }
    syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, n.loc);
    c->add(syntax::makeNode(NodeKind::Name, n.loc,
                            isCount   ? "Pia.Range.count_view"
                            : isEvery ? "Pia.Range.every_view"
                                      : "Pia.Range.any_view"));
    if (q)
      c->add(syntax::clone(*q));
    c->add(syntax::clone(*full));
    return genInstead(n, std::move(c), expected);
  }
  // A view returned by a call is bound first, then consumed as a value.
  if (returnsView(*v)) {
    auto consume = [&](syntax::NodePtr source) {
      syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, n.loc);
      c->add(syntax::clone(*head));
      if (q)
        c->add(syntax::clone(*q));
      c->add(std::move(source));
      return c;
    };
    return genInstead(n, bindViewCall(*v, stages, consume, n.loc), expected);
  }
  // A view value is consumed as the pipeline it was built from; its
  // stages' closures are captured by the predicate made below.
  if (std::optional<Type> vt = viewValue(*v)) {
    syntax::SourceLoc at = n.loc;
    if (!viewStagesCallable(n, *vt))
      return R(std::nullopt);
    Expanded e = expandView(*v, *vt, at);
    for (const Stage &st : stages)
      e.source = stageNode(st, std::move(e.source), at);
    syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, at);
    c->add(syntax::clone(*head));
    if (q)
      c->add(syntax::clone(*q));
    c->add(std::move(e.source));
    return genInstead(n, wrapLets(e.lets, std::move(c), at), expected);
  }
  // A `view e` box is consumed by Pia.Range's consumers, proved once
  // over View (ADR 0105, views as boxes).
  if (v->kind == NodeKind::Name && v->flags.empty() &&
      (isCount || isEvery || isAny))
    if (BindingPtr vb = lookup(v->text)) {
      auto rt = mlir::dyn_cast<RecordType>(vb->type);
      if (rt && rt.getName().starts_with("box_view_") &&
          isConceptBox(rt.getName().str())) {
        if (!stages.empty())
          return R(fail(n, "a 'view e' box is consumed as it is; put its "
                           "stages on the view before boxing it"));
        syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, n.loc);
        // A box that owns a block, a view spilled to the heap, is not
        // copied: its own consumers take it moved.
        std::string own = cat("erased_", rt.getName().drop_front(4).str(),
                              (isCount   ? "_count"
                               : isEvery ? "_every"
                                         : "_any"));
        c->add(syntax::makeNode(NodeKind::Name, n.loc,
                                hasDrop(rt) ? own.c_str()
                                : isCount   ? "Pia.Range.count_view"
                                : isEvery   ? "Pia.Range.every_view"
                                            : "Pia.Range.any_view"));
        if (q)
          c->add(syntax::clone(*q));
        c->add(syntax::clone(*v));
        return genInstead(n, std::move(c), expected);
      }
    }
  bool isRange = v->kind == NodeKind::Index && v->kids.size() == 2 &&
                 v->kids[1]->kind == NodeKind::Range &&
                 v->kids[0]->kind == NodeKind::Name &&
                 v->kids[0]->flags.empty();
  // A stage that keeps state, or `first`, which stops at one entry, is
  // a walk: the module's consumers take one predicate. `first m` of a
  // container with no stages, or `first xs.[a .. b]` of what is not a
  // walkable container, is any other call.
  bool stateful =
      llvm::any_of(stages, [](const Stage &st) { return !st.folds(); });
  if (isFirst && stages.empty() && !rangeViewSource(*v))
    return std::nullopt;
  if (isExtend && stateful)
    for (const Stage &st : stages)
      if (!st.folds())
        return R(fail(n, std::string("extending a set or map from a view "
                                     "takes filter stages only, not ") +
                             stageName(st.kind)));
  if (isFirst || stateful)
    return consumeByWalk(n, *full,
                         isCount   ? 0
                         : isAny   ? 1
                         : isEvery ? 2
                                   : 3,
                         q, expected);
  if (!isRange)
    return std::nullopt;
  const Node &range = *v->kids[1];
  const Node &m = *v->kids[0];
  BindingPtr mb = lookup(m.text);
  auto rt = mb ? mlir::dyn_cast<RecordType>(mb->type) : RecordType();
  if (!rt)
    return std::nullopt;
  // Refused before the callee is looked up: no container takes it.
  if (isExtend)
    for (const Stage &st : stages)
      if (!st.keep())
        return R(fail(*st.fn, "extending a set or map from a key range "
                              "takes filter stages only: it inserts the "
                              "range's own entries, which a map would "
                              "change"));
  std::string from = moduleOf(rt);
  std::string fname = isCount    ? (stages.empty() ? "count" : "count_where")
                      : isExtend ? "extend_where"
                                 : what.str();
  std::string callee = from.empty() ? fname : cat(from, ".", fname);
  // count_where, every and any take a function, so they are found
  // among the higher-order functions.
  if (overloadSet(callee).empty() && findHof(callee) == hofs_.end())
    return std::nullopt;
  if (range.kids.size() != 2 || range.kids[0]->kind == NodeKind::None ||
      range.kids[1]->kind == NodeKind::None)
    return R(fail(range, "counting or testing a key range takes both "
                         "bounds, 'm.[lo .. hi]', for now"));
  for (const Stage &st : stages)
    if (st.fn->kind == NodeKind::Lambda)
      for (const syntax::NodePtr &k : st.fn->kids)
        if (k->kind == NodeKind::Contracts && k != st.fn->kids.back())
          return R(fail(*k, "a lambda in a pipeline is inlined, where its "
                            "requires and ensures would be checked by "
                            "nothing; name a function with them"));
  syntax::SourceLoc at = n.loc;
  syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, at);
  c->add(syntax::makeNode(NodeKind::Name, at, callee));
  if (isExtend)
    c->add(syntax::clone(*q));
  c->add(syntax::clone(m));
  c->add(syntax::clone(*range.kids[0]));
  c->add(syntax::clone(*range.kids[1]));
  if (!stages.empty() || !isCount) {
    // One predicate on the range's entries: each filter guards the
    // rest, each map binds the next stage's input, and the last is q
    // (or true, to count). A rejected entry is false, or true for
    // `every`, which asks nothing of it.
    std::string x = cat("#pick", walkCount_++);
    std::function<syntax::NodePtr(size_t, const std::string &)> through =
        [&](size_t i, const std::string &y) -> syntax::NodePtr {
      if (i == stages.size()) {
        if (isFold)
          return syntax::makeNode(NodeKind::Name, at, y);
        if (isCount || isExtend)
          return syntax::makeNode(NodeKind::BoolLit, at, "true");
        return applyStage(*q, y, at);
      }
      const Stage &st = stages[i];
      if (st.keep()) {
        syntax::NodePtr cond = syntax::makeNode(NodeKind::If, at);
        cond->add(applyStage(*st.fn, y, at));
        cond->add(through(i + 1, y));
        cond->add(isFold ? syntax::makeNode(NodeKind::Name, at, "empty")
                         : syntax::makeNode(NodeKind::BoolLit, at,
                                            isEvery ? "true" : "false"));
        return cond;
      }
      std::string z = cat(x, "m", i);
      syntax::NodePtr let = syntax::makeNode(NodeKind::LetIn, at, z);
      madeLets_.insert(let.get());
      let->add(syntax::makeNode(NodeKind::Params, at));
      let->add(syntax::makeNode(NodeKind::None, at));
      let->add(syntax::makeNode(NodeKind::Contracts, at));
      let->add(applyStage(*st.fn, y, at));
      let->add(through(i + 1, z));
      return let;
    };
    if (stages.empty() && !isExtend && !isFold) {
      c->add(syntax::clone(*q));
    } else if (isFold && stages.size() == 1 &&
               stages[0].kind == StageKind::Map &&
               stages[0].fn->kind == NodeKind::Name) {
      // `|> map g |> fold` folds g itself, so the result's contract
      // names g: `fold_inside m lo hi g`.
      c->add(syntax::clone(*stages[0].fn));
    } else {
      syntax::NodePtr lam = syntax::makeNode(NodeKind::Lambda, at);
      // A view's stages are closures in hidden locals (expandView),
      // which the predicate captures as copies.
      syntax::NodePtr caps = syntax::makeNode(NodeKind::Captures, at);
      for (const Stage &st : stages)
        if (st.fn->kind == NodeKind::Name &&
            llvm::StringRef(st.fn->text).starts_with("#view"))
          caps->add(syntax::makeNode(NodeKind::Capture, at, st.fn->text));
      if (!caps->kids.empty())
        lam->add(std::move(caps));
      syntax::NodePtr param = syntax::makeNode(NodeKind::LParam, at);
      param->add(syntax::makeNode(NodeKind::PVar, at, x));
      param->add(syntax::makeNode(NodeKind::None, at));
      lam->add(std::move(param));
      lam->add(through(0, x));
      c->add(std::move(lam));
    }
  }
  return R(genInstead(n, std::move(c), expected));
}

// `for x in v` over a `view e` box (ADR 0105, views as boxes): a
// `while` over a copy of the box that calls `more`, `item` and `step`
// through it, measured by `left`. What the body may assume comes from
// View's laws, so nothing about the type inside is needed.
R Gen::genBoxWalk(const Node &n, const Node &src, const BindingPtr &b) {
  const Node &pattern = *n.kids[0];
  const Node &annots = *n.kids[3];
  if (pattern.kind != NodeKind::PVar)
    return fail(pattern, "a walk of a 'view e' box binds its entry to a "
                         "name, as in 'for x in v'");
  syntax::SourceLoc at = n.loc;
  std::string cursor = cat("#walk", walkCount_++);
  auto name = [&](const std::string &text) {
    return syntax::makeNode(NodeKind::Name, at, text);
  };
  auto call = [&](const char *f) {
    syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, at);
    c->add(name(f));
    c->add(name(cursor));
    return c;
  };
  syntax::NodePtr loopAnnots = syntax::makeNode(NodeKind::LoopAnnots, at);
  for (const syntax::NodePtr &a : annots.kids) {
    if (a->kind != NodeKind::Invariant)
      return fail(*a, "a walk ends when its view does, so it takes "
                      "invariants only");
    loopAnnots->add(syntax::clone(*a));
  }
  // The copy holds the type the box held: where the walk sees the
  // `widen`, each call is to that type's entry by name.
  std::string start = cat(cursor, "s");
  {
    auto rt = mlir::cast<RecordType>(b->type);
    std::string same =
        cat("erased_", rt.getName().drop_front(4).str(), "_same");
    syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, at);
    c->add(name(same));
    c->add(name(cursor));
    c->add(name(start));
    syntax::NodePtr inv = syntax::makeNode(NodeKind::Invariant, at);
    inv->add(std::move(c));
    loopAnnots->add(std::move(inv));
  }
  {
    // The walk needs the view walkable, and each step keeps it so.
    syntax::NodePtr inv = syntax::makeNode(NodeKind::Invariant, at);
    inv->add(call("ok"));
    loopAnnots->add(std::move(inv));
  }
  {
    syntax::NodePtr dec = syntax::makeNode(NodeKind::Decreases, at);
    dec->add(call("left"));
    loopAnnots->add(std::move(dec));
  }
  // let x = item c in (body; step c)
  syntax::NodePtr seq = syntax::makeNode(NodeKind::Sequence, at);
  seq->add(syntax::clone(*n.kids[4]));
  seq->add(call("step"));
  syntax::NodePtr let = syntax::makeNode(NodeKind::LetIn, at, pattern.text);
  madeLets_.insert(let.get());
  let->add(syntax::makeNode(NodeKind::Params, at));
  let->add(syntax::makeNode(NodeKind::None, at));
  let->add(syntax::makeNode(NodeKind::Contracts, at));
  let->add(call("item"));
  let->add(std::move(seq));
  syntax::NodePtr loop = syntax::makeNode(NodeKind::While, at);
  loop->add(call("more"));
  loop->add(std::move(loopAnnots));
  loop->add(std::move(let));
  // A box that may own a block (a view that spills to the heap) is
  // moved into the walk, which drops it when it ends.
  if (hasDrop(b->type)) {
    syntax::NodePtr seq = syntax::makeNode(NodeKind::Sequence, at);
    seq->add(std::move(loop));
    seq->add(call(dropFor(b->type).c_str()));
    loop = std::move(seq);
  }
  const Node &whileNode = *keep(std::move(loop));
  R v = genExpr(src, b->type);
  if (!v)
    return v;
  pushScope();
  bind(start, v->value, v->type, false);
  // The copy is lent from what the box is, a view's container: it
  // cannot be written while the walk reads it through the box.
  bind(cursor, v->value, v->type, true)->lenders = b->lenders;
  R w = genExpr(whileNode, Type());
  popScope();
  return w;
}

// Whether a view of type `t` pairs two views anywhere in its layers.
bool Gen::zipsIn(Type t) {
  for (int kind = viewKind(t); kind > 0; kind = viewKind(t)) {
    const sema::Instance *in = types_.instanceOf(mlir::cast<RecordType>(t));
    if (stageOfView(kind) == StageKind::Zip)
      return true;
    t = in->args[0];
  }
  return false;
}

// Whether the pipeline `v` zips: a `zip w` stage, or a view value that
// holds one. Its walk has two cursors, so it is not inlined into one
// container's walk; it goes through View's functions instead.
bool Gen::pipelineZips(const Node &v) {
  const Node *src = &v;
  for (;;) {
    const Node *next = nullptr;
    std::optional<Stage> st = stageOf(*src, next);
    if (!st)
      break;
    if (st->kind == StageKind::Zip)
      return true;
    src = next;
  }
  std::optional<Type> vt = viewValue(*src);
  return vt && zipsIn(*vt);
}

// `for x in v` over a pipeline that zips (ADR 0105, step 3): the
// pipeline is built as a view value, and the loop calls Pia.Range's
// `more`, `item` and `step` on it, measured by `left`. Each is proved
// once over any View, so the body assumes only View's laws.
R Gen::genZipWalk(const Node &n) {
  const Node &pattern = *n.kids[0];
  const Node &src = *n.kids[1];
  const Node &annots = *n.kids[3];
  if (pattern.kind != NodeKind::PVar)
    return fail(pattern, "a walk of a zip binds its pair to a name, as in "
                         "'for p in a |> zip b', then 'let (x, y) = p'");
  if (overloadSet("Pia.Range.more").empty())
    return fail(src, "a zip is walked through Pia.Range's View concept: "
                     "import Pia.Range.Laws (ADR 0105, step 3)");
  syntax::SourceLoc at = n.loc;
  std::string cursor = cat("#walk", walkCount_++);
  auto name = [&](const std::string &text) {
    return syntax::makeNode(NodeKind::Name, at, text);
  };
  auto call = [&](const char *f) {
    syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, at);
    c->add(name(f));
    c->add(name(cursor));
    return c;
  };
  syntax::NodePtr loopAnnots = syntax::makeNode(NodeKind::LoopAnnots, at);
  for (const syntax::NodePtr &a : annots.kids) {
    if (a->kind != NodeKind::Invariant)
      return fail(*a, "a walk ends when its view does, so it takes "
                      "invariants only");
    loopAnnots->add(syntax::clone(*a));
  }
  {
    // The walk needs the view walkable, and each step keeps it so.
    syntax::NodePtr inv = syntax::makeNode(NodeKind::Invariant, at);
    inv->add(call("Pia.Range.ok"));
    loopAnnots->add(std::move(inv));
  }
  {
    syntax::NodePtr dec = syntax::makeNode(NodeKind::Decreases, at);
    dec->add(call("Pia.Range.left"));
    loopAnnots->add(std::move(dec));
  }
  // let x = item c in (body; step c)
  syntax::NodePtr seq = syntax::makeNode(NodeKind::Sequence, at);
  seq->add(syntax::clone(*n.kids[4]));
  seq->add(call("Pia.Range.step"));
  syntax::NodePtr let = syntax::makeNode(NodeKind::LetIn, at, pattern.text);
  madeLets_.insert(let.get());
  let->add(syntax::makeNode(NodeKind::Params, at));
  let->add(syntax::makeNode(NodeKind::None, at));
  let->add(syntax::makeNode(NodeKind::Contracts, at));
  let->add(call("Pia.Range.item"));
  let->add(std::move(seq));
  syntax::NodePtr loop = syntax::makeNode(NodeKind::While, at);
  loop->add(call("Pia.Range.more"));
  loop->add(std::move(loopAnnots));
  loop->add(std::move(let));
  const Node &whileNode = *keep(std::move(loop));
  R v = genExpr(src, Type());
  if (!v)
    return v;
  if (viewKind(v->type) < 0 && !isFrame(v->type))
    return fail(src,
                cat("a zip walks a view, and this is ", typeName(v->type)));
  pushScope();
  // The walk's view is lent from what its layers are lent from.
  bind(cursor, v->value, v->type, true)->lenders = lendersOf(src);
  R w = genExpr(whileNode, Type());
  popScope();
  return w;
}

R Gen::genWalk(const Node &n) {
  const Node &pattern = *n.kids[0];
  const Node *src = n.kids[1].get();
  const Node &annots = *n.kids[3];
  const Node &body = *n.kids[4];
  // `v |> filter p |> map g` walks v, and each entry passes through the
  // stages in order inside the loop: a filter skips the rest of the body
  // when p says no, a map binds g's result for the next stage. A
  // pipeline written where it is walked is one loop with no view value
  // (ADR 0105, section 5, amended 2026-12-11).
  std::vector<Stage> stages;
  for (;;) {
    const Node *next = nullptr;
    std::optional<Stage> st = stageOf(*src, next);
    if (!st)
      break;
    stages.push_back(*st);
    src = next;
  }
  std::reverse(stages.begin(), stages.end());
  if (pipelineZips(*n.kids[1]))
    return genZipWalk(n);
  // A view returned by a call is bound first, then walked as a value.
  if (returnsView(*src)) {
    auto walk = [&](syntax::NodePtr source) {
      syntax::NodePtr loop = syntax::clone(n);
      loop->kids[1] = std::move(source);
      return loop;
    };
    return genInstead(n, bindViewCall(*src, stages, walk, n.loc), Type());
  }
  // A view value walks as the pipeline it was built from: its stages
  // over its container's key range, then the stages written here.
  if (std::optional<Type> vt = viewValue(*src)) {
    syntax::SourceLoc at = n.loc;
    if (!viewStagesCallable(n, *vt))
      return std::nullopt;
    Expanded e = expandView(*src, *vt, at);
    for (const Stage &st : stages)
      e.source = stageNode(st, std::move(e.source), at);
    syntax::NodePtr loop = syntax::clone(n);
    loop->kids[1] = std::move(e.source);
    return genInstead(n, wrapLets(e.lets, std::move(loop), at), Type());
  }
  for (const Stage &st : stages)
    if (st.fn && st.fn->kind == NodeKind::Lambda)
      for (const syntax::NodePtr &k : st.fn->kids)
        if (k->kind == NodeKind::Contracts && k != st.fn->kids.back())
          return fail(*k, "a lambda in a pipeline is inlined into the "
                          "walk, where its requires and ensures would be "
                          "checked by nothing; name a function with them");
  // `m.[lo .. hi]` walks the keys from lo up to hi of an ordered
  // container: the same functions, with the bounds after m, each
  // evaluated once (ADR 0105, section 1).
  // An open end is the container's own: `m.[lo ..]` and `m.[.. hi]`
  // pass one bound, marked `from lo` or `until hi` by m's module so the
  // two overload apart, and `m.[..]` is m itself.
  const Node *range = nullptr;
  const char *half = nullptr;
  if (src->kind == NodeKind::Index && src->kids.size() == 2 &&
      src->kids[1]->kind == NodeKind::Range) {
    range = src->kids[1].get();
    src = src->kids[0].get();
    if (range->kids.size() != 2)
      return fail(*range, "a walk over a key range takes 'm.[lo .. hi]'");
    bool openLo = range->kids[0]->kind == NodeKind::None;
    bool openHi = range->kids[1]->kind == NodeKind::None;
    if (openLo && openHi)
      range = nullptr;
    else if (openLo)
      half = "until";
    else if (openHi)
      half = "from";
  }
  // `all m` is m's every entry, which is m itself (ADR 0105, section 1).
  if (!range && src->kind == NodeKind::Apply && src->kids.size() == 2) {
    llvm::StringRef f = src->kids[0]->text;
    if (src->kids[0]->flags.empty() && (f == "all" || f.ends_with(".all")))
      src = src->kids[1].get();
  }
  // `a & b`, `a - b`, `a | b` and `a ^ b` walk the set operation over
  // both containers: the same functions, with the second container
  // and the operator's number, 0 to 3, after the first (ADR 0105,
  // section 4). Nothing is allocated.
  const Node *other = nullptr;
  int setOp = -1;
  if (!range)
    setOp = setOpOf(*src);
  if (setOp >= 0) {
    other = src->kids[2].get();
    src = src->kids[1].get();
    if (other->kind != NodeKind::Name || !other->flags.empty())
      return fail(*other, "a walk of a set operation takes two "
                          "containers by name, as in 'for x in a & b'");
  }
  // A generator's frame is its own cursor: the walk steps a copy of it,
  // through `more g`, `item g` and `step g`.
  const bool frame = !range && !other && isFrame(placeType(*src));
  if (!frame && (src->kind != NodeKind::Name || !src->flags.empty()))
    return fail(*src, "a for loop walks a range 'lo..hi', or a container "
                      "by name, as in 'for e in m' or 'for e in all m'");
  std::vector<std::string> srcPath;
  BindingPtr b =
      src->kind == NodeKind::Name ? lookup(src->text) : placeOf(*src, srcPath);
  if (!b)
    return fail(*src, cat("unknown name '", src->text, "'"));
  auto rt = mlir::dyn_cast<RecordType>(frame ? placeType(*src) : b->type);
  if (!rt)
    return fail(*src, cat("a for loop walks a range 'lo..hi' or an Iterable "
                          "container, not ",
                          typeName(b->type)));
  if (rt.getName().starts_with("box_view_") &&
      isConceptBox(rt.getName().str())) {
    if (range || other || !stages.empty())
      return fail(n, "a 'view e' box is walked as it is, as in 'for x in "
                     "v'; walk its stages over the view before boxing it");
    return genBoxWalk(n, *src, b);
  }
  if (other) {
    BindingPtr ob = lookup(other->text);
    if (!ob)
      return fail(*other, cat("unknown name '", other->text, "'"));
    if (ob->type != b->type)
      return fail(*other, cat("a set operation walks two containers of one "
                              "type, and '",
                              other->text, "' is ", typeName(ob->type),
                              ", not ", typeName(b->type)));
  }
  std::string from = moduleOf(rt);
  auto fn = [&](const char *what) {
    if (from.empty())
      return frame ? cat("#", what) : std::string(what);
    return cat(from, ".", what);
  };
  for (const char *what : {"begin", "more", "item", "advance", "left"})
    if (!frame && overloadSet(fn(what)).empty())
      return fail(*src, cat(typeName(rt), " cannot be walked: '", fn(what),
                            "' is not defined, which the Iterable concept "
                            "needs (ADR 0105)"));
  std::string cursor = cat("#walk", walkCount_++);
  std::string lo = cat(cursor, "lo"), hi = cat(cursor, "hi");
  syntax::SourceLoc at = n.loc;
  auto name = [&](const std::string &text) {
    return syntax::makeNode(NodeKind::Name, at, text);
  };
  // m, then a range's bounds, then the cursor unless this is `begin`.
  auto args = [&](syntax::NodePtr &c) {
    if (frame)
      return;
    c->add(syntax::clone(*src));
    if (other) {
      c->add(syntax::clone(*other));
      c->add(syntax::makeNode(NodeKind::IntLit, at, std::to_string(setOp)));
    }
    if (range) {
      c->add(name(lo));
      if (!half)
        c->add(name(hi));
    }
  };
  auto call = [&](const std::string &f) {
    syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, at);
    c->add(name(f));
    args(c);
    c->add(name(cursor));
    return c;
  };
  // The loop's own invariants come first, so the cursor's, whose spec
  // may require what they state about a container the body writes
  // (`valid m`), is checked under them. They cannot name the cursor.
  syntax::NodePtr loopAnnots = syntax::makeNode(NodeKind::LoopAnnots, at);
  for (const syntax::NodePtr &a : annots.kids) {
    if (a->kind != NodeKind::Invariant)
      return fail(*a, "a walk ends when its container's cursor does, so "
                      "it takes invariants only");
    loopAnnots->add(syntax::clone(*a));
  }
  {
    syntax::NodePtr inv = syntax::makeNode(NodeKind::Invariant, at);
    inv->add(call(fn(frame ? "ok" : "cursor")));
    loopAnnots->add(std::move(inv));
  }
  // The state of take, drop, take_while, enumerate and a consumer's
  // count, carried by the loop in hidden locals: stage i's `<cursor>s<i>`
  // is its count so far (take, drop, enumerate, count), or whether to go
  // on (take_while); `<cursor>n<i>` is take's or drop's bound, and
  // `<cursor>h<i>` says an entry reached a counting stage in this
  // iteration. A count goes up only after `advance`, whose contract
  // shows the measure fell, so it stays below the measure at the start,
  // `left` at `<cursor>c0`, and cannot overflow.
  auto state = [&](size_t i, char what) {
    return cursor + what + std::to_string(i);
  };
  auto counter = [&](size_t i) {
    return stages[i].kind == StageKind::Count ? stages[i].fn->text
                                              : state(i, 's');
  };
  static constexpr auto counts = [](const Stage &st) {
    return st.kind == StageKind::Enumerate || st.kind == StageKind::Count;
  };
  auto apply2 = [&](const char *f, syntax::NodePtr a, syntax::NodePtr b) {
    syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, at);
    c->add(name(f));
    c->add(std::move(a));
    c->add(std::move(b));
    return c;
  };
  auto invariant = [&](syntax::NodePtr e) {
    syntax::NodePtr inv = syntax::makeNode(NodeKind::Invariant, at);
    inv->add(std::move(e));
    loopAnnots->add(std::move(inv));
  };
  bool anyCount = llvm::any_of(stages, counts);
  std::string start = cat(cursor, "c0");
  auto atStart = [&](const char *f) {
    syntax::NodePtr c = call(fn(f));
    c->kids.back() = name(start);
    return c;
  };
  if (frame) {
    // The walk stays on the run it started with, so what the generator
    // ensures of its values holds of each entry.
    syntax::NodePtr same = call(fn("same_run"));
    same->add(name(start));
    invariant(std::move(same));
    invariant(apply2("le", atStart("taken"), call(fn("taken"))));
  }
  for (size_t i = 0; i < stages.size(); ++i) {
    const Stage &st = stages[i];
    if (st.kind == StageKind::Take || st.kind == StageKind::Drop)
      invariant(apply2("le", name(state(i, 's')), name(state(i, 'n'))));
    if (!counts(st))
      continue;
    invariant(apply2("eq", name(state(i, 'h')),
                     syntax::makeNode(NodeKind::BoolLit, at, "false")));
    const bool from0 = st.kind == StageKind::Count || !st.fn;
    // With nothing before it that drops an entry, the count is the
    // place in the sequence, which a generator's contract speaks of.
    const bool exact =
        frame && from0 &&
        std::all_of(stages.begin(), stages.begin() + i, [](const Stage &p) {
          return p.kind == StageKind::Map || counts(p) ||
                 p.kind == StageKind::Take;
        });
    if (exact) {
      invariant(apply2("eq", call(fn("taken")),
                       apply2("add", atStart("taken"), name(counter(i)))));
    } else {
      syntax::NodePtr from = atStart("left");
      if (!from0)
        from = apply2("add", syntax::clone(*st.fn), std::move(from));
      invariant(apply2("le", apply2("add", name(counter(i)), call(fn("left"))),
                       std::move(from)));
    }
    // Every entry that reached this stage passed each take before it.
    for (size_t j = 0; j < i; ++j)
      if (stages[j].kind == StageKind::Take)
        invariant(apply2("le", name(counter(i)), name(state(j, 's'))));
  }
  {
    syntax::NodePtr dec = syntax::makeNode(NodeKind::Decreases, at);
    dec->add(call(fn("left")));
    loopAnnots->add(std::move(dec));
  }
  // `e.value <- y` in the body writes the entry in place (ADR 0105,
  // section 2): `put_item m c y` through the walk's own cursor, then the
  // same to the local copy, so later reads of `e.value` see y. Only
  // where the name is the entry itself: a walk with no map stage over
  // one container. The module's `put_item` keeps every key and slot,
  // so its `m` is `@keeps` and the walk's loan of m stands.
  syntax::NodePtr walked = syntax::clone(body);
  bool writesEntry = false;
  if (!other && !anyCount &&
      llvm::all_of(stages, [](const Stage &st) { return st.passes(); })) {
    std::function<void(syntax::NodePtr &)> through = [&](syntax::NodePtr &x) {
      if (x->kind == NodeKind::Lambda)
        return;
      if (x->kind == NodeKind::Assign && x->kids.size() == 2 &&
          x->kids[0]->kind == NodeKind::Field && x->kids[0]->text == "value" &&
          x->kids[0]->kids.size() == 1 &&
          x->kids[0]->kids[0]->kind == NodeKind::Name &&
          x->kids[0]->kids[0]->flags.empty() &&
          x->kids[0]->kids[0]->text == pattern.text) {
        writesEntry = true;
        syntax::SourceLoc wat = x->loc;
        std::string y = cat(cursor, "v");
        syntax::NodePtr put = syntax::makeNode(NodeKind::Apply, wat);
        put->add(name(fn("put_item")));
        put->add(syntax::clone(*src));
        put->add(name(cursor));
        put->add(name(y));
        syntax::NodePtr copy = syntax::makeNode(NodeKind::Assign, wat);
        copy->add(std::move(x->kids[0]));
        copy->add(name(y));
        syntax::NodePtr seq = syntax::makeNode(NodeKind::Sequence, wat);
        seq->add(std::move(put));
        seq->add(std::move(copy));
        syntax::NodePtr let = syntax::makeNode(NodeKind::LetIn, wat, y);
        madeLets_.insert(let.get());
        let->add(syntax::makeNode(NodeKind::Params, wat));
        let->add(syntax::makeNode(NodeKind::None, wat));
        let->add(syntax::makeNode(NodeKind::Contracts, wat));
        let->add(std::move(x->kids[1]));
        let->add(std::move(seq));
        x = std::move(let);
        return;
      }
      for (syntax::NodePtr &k : x->kids)
        through(k);
    };
    through(walked);
    if (writesEntry && overloadSet(fn("put_item")).empty())
      return fail(body, cat(typeName(rt),
                            "'s entries cannot be written in "
                            "a walk: '",
                            fn("put_item"), "' is not defined"));
  }
  // The name the body reads, mutable when the body writes through it.
  auto bindEntry = [&](syntax::NodePtr &let) {
    if (!writesEntry)
      return;
    syntax::NodePtr annot = syntax::makeNode(NodeKind::Annot, at);
    annot->add(syntax::makeNode(NodeKind::Modifiers, at, "mutable"));
    annot->add(syntax::makeNode(NodeKind::None, at));
    annot->add(syntax::makeNode(NodeKind::None, at));
    let->kids[1] = retAnnotNode(std::move(annot), at);
  };
  // The entry's name, bound to `item`, or with stages, to the last
  // stage's value; each stage binds the name the next one reads.
  std::string entry = stages.empty() ? pattern.text : cat(cursor, "e0");
  syntax::NodePtr let = syntax::makeNode(NodeKind::LetIn, at, entry);
  madeLets_.insert(let.get());
  let->loc = pattern.loc;
  let->add(syntax::makeNode(NodeKind::Params, at));
  let->add(syntax::makeNode(NodeKind::None, at));
  let->add(syntax::makeNode(NodeKind::Contracts, at));
  let->add(call(fn("item")));
  if (stages.empty())
    bindEntry(let);
  {
    std::function<syntax::NodePtr(size_t, const std::string &)> through =
        [&](size_t i, const std::string &x) -> syntax::NodePtr {
      if (i == stages.size()) {
        if (stages.empty())
          return syntax::clone(*walked);
        syntax::NodePtr last =
            syntax::makeNode(NodeKind::LetIn, at, pattern.text);
        madeLets_.insert(last.get());
        last->loc = pattern.loc;
        last->add(syntax::makeNode(NodeKind::Params, at));
        last->add(syntax::makeNode(NodeKind::None, at));
        last->add(syntax::makeNode(NodeKind::Contracts, at));
        last->add(name(x));
        last->add(syntax::clone(*walked));
        bindEntry(last);
        return last;
      }
      const Stage &st = stages[i];
      auto assign = [&](const std::string &v, syntax::NodePtr e) {
        syntax::NodePtr a = syntax::makeNode(NodeKind::Assign, at);
        a->add(name(v));
        a->add(std::move(e));
        return a;
      };
      auto then = [&](syntax::NodePtr a, syntax::NodePtr b) {
        syntax::NodePtr seq = syntax::makeNode(NodeKind::Sequence, at);
        seq->add(std::move(a));
        seq->add(std::move(b));
        return seq;
      };
      auto bump = [&](const std::string &v) {
        return assign(v, apply2("add", name(v),
                                syntax::makeNode(NodeKind::IntLit, at, "1")));
      };
      auto ifElse = [&](syntax::NodePtr c, syntax::NodePtr a,
                        syntax::NodePtr b) {
        syntax::NodePtr cond = syntax::makeNode(NodeKind::If, at);
        cond->add(std::move(c));
        cond->add(std::move(a));
        cond->add(std::move(b));
        return cond;
      };
      switch (st.kind) {
      case StageKind::Filter:
        return ifElse(applyStage(*st.fn, x, at), through(i + 1, x),
                      syntax::makeNode(NodeKind::Unit, at));
      case StageKind::Take:
        // The loop's condition stops it once the count reaches n.
        return then(bump(state(i, 's')), through(i + 1, x));
      case StageKind::Drop:
        return ifElse(apply2("lt", name(state(i, 's')), name(state(i, 'n'))),
                      bump(state(i, 's')), through(i + 1, x));
      case StageKind::TakeWhile:
        // The first entry p rejects stops the loop.
        return ifElse(applyStage(*st.fn, x, at), through(i + 1, x),
                      assign(state(i, 's'),
                             syntax::makeNode(NodeKind::BoolLit, at, "false")));
      case StageKind::Count:
        return then(assign(state(i, 'h'),
                           syntax::makeNode(NodeKind::BoolLit, at, "true")),
                    through(i + 1, x));
      case StageKind::Enumerate: {
        std::string y = cat(cursor, "e", i + 1);
        syntax::NodePtr pair = syntax::makeNode(NodeKind::RecordLit, at);
        pair->flags = "tuple";
        for (const auto &[f, v] :
             {std::pair("_0", counter(i)), std::pair("_1", x)}) {
          syntax::NodePtr fi = syntax::makeNode(NodeKind::FieldInit, at, f);
          fi->add(name(v));
          pair->add(std::move(fi));
        }
        syntax::NodePtr m = syntax::makeNode(NodeKind::LetIn, at, y);
        madeLets_.insert(m.get());
        m->add(syntax::makeNode(NodeKind::Params, at));
        m->add(syntax::makeNode(NodeKind::None, at));
        m->add(syntax::makeNode(NodeKind::Contracts, at));
        m->add(std::move(pair));
        m->add(then(assign(state(i, 'h'),
                           syntax::makeNode(NodeKind::BoolLit, at, "true")),
                    through(i + 1, y)));
        return m;
      }
      case StageKind::Map:
        break;
      case StageKind::Zip:
        // genZipWalk walks a pipeline that zips; it never inlines.
        llvm_unreachable("a zip is walked through View");
      }
      std::string y = cat(cursor, "e", i + 1);
      syntax::NodePtr m = syntax::makeNode(NodeKind::LetIn, at, y);
      madeLets_.insert(m.get());
      m->add(syntax::makeNode(NodeKind::Params, at));
      m->add(syntax::makeNode(NodeKind::None, at));
      m->add(syntax::makeNode(NodeKind::Contracts, at));
      m->add(applyStage(*st.fn, x, at));
      m->add(through(i + 1, y));
      return m;
    };
    let->add(through(0, entry));
  }
  syntax::NodePtr step;
  if (frame) {
    step = call(fn("step"));
  } else {
    step = syntax::makeNode(NodeKind::Assign, at);
    step->add(name(cursor));
    step->add(call(fn("advance")));
  }
  syntax::NodePtr seq = syntax::makeNode(NodeKind::Sequence, at);
  seq->add(std::move(let));
  seq->add(std::move(step));
  // Each count an entry reached goes up after the cursor moves on.
  for (size_t i = 0; i < stages.size(); ++i) {
    if (!counts(stages[i]))
      continue;
    syntax::NodePtr up = syntax::makeNode(NodeKind::Sequence, at);
    syntax::NodePtr add = syntax::makeNode(NodeKind::Assign, at);
    add->add(name(counter(i)));
    add->add(apply2("add", name(counter(i)),
                    syntax::makeNode(NodeKind::IntLit, at, "1")));
    syntax::NodePtr reset = syntax::makeNode(NodeKind::Assign, at);
    reset->add(name(state(i, 'h')));
    reset->add(syntax::makeNode(NodeKind::BoolLit, at, "false"));
    up->add(std::move(add));
    up->add(std::move(reset));
    syntax::NodePtr cond = syntax::makeNode(NodeKind::If, at);
    cond->add(name(state(i, 'h')));
    cond->add(std::move(up));
    cond->add(syntax::makeNode(NodeKind::Unit, at));
    syntax::NodePtr more = syntax::makeNode(NodeKind::Sequence, at);
    more->add(std::move(seq));
    more->add(std::move(cond));
    seq = std::move(more);
  }
  // take and take_while end the loop early: it goes on while each
  // take's count is below its n and each take_while has kept every
  // entry, and only then asks the cursor.
  syntax::NodePtr goOn = call(fn("more"));
  for (size_t i = stages.size(); i-- > 0;) {
    if (stages[i].kind == StageKind::Take)
      goOn =
          apply2("and", apply2("lt", name(state(i, 's')), name(state(i, 'n'))),
                 std::move(goOn));
    else if (stages[i].kind == StageKind::TakeWhile)
      goOn = apply2("and", name(state(i, 's')), std::move(goOn));
  }
  syntax::NodePtr loop = syntax::makeNode(NodeKind::While, at);
  loop->add(std::move(goOn));
  loop->add(std::move(loopAnnots));
  loop->add(std::move(seq));
  const Node &whileNode = *keep(std::move(loop));

  pushScope();
  if (range) {
    // The bounds are keys: of the container's first type argument.
    const sema::Instance *inst = types_.instanceOf(rt);
    Type key = inst && !inst->args.empty() ? inst->args[0] : Type();
    if (half) {
      if (!types_.generic(fn(half)) || !key) {
        popScope();
        return fail(*range,
                    cat(typeName(rt), " cannot be walked from one bound: '",
                        fn(half), "' is not defined"));
      }
      const Node *bound = range->kids[half[0] == 'f' ? 0 : 1].get();
      Type marked = types_.instantiate(fn(half), {key}, bound->loc);
      if (!marked) {
        popScope();
        return std::nullopt;
      }
      syntax::NodePtr lit = syntax::makeNode(NodeKind::RecordLit, at);
      syntax::NodePtr field = syntax::makeNode(NodeKind::FieldInit, at, "at");
      field->add(syntax::clone(*bound));
      lit->add(std::move(field));
      R v = genExpr(*keep(std::move(lit)), marked);
      if (!v) {
        popScope();
        return v;
      }
      bind(lo, v->value, v->type, false);
    }
    for (const auto &[bound, hidden] : {std::pair(range->kids[0].get(), lo),
                                        std::pair(range->kids[1].get(), hi)}) {
      if (half)
        break;
      R v = genExpr(*bound, key);
      if (v && key)
        v = coerce(*v, key, *bound);
      if (!v) {
        popScope();
        return v;
      }
      bind(hidden, v->value, v->type, false);
    }
  }
  // Each stage's state, its bound evaluated once, before the walk.
  for (size_t i = 0; i < stages.size(); ++i) {
    const Stage &st = stages[i];
    auto init = [&](const std::string &v, syntax::NodePtr e, Type t,
                    bool isMutable) {
      R r = genExpr(*keep(std::move(e)), t);
      if (r && t)
        r = coerce(*r, t, stages[i].fn ? *stages[i].fn : n);
      if (r)
        bind(v, r->value, r->type, isMutable);
      return bool(r);
    };
    bool ok = true;
    switch (st.kind) {
    case StageKind::Take:
    case StageKind::Drop:
      ok = init(state(i, 'n'), syntax::clone(*st.fn), types_.usize(), false) &&
           init(state(i, 's'), syntax::makeNode(NodeKind::IntLit, at, "0"),
                types_.usize(), true);
      break;
    case StageKind::TakeWhile:
      ok = init(state(i, 's'), syntax::makeNode(NodeKind::BoolLit, at, "true"),
                Type(), true);
      break;
    case StageKind::Enumerate:
      // A view value's enumerate goes on from its `i`.
      ok = init(state(i, 's'),
                st.fn ? syntax::clone(*st.fn)
                      : syntax::makeNode(NodeKind::IntLit, at, "0"),
                types_.usize(), true);
      [[fallthrough]];
    case StageKind::Count:
      ok = ok &&
           init(state(i, 'h'), syntax::makeNode(NodeKind::BoolLit, at, "false"),
                Type(), true);
      break;
    default:
      break;
    }
    if (!ok) {
      popScope();
      return std::nullopt;
    }
  }
  syntax::NodePtr begin = syntax::makeNode(NodeKind::Apply, at);
  begin->add(name(fn("begin")));
  args(begin);
  if (frame)
    begin = syntax::clone(*src);
  R c = genExpr(*keep(std::move(begin)), Type());
  if (!c) {
    popScope();
    return c;
  }
  if (frame)
    debugWalks_[cursor] =
        cat(debugShown(pattern.text).empty() ? "walk" : pattern.text, "$gen");
  // A frame may borrow a slice, so its copy is lent from what it is.
  bind(cursor, c->value, c->type, true)->lenders =
      frame ? lendersOf(*src) : Lenders();
  if (anyCount || frame)
    bind(start, c->value, c->type, false)->lenders =
        frame ? lendersOf(*src) : Lenders();
  if (frame) {
    // What the frame borrows is lent to the walk until the loop ends.
    const size_t walks = walking_.size();
    for (const BindingPtr &lender : lendersOf(*src))
      walking_.emplace_back(lender, src);
    R w = genExpr(whileNode, Type());
    walking_.resize(walks);
    popScope();
    return w;
  }
  walking_.emplace_back(b, src);
  if (other)
    walking_.emplace_back(lookup(other->text), other);
  R w = genExpr(whileNode, Type());
  walking_.pop_back();
  if (other)
    walking_.pop_back();
  popScope();
  return w;
}

R Gen::genFor(const Node &n) {
  Location l = loc(n);
  const Node &pattern = *n.kids[0];
  const Node &iterable = *n.kids[1];
  const Node &stepNode = *n.kids[2];
  const Node &annots = *n.kids[3];
  const Node &body = *n.kids[4];
  if (pattern.kind != NodeKind::PVar)
    return fail(pattern, "a for loop binds a single name for now");
  // `@place(gpu)` makes the loop a placed sequence (ADR 0068, section 9):
  // its spreads become dispatches of one command buffer, and the loop
  // evaluates to `result unit gpu_error`.
  bool onGpu = false;
  if (n.kids.size() > 5)
    for (const syntax::NodePtr &a : n.kids[5]->kids) {
      if (a->text != "place")
        return fail(*a, cat("the attribute @", a->text,
                            " is not supported on a for loop"));
      if (a->kids.size() != 1 || a->kids[0]->kind != NodeKind::Name ||
          a->kids[0]->text != "gpu")
        return fail(*a, "@place takes one device, and only @place(gpu) is "
                        "supported yet");
      onGpu = true;
    }
  if (iterable.kind != NodeKind::Range) {
    if (onGpu || stepNode.kind != NodeKind::None)
      return fail(iterable, "a walk over a container takes no step and "
                            "no @place");
    return genWalk(n);
  }
  auto bounds = genRange(iterable);
  if (!bounds)
    return std::nullopt;
  Type t = bounds->first.type;
  // The bounds may be negative, as in `for i in -3 .. n`: scf.for compares
  // them signed, and `i` reads back in t, so they need no proof that they
  // are not negative (#888).
  Value lb = loopBound(l, bounds->first.value);
  Value ub = loopBound(l, bounds->second.value);
  Value step;
  if (stepNode.kind != NodeKind::None) {
    R s = genExpr(stepNode, t);
    if (!s)
      return s;
    if (!mlir::isa<IntType>(s->type))
      return fail(stepNode,
                  cat("a step must be an integer, found ", typeName(s->type)));
    step = toIndex(loc(stepNode), s->value);
  } else {
    step = create<mlir::arith::ConstantIndexOp>(l, 1);
  }

  std::vector<BindingPtr> vars = carried({&annots, &body});
  // The host runs a placed sequence's body while it encodes the
  // dispatches, before any of them runs, so nothing it computes can be
  // carried from one iteration to the next.
  if (onGpu && !vars.empty())
    return fail(n, cat("a for loop placed on the GPU cannot assign '",
                       vars[0]->name,
                       "', which is declared outside it: its body runs on "
                       "the host before the GPU runs (ADR 0068, section 9)"));
  if (onGpu && stepNode.kind != NodeKind::None)
    return fail(stepNode, "a for loop placed on the GPU steps by one");
  auto forOp = create<mlir::scf::ForOp>(l, lb, ub, step, values(vars));
  if (onGpu) {
    forOp->setAttr("pia.place", b_.getStringAttr("gpu"));
    forOp->setAttr("pia.sequence", b_.getUnitAttr());
  }
  Block *block = forOp.getBody();
  {
    OpBuilder::InsertionGuard guard(b_);
    // Without iteration arguments the builder adds an empty yield; it is
    // rebuilt below with the loop-carried values.
    if (!block->empty() &&
        block->back().hasTrait<mlir::OpTrait::IsTerminator>())
      block->back().erase();
    b_.setInsertionPointToEnd(block);
    pushScope();
    setValues(vars, forOp.getRegionIterArgs());
    Value i = create<FromIndexOp>(loc(pattern), t, forOp.getInductionVar());
    if (!checkFresh(pattern.text, pattern.loc)) {
      popScope();
      return std::nullopt;
    }
    bind(pattern.text, i, t, false);
    debugName(i, pattern.text, t);
    debugIndex(mlir::cast<mlir::BlockArgument>(forOp.getInductionVar()), i);
    keepSides();
    bool ok = keepSealed(vars) && genLoopAnnots(annots);
    if (ok)
      countIteration(l);
    if (ok)
      enterLoop(l, body);
    LoopScope inLoop(frames_);
    Deeper deeper(loopDepth_);
    Addresses here(addresses_, addresses_);
    DebugRegion region(debugRegion_, &body);
    R r = ok ? genExpr(body, Type()) : std::nullopt;
    if (r && !checkLoopMoves())
      r = std::nullopt;
    if (r && !mustUse(*r, body))
      r = std::nullopt;
    if (r)
      create<mlir::scf::YieldOp>(l, values(vars));
    popScope();
    if (!r)
      return r;
  }
  setValues(vars, forOp.getResults());
  if (!onGpu)
    return unit();
  // The loop is proved as written, so its invariants hold after it on the
  // CPU. On the GPU they hold only if the run succeeded: a failed run may
  // leave every buffer the loop writes part written (ADR 0068, section 5),
  // so each of those is forgotten unless the status is 0.
  pushScope();
  Value gpuOk = gpuStatus(n);
  if (!gpuOk) {
    popScope();
    return std::nullopt;
  }
  std::set<std::string> written;
  collectWrittenBuffers(body, written);
  for (const std::string &name : written) {
    BindingPtr wb = lookup(name);
    if (!wb || !elementType(wb->type))
      continue;
    auto h = create<contract::HavocOthersOp>(l, wb->value, gpuOk, Value(),
                                             Value(), Value(), Value());
    h->setAttr("pia.unless_ok", b_.getUnitAttr());
  }
  R r = gpuItem(n, "__pia_gpu_result", true);
  popScope();
  return r;
}

} // namespace pia::irgen
