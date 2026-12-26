// Gen's methods for drops and regions.
#include "irgen/Gen.h"

namespace pia::irgen {

// A `drop` runs where nothing could take an error, so one that returns a
// `result` is an error here rather than a function no exit calls (ADR
// 0028): a value whose release can fail is @linear, and `defer?`
// releases it.
void Gen::checkDrops() {
  for (const sema::FuncSig *f : overloadSet("drop")) {
    if (!f->item || !fromModule(*f->item).empty())
      continue;
    std::vector<const Node *> ps = valueParamsOf(*f);
    if (ps.size() != 1 || ps[0]->kids.empty() ||
        ps[0]->kids[0]->kind != NodeKind::Annot ||
        !sema::hasModifier(ps[0]->kids[0]->kids[0]->text, "moved"))
      continue;
    const Node *ret = retAnnotOf(*f);
    bool fails =
        f->result ? isResultType(f->result)
                  : ret && firstNode(*ret, [](const Node &n) {
                      return n.kind == NodeKind::TypeName && n.text == "result";
                    });
    if (fails)
      diags_.error(f->item->loc,
                   "a 'drop' cannot fail, since it runs at exits where "
                   "nothing could take its error; return unit, or mark the "
                   "type @linear and release it with 'defer?'");
  }
}

// The name to call to drop a `t`, or nothing. A type of another module,
// `Pia.Mem.Box.box<u8>`, is dropped by that module's drop, as an
// importer would not otherwise see it.
std::string Gen::dropFor(Type t) {
  if (!t || copied(t))
    return "";
  // One that uses state and is entered from outside the module: its old
  // name is the entry, which binds the state's globals itself, so what it
  // changes would not be seen here (#1846).
  std::string stateful = cat(sema::kStatefulPrefix, "drop");
  if (meetsDrop(overloadSet(stateful), t))
    return stateful;
  if (meetsDrop(overloadSet("drop"), t))
    return "drop";
  std::string from = moduleOf(t);
  if (!from.empty() && meetsDrop(overloadSet(cat(from, ".drop")), t))
    return cat(from, ".drop");
  return "";
}

// The module that defines the record `t`, from its name: "Pia.Mem.Box"
// for `Pia.Mem.Box.box<u8>`, or nothing for one of this program.
std::string Gen::moduleOf(Type t) {
  auto rec = mlir::dyn_cast<RecordType>(t);
  if (!rec)
    return "";
  llvm::StringRef name = rec.getName();
  name = name.take_until([](char c) { return c == '<'; });
  size_t dot = name.rfind('.');
  return dot == llvm::StringRef::npos ? "" : name.take_front(dot).str();
}

bool Gen::meetsDrop(const std::vector<sema::FuncSig *> &set, Type t) {
  for (const sema::FuncSig *f : set)
    if (!f->isGeneric() && writtenParams(*f) == 1 && f->params[0].type == t &&
        sema::hasModifier(f->params[0].modifiers, "moved") && f->result &&
        isUnit(f->result))
      return true;
  for (sema::FuncSig *f : set) {
    if (!f->isGeneric())
      continue;
    std::vector<const Node *> ps = valueParamsOf(*f);
    if (ps.size() != 1 || ps[0]->kids.empty() ||
        ps[0]->kids[0]->kind != NodeKind::Annot ||
        !sema::hasModifier(ps[0]->kids[0]->kids[0]->text, "moved"))
      continue;
    std::map<std::string, Type> bound;
    if (!types_.unify(*ps[0]->kids[0], t, f->typeParams, bound))
      continue;
    if (genericMeeting(*f, {t}, {ps[0]->kids[0]->kids[0]->text},
                       types_.unitType()))
      return true;
  }
  return false;
}

bool Gen::needsDrop(const BindingPtr &b) {
  // A ref's `drop` only ends its loan where the reader can see it, so it
  // is called only when written: an implicit one at the end of its scope
  // would keep the loan alive to there.
  return !contract_ && !ghost_ && !internalName(b->name) &&
         b->type != dropping_ && !isRefType(b->type) && b->refMode.empty() &&
         !b->borrowedPart && (hasDrop(b->type) || dropsFields(b->type));
}

// Whether a `t` with no drop of its own holds a field that has one, in
// it or in a record field of it: such a value is dropped by dropping
// those fields (ADR 0072, section 3), so it owns them as a value with a
// drop does (#1241). A variant holds the payload of its constructor
// (#1703). A @linear value is consumed instead.
bool Gen::dropsFields(Type t) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt || copied(t) || hasDrop(t) || isLinear(t) || isRefType(t))
    return false;
  for (auto [j, ft] : llvm::enumerate(rt.getFieldTypes()))
    if (!rt.isSpecField(j) && !rt.isLentField(j) &&
        (hasDrop(ft) || dropsFields(ft)))
      return true;
  return false;
}

// The paths of the fields `dropsFields` finds in `t`, in declaration
// order, depth first, as the drop walk visits them (ADR 0072). A field
// that is a variant is one place, whose tag its drop reads.
void Gen::droppedFields(Type t, std::vector<std::string> &path,
                        std::vector<std::vector<std::string>> &out) {
  auto rt = mlir::cast<RecordType>(t);
  for (auto [j, name] : llvm::enumerate(rt.getFieldNames())) {
    Type ft = rt.getFieldTypes()[j];
    if (rt.isSpecField(j) || rt.isLentField(j))
      continue;
    path.push_back(name.getValue().str());
    if (hasDrop(ft) || (dropsFields(ft) && types_.isVariant(ft)))
      out.push_back(path);
    else if (dropsFields(ft))
      droppedFields(ft, path, out);
    path.pop_back();
  }
}

const Node *Gen::keep(syntax::NodePtr n) {
  const Node *p = n.get();
  matchTrees_.push_back(std::move(n)); // diagnostics may point into it
  return p;
}

R Gen::genRegion(const Node &n, Type expected) {
  auto sl = mlir::dyn_cast_or_null<SliceType>(expected);
  if (!sl)
    return fail(n, "internal error: a region needs a slice type");
  auto lit = sema::parseIntLiteral(n.kids[1]->text);
  if (!lit || !lit->suffix.empty() || lit->value.getActiveBits() > 63)
    return fail(*n.kids[1], "an arena's size must be an integer literal "
                            "without a suffix, as in 'with_arena 256 ...'");
  uint64_t size = lit->value.getZExtValue();
  if (size > kMaxRegion)
    return fail(*n.kids[1], cat("an arena lives on the stack, so it can hold "
                                "at most ",
                                kMaxRegion, " bytes for now"));
  lentTypes_.insert(sl.getAsOpaquePointer());
  auto t = ArrayType::get(&ctx_, size, sl.getElementType());
  return TV{create<RegionOp>(loc(n), t), t};
}

// The same for any place of type `t`, such as a field.
const Node &Gen::dropNode(syntax::NodePtr place, Type t) {
  syntax::SourceLoc at = place->loc;
  // `drop place`, or for a variant with no drop of its own, `#walk
  // place`, which drops the payload it holds (dropPlace).
  auto dropCall = [&](syntax::NodePtr of, Type ot) {
    std::string fn = dropFor(ot);
    auto call = syntax::makeNode(NodeKind::Apply, at);
    call->flags = "drop";
    call->add(syntax::makeNode(NodeKind::Name, at, fn.empty() ? "#walk" : fn));
    call->add(std::move(of));
    return call;
  };
  if (hasDrop(t) || types_.isVariant(t))
    return *keep(dropCall(std::move(place), t));
  std::vector<std::string> path;
  std::vector<std::vector<std::string>> fields;
  droppedFields(t, path, fields);
  auto seq = syntax::makeNode(NodeKind::Sequence, at);
  for (const std::vector<std::string> &f : fields) {
    syntax::NodePtr part = syntax::clone(*place);
    Type ft = t;
    for (const std::string &x : f) {
      auto rt = mlir::cast<RecordType>(ft);
      ft = rt.getFieldTypes()[*rt.fieldIndex(x)];
      auto fld = syntax::makeNode(NodeKind::Field, at, x);
      fld->add(std::move(part));
      part = std::move(fld);
    }
    seq->add(dropCall(std::move(part), ft));
  }
  if (seq->kids.size() == 1)
    return *keep(std::move(seq->kids[0]));
  return *keep(std::move(seq));
}

// Drops the value `v` of a temporary, whose last use has passed (#1708).
bool Gen::dropTemporary(const TV &v, syntax::SourceLoc at) {
  pushScope();
  BindingPtr b = bind(ownedName(), v.value, v.type, false);
  bool ok = !needsDrop(b) || genExpr(dropNode(b, at), unitType());
  popScope();
  return ok;
}

// Whether `n` is the empty box that the `take` and `consume` of a box
// over a concept leave behind (Boxes.cpp): they have just moved the
// object out, so the assignment writes over nothing.
bool Gen::emptiesBox(const Node &n) {
  if (n.kind != NodeKind::Apply || n.kids[0]->kind != NodeKind::Name)
    return false;
  for (const sema::FuncSig *f : overloadSet(n.kids[0]->text))
    if (f->item && boxOp(*f->item).kind == BoxOp::Empty)
      return true;
  return false;
}

// What the field `path` of `b` holds, or `b` itself for no path.
Value Gen::valueAt(Location l, const BindingPtr &b,
                   const std::vector<std::string> &path) {
  Value v = b->value;
  for (const std::string &f : path) {
    auto rt = mlir::cast<RecordType>(v.getType());
    v = create<FieldOp>(l, rt.getFieldTypes()[*rt.fieldIndex(f)], v,
                        b_.getStringAttr(f));
  }
  return v;
}

// Drops what the mutable local or parameter `b` holds, or its field
// `field`, before an assignment writes over it (#1709). A borrowed
// parameter that is `mutable` is a copy whose value its caller still owns,
// and what was moved out, or an `out` parameter not assigned yet, is not
// there.
bool Gen::dropOverwritten(const BindingPtr &b, const Node &place, Type t) {
  if (writingBack_ || contract_ || ghost_ || !needsDrop(b) || !droppable(t) ||
      (b->isParam && !sema::hasModifier(b->modifiers, "moved") &&
       !sema::hasModifier(b->modifiers, "inout") &&
       !sema::hasModifier(b->modifiers, "out")))
    return true;
  if (auto m = moved_.find(b); m != moved_.end()) {
    if (!m->second.maybe)
      return true;
    fail(place, cat("'", b->name,
                    "' is consumed on only some paths to here, so whether "
                    "to drop the value this assignment writes over is "
                    "unknown; consume it on every path, or on none"));
    return false;
  }
  // An `inout` parameter is not the function's to move, but the value it
  // holds is, once another takes its place.
  auto p = parts_.lower_bound({b.get(), ""});
  if (p == parts_.end() || p->first.first != b.get()) {
    std::vector<std::string> path;
    placeOf(place, path);
    return dropTemporary({valueAt(loc(place), b, path), t}, place.loc);
  }
  return genExpr(dropNode(syntax::clone(place), t), unitType()).has_value();
}

// Whether the value `v` of type `t` holds nothing @linear, as a bool the
// verifier can prove: a variant holds none while its constructor has no
// @linear payload. Null for a type whose every value is @linear.
Value Gen::holdsNoLinear(Location l, Value v, Type t) {
  auto constant = [&](bool b) -> Value {
    return create<ConstantOp>(l, boolType(), b_.getBoolAttr(b));
  };
  if (!isLinear(t))
    return constant(true);
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || markedLinear(t))
    return nullptr;
  Value all;
  auto also = [&](Value c) {
    all = all ? create<mlir::arith::AndIOp>(l, all, c).getResult() : c;
  };
  if (types_.isVariant(t)) {
    Type tt = rt.getFieldTypes()[*rt.fieldIndex("tag")];
    Value tag = create<FieldOp>(l, tt, v, b_.getStringAttr("tag"));
    for (const sema::Ctor *c : types_.ctorsOf(t)) {
      if (!c->payload || !isLinear(c->payload))
        continue;
      Value k =
          create<ConstantOp>(l, tt,
                             b_.getIntegerAttr(b_.getIntegerType(kWidth),
                                               llvm::APInt(kWidth, c->tag)));
      Value other = cmp(l, CmpPredicate::ne, tag, k);
      if (Value inner = holdsNoLinear(
              l, create<FieldOp>(l, c->payload, v, b_.getStringAttr(c->name)),
              c->payload))
        other = create<mlir::arith::OrIOp>(l, other, inner);
      also(other);
    }
    return all;
  }
  for (auto [j, name] : llvm::enumerate(rt.getFieldNames())) {
    Type ft = rt.getFieldTypes()[j];
    if (rt.isLentField(j) || !isLinear(ft))
      continue;
    Value c = holdsNoLinear(l, create<FieldOp>(l, ft, v, name), ft);
    if (!c)
      return nullptr;
    also(c);
  }
  return all;
}

// Adds to `claim` that `v`, the part of `b` at `path`, holds nothing
// @linear that was not moved out. False, with an error at `place`, where
// it always does.
bool Gen::noLinearLeft(const BindingPtr &b, const Node &place, Value v, Type t,
                       std::vector<std::string> &path, Value &claim) {
  if (!isLinear(t) || partsConsumed(b, t, path))
    return true;
  auto rt = mlir::dyn_cast<RecordType>(t);
  Location l = loc(place);
  // Some part of it was moved out: what is left is told field by field.
  if (rt && !types_.isVariant(t) && !markedLinear(t)) {
    for (auto [j, name] : llvm::enumerate(rt.getFieldNames())) {
      Type ft = rt.getFieldTypes()[j];
      if (rt.isLentField(j) || !isLinear(ft))
        continue;
      path.push_back(name.getValue().str());
      bool ok = noLinearLeft(b, place, create<FieldOp>(l, ft, v, name), ft,
                             path, claim);
      path.pop_back();
      if (!ok)
        return false;
    }
    return true;
  }
  std::string whole = spellPath(b->name, path);
  if (auto m = movedPart(b, path, true)) {
    fail(place, cat("'", whole,
                    "' is consumed on only some paths to here, so the "
                    "@linear value this assignment writes over may be lost; "
                    "consume it on every path"));
    return false;
  }
  Value c = holdsNoLinear(l, v, t);
  if (!c) {
    fail(place, cat("'", whole, "' still holds a value of the @linear type ",
                    typeName(t),
                    ", which this assignment would lose; consume it first, by "
                    "passing it as 'moved' or matching it"));
    return false;
  }
  claim = claim ? create<mlir::arith::AndIOp>(l, claim, c).getResult() : c;
  return true;
}

// An assignment over the mutable local or parameter `b`, or its field
// `place`, loses what it holds, so that must be nothing @linear (#1940),
// as a slot of a buffer must have been moved out of before it is filled
// (#1333). Whether a variant holds one is the verifier's to prove.
// Parameters are as for a drop (dropOverwritten).
bool Gen::linearOverwritten(const BindingPtr &b, const Node &place, Type t) {
  if (writingBack_ || contract_ || ghost_ || !isLinear(t) ||
      internalName(b->name) || !b->refMode.empty() || b->borrowedPart ||
      (b->isParam && !sema::hasModifier(b->modifiers, "moved") &&
       !sema::hasModifier(b->modifiers, "inout") &&
       !sema::hasModifier(b->modifiers, "out")))
    return true;
  if (auto m = moved_.find(b); m != moved_.end()) {
    if (!m->second.maybe)
      return true;
    fail(place, cat("'", b->name,
                    "' is consumed on only some paths to here, so the "
                    "@linear value this assignment writes over may be lost; "
                    "consume it on every path"));
    return false;
  }
  std::vector<std::string> path;
  placeOf(place, path);
  Value old = valueAt(loc(place), b, path);
  Value claim;
  if (!noLinearLeft(b, place, old, t, path, claim))
    return false;
  if (claim) {
    auto o = create<contract::ObligationOp>(
        loc(place), contract::ObligationKind::emptyslot, claim);
    o->setAttr("pia.claim",
               b_.getStringAttr(cat("'", spellPath(b->name, path),
                                    "', written over here, holds no "
                                    "@linear value")));
  }
  return true;
}

// Whether a call gives the place passed as `p` a whole new value of a
// type with one owner: an `out` parameter, which the callee starts with
// nothing in (#1953).
bool Gen::ownsPlace(const sema::Param &p) {
  return sema::hasModifier(p.modifiers, "out") && !p.spec && owning(p.type) &&
         !mlir::isa<ArrayType, SliceType>(p.type);
}

// The argument `a`, passed as `p`. One for an `out` parameter is not
// read, so its place may have been moved out of.
R Gen::genArgument(const Node &a, const sema::Param &p, Type expected) {
  std::vector<std::string> path;
  BindingPtr b;
  if (sema::hasModifier(p.modifiers, "out") && !p.spec && !contract_ && !ghost_)
    b = placeOf(a, path);
  if (!b)
    return genExpr(a, expected);
  if (!path.empty()) {
    auto it = parts_.find({b.get(), llvm::join(path, ".")});
    b = it == parts_.end() ? nullptr : it->second;
  }
  auto m = b ? moved_.find(b) : moved_.end();
  if (m == moved_.end())
    return genExpr(a, expected);
  Move was = m->second;
  moved_.erase(m);
  R r = genExpr(a, expected);
  moved_[b] = was;
  return r;
}

// A call of `sig` writes over what each `out` argument holds, as an
// assignment does, and each then holds a value again (#1953).
bool Gen::writeOverArguments(const sema::FuncSig &sig,
                             const std::vector<const Node *> &args) {
  if (contract_ || ghost_)
    return true;
  for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i) {
    const sema::Param &p = sig.params[i];
    std::vector<std::string> path;
    BindingPtr b = ownsPlace(p) ? placeOf(*args[i], path) : nullptr;
    if (!b)
      continue;
    // The old value ends before the call, so nothing else may lend it.
    for (size_t j = 0; j < sig.params.size() && j < args.size(); ++j)
      if (j != i && rootOf(*args[j]) == b && !copied(sig.params[j].type) &&
          !sema::hasModifier(sig.params[j].modifiers, "moved") &&
          !ownsPlace(sig.params[j]))
        return fail(*args[j],
                    cat("'", spellPath(b->name, path), "' is passed to '",
                        p.name, "' of '", sig.name,
                        "', which is 'out' and makes it anew, so it cannot "
                        "be lent to '",
                        sig.params[j].name, "' for the same call"))
            .has_value();
    if (!linearOverwritten(b, *args[i], p.type) ||
        !dropOverwritten(b, *args[i], p.type))
      return false;
    if (path.empty())
      moved_.erase(b);
    std::string key = llvm::join(path, ".");
    for (auto it = parts_.lower_bound({b.get(), key});
         it != parts_.end() && it->first.first == b.get() &&
         llvm::StringRef(it->first.second).starts_with(key);
         ++it)
      if (key.empty() || it->first.second.size() == key.size() ||
          it->first.second[key.size()] == '.')
        moved_.erase(it->second);
  }
  return true;
}

// The call an exit's drop makes, `drop place`, or for `#walk place` the
// `match` that takes the variant apart: each arm owns the payload it
// binds, so the end of the arm drops it by its own type (ADR 0072,
// section 2).
R Gen::dropPlace(const Node &call) {
  if (call.kids[0]->text != "#walk")
    return genApply(call, Type());
  const Node &place = *call.kids[1];
  std::vector<std::string> path;
  BindingPtr b = placeOf(place, path);
  if (!b)
    return fail(call, "internal error: a drop of no place");
  Type t = b->type;
  for (const std::string &f : path) {
    auto rt = mlir::cast<RecordType>(t);
    t = rt.getFieldTypes()[*rt.fieldIndex(f)];
  }
  syntax::SourceLoc at = call.loc;
  auto m = syntax::makeNode(NodeKind::Match, at);
  m->add(syntax::clone(place));
  auto arm = [&](syntax::NodePtr pat) {
    auto a = syntax::makeNode(NodeKind::Arm, at);
    a->add(std::move(pat));
    a->add(syntax::makeNode(NodeKind::Unit, at));
    m->add(std::move(a));
  };
  bool rest = false;
  for (const sema::Ctor *c : types_.ctorsOf(t)) {
    if (!droppable(c->payload)) {
      rest = true;
      continue;
    }
    auto pat = syntax::makeNode(NodeKind::PCtor, at, c->name);
    pat->add(syntax::makeNode(NodeKind::PVar, at, ownedName()));
    arm(std::move(pat));
  }
  if (rest)
    arm(syntax::makeNode(NodeKind::PVar, at, "_"));
  return genExpr(*keep(std::move(m)), unitType());
}

std::string Gen::ownerArrayMessage(Type t) {
  return cat("the elements of ", typeName(t),
             " have one owner each, so the array is only ever a local's own "
             "storage: bind it with a literal or 'zeros', as in 'let xs : "
             "mutable ",
             typeName(t),
             " = [a; b] in', and move its elements in and out one at a time");
}

// Notes that `at` moves an element out of the local array that `place` is, or
// views, or that it turned out only to borrow it.
void Gen::slotTaken(const Node &place, const Node &at, bool taken) {
  if (contract_ || ghost_ || dropsSlots_)
    return;
  for (const BindingPtr &b : storageOf(place))
    if (ownerArray(b->type)) {
      if (taken)
        b->slotsTaken.insert(&at);
      else
        b->slotsTaken.erase(&at);
    }
}

// The end of a scope that owns the array `xs`, `#slots xs`: its slots are
// dropped when nothing moved an element out, and otherwise, or when the
// elements are linear, each must have been moved out of (#1986). Whichever
// it is, the prover knows which slots are full, so a value is neither lost
// nor dropped twice.
R Gen::genSlotsEnd(const Node &n) {
  const Node &name = *n.kids[1];
  BindingPtr b = lookup(name.text);
  if (!b)
    return unit();
  auto arr = mlir::cast<ArrayType>(b->type);
  syntax::SourceLoc at = n.loc;
  auto slot = [&](syntax::NodePtr i) {
    auto e = syntax::makeNode(NodeKind::Index, at);
    e->add(syntax::makeNode(NodeKind::Name, at, name.text));
    e->add(std::move(i));
    return e;
  };
  Type elem = arr.getElementType();
  if (b->slotsTaken.empty() && !isLinear(elem)) {
    dropsSlots_ = true;
    bool ok = true;
    for (uint64_t i = 0; ok && i < arr.getLength(); ++i) {
      const Node &e = *keep(
          slot(syntax::makeNode(NodeKind::IntLit, at, std::to_string(i))));
      R v = genExpr(e, elem);
      ok = v && dropTemporary(*v, at);
    }
    dropsSlots_ = false;
    return ok ? R(unit()) : std::nullopt;
  }
  Location l = loc(n);
  Value all;
  if (arr.getLength() <= 16) {
    for (uint64_t i = 0; i < arr.getLength(); ++i) {
      Value k =
          create<mlir::arith::ConstantIndexOp>(l, static_cast<int64_t>(i));
      Value moved = create<MovedOp>(l, b_.getI1Type(), b->value, k);
      all =
          all ? create<mlir::arith::AndIOp>(l, all, moved).getResult() : moved;
    }
  } else {
    auto q = create<contract::ForallOp>(l, b_.getI1Type());
    OpBuilder::InsertionGuard guard(b_);
    Block *block = b_.createBlock(&q->getRegion(0), {}, {types_.usize()}, {l});
    Value i = block->getArgument(0);
    Value size = create<ConstantOp>(
        l, types_.usize(),
        b_.getIntegerAttr(b_.getIntegerType(kWidth),
                          llvm::APInt(kWidth, arr.getLength())));
    Value moved = create<MovedOp>(l, b_.getI1Type(), b->value, toIndex(l, i));
    create<contract::YieldOp>(
        l, implies(l, cmp(l, CmpPredicate::lt, i, size), moved));
    all = q->getResult(0);
  }
  if (all) {
    auto o = create<contract::ObligationOp>(
        l, contract::ObligationKind::emptyslot, all);
    o->setAttr("pia.claim",
               b_.getStringAttr(cat("every element of '", b->name,
                                    "' was moved out by the end of its "
                                    "scope")));
  }
  return unit();
}

// An exit's drop: nothing where the value was consumed on the way, the
// call where it was not.
R Gen::genDrop(const Node &n) {
  const Node &arg = *n.kids[1];
  if (arg.kind == NodeKind::Field)
    return genFieldDrop(n);
  BindingPtr b = lookup(arg.text);
  if (!b)
    return unit();
  auto m = moved_.find(b);
  // A box over a concept that `take` or `consume` may have emptied is
  // dropped through its descriptor, which does nothing when it is empty.
  if (m != moved_.end() && !(m->second.maybe && m->second.emptied)) {
    if (!m->second.maybe)
      return unit();
    return fail(n, cat("'", arg.text,
                       "' is consumed on only some paths to "
                       "here, so whether to drop it at the end of its scope "
                       "is unknown; consume it on every path, or on none"));
  }
  auto call = syntax::clone(n);
  call->flags.clear();
  const Node &c = *keep(std::move(call));
  if (m == moved_.end())
    return dropPlace(c);
  Move was = m->second;
  moved_.erase(m);
  R r = dropPlace(c);
  moved_[b] = was;
  return r;
}

// An exit's drop of a field, `drop x.b`, for a record with no drop of
// its own (#1241): nothing where `x`, `x.b`, or what holds it, was moved
// on the way, the call where none was.
R Gen::genFieldDrop(const Node &n) {
  const Node &arg = *n.kids[1];
  std::vector<std::string> path;
  BindingPtr b = placeOf(arg, path);
  if (!b)
    return unit();
  std::optional<std::pair<BindingPtr, Move>> part;
  if (auto m = moved_.find(b); m != moved_.end())
    part = std::make_pair(b, m->second);
  else
    part = movedPart(b, path, true);
  std::string field = spellPath(b->name, path);
  if (part) {
    // Moved whole, or with what holds it: there is nothing to drop.
    if (!part->second.maybe &&
        (part->first == b || part->first->name.size() <= field.size()))
      return unit();
    return fail(n, cat("'", field, "' has a 'drop', but ",
                       (part->second.maybe
                            ? cat("'", part->first->name,
                                  "' is moved on only some paths to here, "
                                  "so whether to drop it at the end of '",
                                  b->name,
                                  "''s scope is unknown; move it "
                                  "on every path, or on none")
                            : cat("'", part->first->name,
                                  "' was moved out of it, so it cannot be "
                                  "dropped whole; move '",
                                  field, "' out too, or put the part back"))));
  }
  auto call = syntax::clone(n);
  call->flags.clear();
  const Node &c = *keep(std::move(call));
  // The drop runs at an exit, which the code after it does not follow.
  std::map<BindingPtr, Move> saved = moved_;
  R r = dropPlace(c);
  moved_ = std::move(saved);
  return r;
}

} // namespace pia::irgen
