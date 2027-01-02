// Gen's methods for records, buffers, indexing and assignment.
#include "irgen/Gen.h"

namespace pia::irgen {

bool Gen::writes(const sema::Param &p) {
  return sema::hasModifier(p.modifiers, "out") ||
         sema::hasModifier(p.modifiers, "inout");
}

// Whether a buffer is, or views, read-only constant data.
bool Gen::isConstantData(Value v) {
  while (auto s = v.getDefiningOp<SliceOp>())
    v = s.getBuffer();
  return v.getDefiningOp<ConstArrayOp>() != nullptr ||
         v.getDefiningOp<EmbedOp>() != nullptr;
}

R Gen::emitCall(const Node &n, const sema::FuncSig &sig,
                llvm::ArrayRef<Value> operands) {
  if (costOfTarget_ == &n)
    return emitOneCall(n, sig, operands);
  if (!passSides(n, sig, operands) || !shareStatics(n, sig, /*after=*/false))
    return std::nullopt;
  R out = emitOneCall(n, sig, operands);
  // Evaluating an invariant makes calls of its own.
  llvm::SmallVector<Value> threaded(threadedResults_.begin(),
                                    threadedResults_.end());
  if (out && !shareStatics(n, sig, /*after=*/true))
    return std::nullopt;
  threadedResults_.assign(threaded.begin(), threaded.end());
  return out;
}

// Holds a call, now that the function it means is known, to what was written:
// `wait` on one that may suspend, and on no other. A name may have overloads
// of both kinds, which the types tell apart (#2197).
bool Gen::checkWait(const Node &n, const sema::FuncSig &sig) {
  if (contract_ || ghost_ || !sig.item)
    return true;
  const bool suspends = hasFlag(*sig.item, kSuspends);
  if (hasFlag(n, kUnwaitedCall) && suspends) {
    fail(n, cat("this '", sig.source(),
                "' may suspend, so calling it runs nothing; write 'wait (",
                sig.source(),
                " ...)', or give it a name of its own to run it as a task"));
    return false;
  }
  if (!hasFlag(n, kWaitedCall))
    return true;
  if (!suspends) {
    fail(n,
         cat("this '", sig.source(), "' never waits; call it without 'wait'"));
    return false;
  }
  const std::string from = costSymbol_; // the function being made
  if (from.empty())
    return true;
  waitsOn_[from].insert(sig.name);
  std::set<std::string> seen;
  std::vector<std::string> next{sig.name};
  while (!next.empty()) {
    std::string f = std::move(next.back());
    next.pop_back();
    if (f == from) {
      fail(n, cat("'", sig.source(),
                  "' waits on itself, so its frame would have no fixed size; "
                  "spawn the inner call as a task"));
      return false;
    }
    if (seen.insert(f).second)
      if (auto it = waitsOn_.find(f); it != waitsOn_.end())
        next.insert(next.end(), it->second.begin(), it->second.end());
  }
  return true;
}

R Gen::emitOneCall(const Node &n, const sema::FuncSig &sig,
                   llvm::ArrayRef<Value> operands) {
  // `cost of g x`: the call names g's cost, and g does not run.
  if (costOfTarget_ == &n) {
    costOfTarget_ = nullptr;
    costOfMade_ = true;
    std::optional<Value> v = namedCost(n, sig, costCounter_, operands);
    if (!v)
      return std::nullopt;
    return TV{*v, counterType()};
  }
  if (!checkWait(n, sig))
    return std::nullopt;
  llvm::SmallVector<Type> results;
  if (!isUnit(sig.result))
    results.push_back(sig.result);
  std::vector<size_t> through = threaded(sig);
  for (size_t i : through)
    results.push_back(sig.params[i].type);
  auto call = create<mlir::func::CallOp>(loc(n), sig.name, results, operands);
  if (options_.collect && !costSymbol_.empty()) {
    options_.collect->calls[costSymbol_].insert(sig.name);
    if (saysReenters(sig.item))
      options_.collect->directReenters.insert(sig.name);
    if (const Node *said = resultAttr(sig.item, "changes"))
      for (const syntax::NodePtr &a : said->kids)
        options_.collect->directChanges[sig.name].insert(
            llvm::StringRef(a->text).trim('"').str());
    if (std::set<std::string> given = sidesTaken(sig); !given.empty())
      options_.collect->directChanges[sig.name].insert(given.begin(),
                                                       given.end());
  }
  threadedResults_.clear();
  for (size_t k = 0; k < through.size(); ++k)
    threadedResults_.push_back(
        call.getResult(results.size() - through.size() + k));
  if (unsafeAt_ == &n)
    call->setAttr("pia.unsafe", b_.getUnitAttr());
  // A call a contract makes, such as `g a` in `ensures result = g a`,
  // never runs, so a callee's inferred cost leaves it out, as a cost
  // clause on the function itself does (#1202).
  if (contract_)
    call->setAttr("pia.in_contract", b_.getUnitAttr());
  // Nor does one made for a lemma's argument. Codegen tells it from a call
  // that code makes, which stays whatever reads its result (#2071).
  else if (ghost_ && !(sig.item && hasFlag(*sig.item, "spec")))
    call->setAttr("pia.in_ghost", b_.getUnitAttr());
  // What it is lent stays lent to a task that runs beside this function.
  else if (llvm::any_of(results, [&](Type t) {
             return isConcurrent(t) && !isTaskFrame(t);
           }))
    call->setAttr("pia.lends_on", b_.getUnitAttr());
  if (llvm::StringRef(n.flags).contains(kWaitedCall)) {
    call->setAttr("pia.waited", b_.getUnitAttr());
    mlir::OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPoint(call);
    debugYield(n);
  }
  if (!costs_.empty() && !contract_ && !ghost_ &&
      !countCall(n, sig, operands, call))
    return std::nullopt;
  // A call left open between overloads told apart by their
  // preconditions: the verifier chooses (verify::resolveOverloads).
  if (openCandidates_ && sig.name == openFor_) {
    call->setAttr("pia.overload_candidates", openCandidates_);
    openCandidates_ = {};
  }
  if (isUnit(sig.result))
    return unit();
  return TV{call.getResult(0), sig.result};
}

// Whether a call may store a loan in the argument for `p`: in its new
// value, or, for a buffer, in elements that hold slices (#1716). A
// state's loans are checked where they are stored (ADR 0120).
bool Gen::keepsLoans(const sema::Param &p) {
  if (!writes(p) || !p.type)
    return false;
  return !mlir::isa<ArrayType, SliceType>(p.type) ||
         (!p.isStatic && !p.spec && holdsViews(p.type, /*shared=*/true));
}

// The parameters whose final values a call hands back: `inout` or `out`
// ones that are not buffers. A buffer is written in place; a scalar or a
// record is an SSA value, so the callee returns its new value after its
// result, and the caller rebinds its variable to it.
std::vector<size_t> Gen::threaded(const sema::FuncSig &sig) {
  std::vector<size_t> out;
  for (size_t i = 0; i < sig.params.size(); ++i) {
    const sema::Param &p = sig.params[i];
    if ((sema::hasModifier(p.modifiers, "inout") ||
         sema::hasModifier(p.modifiers, "out")) &&
        p.type && !mlir::isa<ArrayType, SliceType>(p.type))
      out.push_back(i);
  }
  return out;
}

// The call of `sig` that an operator on `a` and `c` makes. A function that
// uses module state takes its buffers after the two operands, as a call
// that names it passes them.
R Gen::callOperator(const Node &n, const sema::FuncSig &sig, TV a,
                    const Node &lhsNode, TV c, const Node &rhsNode) {
  ensureStaticParams(sig);
  if (sig.params.size() == 2)
    return emitCall(n, sig, {a.value, c.value});
  std::vector<std::optional<TV>> operands{a, c};
  return genCall(n, sig, {&lhsNode, &rhsNode}, &operands);
}

// `<`, `<=`, `>` and `>=` on records call `lt_<name>` and the rest,
// which `@derive(ord)` makes (ADR 0064, section 4).
R Gen::genRecordOrder(const Node &n, const std::string &op, TV a,
                      const Node &lhsNode, TV c, const Node &rhsNode) {
  auto rt = mlir::dyn_cast<RecordType>(a.type);
  if (!rt || a.type != c.type)
    return fail(n, cat("'", op, "' compares two values of one type, found ",
                       typeName(a.type), " and ", typeName(c.type)));
  std::string name = rt.getName().str();
  const sema::FuncSig *sig = recordOpSig(op, rt);
  if (!sig && secretElsewhere(rt))
    return noSecretOp(n, op, rt);
  if (!sig)
    return fail(n, cat("'", op, "' is not defined on ", name,
                       "; add @derive(ord) to '", name, "'"));
  if (writtenParams(*sig) != 2 || sig->params[0].type != a.type ||
      sig->params[1].type != a.type || sig->result != boolType())
    return fail(n, cat("'", recordOpName(op, name), "' must take two ", name,
                       " values and return bool"));
  return callOperator(n, *sig, a, lhsNode, c, rhsNode);
}

// `+` and `-` between two values of a record type, and `*`, `/` and `%`
// of one by its underlying type, call `add_<name>` and the rest, which
// `@derive(add)` and `@derive(scale)` make (ADR 0064, section 4). The
// function's precondition is where overflow is a goal.
R Gen::genRecordArith(const Node &n, const std::string &op, TV a,
                      const Node &lhsNode, TV c, const Node &rhsNode) {
  auto rt = mlir::dyn_cast<RecordType>(a.type);
  if (!rt) {
    std::string other = typeName(c.type);
    return fail(n, cat("'", op, "' is not defined with ", typeName(a.type),
                       " on the left and ", other, " on the right; a ",
                       "derived operator takes the ", other, " first"));
  }
  std::string name = rt.getName().str();
  const sema::FuncSig *sig = recordOpSig(op, rt);
  if (!sig && secretElsewhere(rt))
    return noSecretOp(n, op, rt);
  if (!sig) {
    std::string derive = op == "+" || op == "-"                ? "add"
                         : op == "*" || op == "/" || op == "%" ? "scale"
                                                               : "";
    if (derive.empty())
      return fail(n, cat("'", op, "' is not defined on ", name));
    return fail(n, cat("'", op, "' is not defined on ", name, "; add @derive(",
                       derive, ") to '", name, "'"));
  }
  // An integer goes to the function's integer type as an argument does, such
  // as a shift's amount to `int{0..31}`.
  if (writtenParams(*sig) == 2 && mlir::isa<IntType>(c.type) &&
      mlir::isa_and_nonnull<IntType>(sig->params[1].type)) {
    R fits = coerce(c, sig->params[1].type, rhsNode);
    if (!fits)
      return fits;
    c = *fits;
  }
  if (writtenParams(*sig) != 2 || sig->params[0].type != a.type ||
      sig->params[1].type != c.type)
    return fail(n, cat("'", op, "' on ", name, " takes ",
                       (writtenParams(*sig) == 2 ? typeName(sig->params[1].type)
                                                 : std::string("one value")),
                       " on the right, found ", typeName(c.type)));
  return callOperator(n, *sig, a, lhsNode, c, rhsNode);
}

// `=` and `<>` on records call `eq_<name>`, which `@derive(eq)` makes.
R Gen::genRecordEq(const Node &n, const std::string &op, TV a,
                   const Node &lhsNode, TV c, const Node &rhsNode) {
  if (op != "=" && op != "<>")
    return genRecordOrder(n, op, a, lhsNode, c, rhsNode);
  auto rt = mlir::dyn_cast<RecordType>(a.type);
  if (!rt || a.type != c.type)
    return fail(n, cat("'", op,
                       "' compares two values of one record type, "
                       "found ",
                       typeName(a.type), " and ", typeName(c.type)));
  std::string name = rt.getName().str();
  auto it = sigs_.find(cat("eq_", name));
  // In a contract, `=` without an `eq_` is equality of the values
  // themselves, which every type has: a generic contract that compares
  // values of a type parameter means the same in each instance as at the
  // definition, where it was accepted.
  if (it == sigs_.end() && contract_) {
    Location l = loc(n);
    bool frame = n.flags == "state_frame";
    const Node *outer = eqNode_;
    eqNode_ = &n;
    Value eq = sameValue(l, a.value, c.value, a.type, frame);
    eqNode_ = outer;
    // A state's frame, `s = old s` (sema::rewriteState), says nothing of
    // a field that has no equality here.
    if (!eq && frame)
      return TV{boolConst(l, true), boolType()};
    if (!eq)
      return fail(n, cat("comparing values of type ", name, " with '", op,
                         "' in a contract is not supported yet: a field's "
                         "type has no equality there"));
    if (op == "<>")
      eq = create<mlir::arith::XOrIOp>(l, eq, boolConst(l, true));
    return TV{eq, boolType()};
  }
  if (it == sigs_.end() && secretElsewhere(rt))
    return noSecretOp(n, op, rt);
  if (it == sigs_.end())
    return fail(n, cat("comparing records of type ", name, " with '", op,
                       "' needs 'eq_", name, "'; add @derive(eq) to '", name,
                       "'"));
  const sema::FuncSig &sig = it->second;
  if (writtenParams(sig) != 2 || sig.params[0].type != a.type ||
      sig.params[1].type != a.type || sig.result != boolType())
    return fail(n, cat("'eq_", name, "' must take two ", name,
                       " values and return bool"));
  R eq = callOperator(n, sig, a, lhsNode, c, rhsNode);
  if (!eq || op == "=")
    return eq;
  Location l = loc(n);
  Value v = create<mlir::arith::XOrIOp>(l, eq->value, boolConst(l, true));
  return TV{v, boolType()};
}

// `=` on two arrays or slices in a contract: the same length and the
// same element at every index, as
// `len a = len b && forall (k in 0..len a). a.[k] = b.[k]`.
R Gen::genBufferEq(const Node &n, const std::string &op, TV a, TV c) {
  syntax::SourceLoc at = n.loc;
  unsigned k = matchCounter_++;
  std::string an = cat("#eqa", k), cn = cat("#eqb", k), kn = cat("#eqk", k);
  auto name = [&](const std::string &s) {
    return syntax::makeNode(NodeKind::Name, at, s);
  };
  auto len = [&](const std::string &s) {
    auto app = syntax::makeNode(NodeKind::Apply, at);
    app->add(name("len"));
    app->add(name(s));
    return app;
  };
  auto index = [&](const std::string &s) {
    auto ix = syntax::makeNode(NodeKind::Index, at);
    ix->add(name(s));
    ix->add(name(kn));
    return ix;
  };
  auto range = syntax::makeNode(NodeKind::Range, at);
  range->add(syntax::makeNode(NodeKind::IntLit, at, "0"));
  range->add(len(an));
  auto binder = syntax::makeNode(NodeKind::RangeBinder, at, kn);
  binder->add(std::move(range));
  auto same = syntax::makeNode(NodeKind::Binary, at, "=");
  same->flags = same_ ? kSameValue : "";
  same->add(index(an));
  same->add(index(cn));
  auto all = syntax::makeNode(NodeKind::Quantifier, at, "forall");
  all->add(std::move(binder));
  all->add(std::move(same));
  syntax::NodePtr pred = std::move(all);
  if (mlir::isa<SliceType>(a.type)) {
    auto lens = syntax::makeNode(NodeKind::Binary, at, "=");
    lens->add(len(an));
    lens->add(len(cn));
    auto both = syntax::makeNode(NodeKind::Binary, at, "&&");
    both->add(std::move(lens));
    both->add(std::move(pred));
    pred = std::move(both);
  }
  const Node &ref = *pred;
  matchTrees_.push_back(std::move(pred));
  pushScope();
  bind(an, a.value, a.type, false);
  bind(cn, c.value, c.type, false);
  R r = genExpr(ref, boolType());
  popScope();
  if (!r || op == "=")
    return r;
  Location l = loc(n);
  return TV{create<mlir::arith::XOrIOp>(l, r->value, boolConst(l, true)),
            boolType()};
}

// Whether `=` or `<>` at `n`, on two values of type `t`, asks if they are
// one value, bit for bit, whatever equality `t` has. In a contract it does
// where the generic that holds it compares values of a type parameter, whose
// proof takes it as equality in the parameter's sort: at f32, IEEE's
// equality, false on a NaN and true of 0.0 and -0.0, is another relation,
// and so may be a record's own `eq_` (#2191). The generic's definition
// check, which comes before its instances, says which nodes these are. So
// does the frame of a state that is left alone.
bool Gen::meansSame(const Node &n, Type t) {
  if (!contract_)
    return false;
  auto eqOf = [&](Type of) -> const sema::FuncSig * {
    auto r = mlir::dyn_cast<RecordType>(of);
    auto it = r ? sigs_.find(cat("eq_", r.getName().str())) : sigs_.end();
    return it == sigs_.end() ? nullptr : &it->second;
  };
  if (n.flags != kSameValue && n.flags != "state_frame") {
    if (checking_ && mentionsStandIn(t) && !eqOf(t))
      sameNodes_.insert(n.id);
    if (!n.id || !sameNodes_.contains(n.id))
      return false;
  }
  // Everywhere else the type's own equality is this relation. A buffer's
  // is its elements'.
  Type of = t;
  while (mlir::isa<ArrayType, SliceType>(of))
    of = elementType(of);
  const sema::FuncSig *eq = eqOf(of);
  return holdsFloat(t) || (eq && !isStructuralEq(*eq));
}

// Whether a value of type `t` holds a float.
bool Gen::holdsFloat(Type t) {
  if (isFloat(t))
    return true;
  if (auto r = mlir::dyn_cast<RecordType>(t))
    return llvm::any_of(r.getFieldTypes(),
                        [&](Type f) { return holdsFloat(f); });
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return holdsFloat(a.getElementType());
  if (auto sl = mlir::dyn_cast<SliceType>(t))
    return holdsFloat(sl.getElementType());
  return false;
}

// Whether `a` and `b` are one value (meansSame), or null for a type some
// part of which cannot be compared so.
Value Gen::genSame(const Node &n, TV a, TV b) {
  llvm::SaveAndRestore<bool> same(same_, true);
  llvm::SaveAndRestore<const Node *> outer(eqNode_, &n);
  bool frame = n.flags == "state_frame";
  if (mlir::isa<ArrayType, SliceType>(a.type)) {
    R r = genBufferEq(n, "=", a, b);
    return r ? r->value : Value();
  }
  Value eq = sameValue(loc(n), a.value, b.value, a.type, frame);
  return !eq && frame ? boolConst(loc(n), true) : eq;
}

Value Gen::sameValue(Location l, Value a, Value b, Type t, bool frame) {
  // A type parameter's stand-in has no fields, so field by field it would
  // always equal itself: in a generic's proof its values are equal only
  // when they are the same element of its sort (ADR 0043).
  if (checking_ && standIns_.contains(t))
    return standInEq(l, a, b, t);
  if (mlir::isa<IntType>(t))
    return cmp(l, CmpPredicate::eq, a, b);
  if (isFloat(t) && same_) {
    Type bits = bitsOf(t);
    return cmp(l, CmpPredicate::eq, create<ToBitsOp>(l, bits, a),
               create<ToBitsOp>(l, bits, b));
  }
  if (isFloat(t)) {
    auto eq =
        create<mlir::arith::CmpFOp>(l, mlir::arith::CmpFPredicate::OEQ, a, b);
    eq->setAttr("pia.in_contract", b_.getUnitAttr());
    return eq;
  }
  if (mlir::isa<UnboundedIntType, RealType, SortType, NamesType>(t))
    return create<ExactCmpOp>(l, b_.getI1Type(),
                              CmpPredicateAttr::get(&ctx_, CmpPredicate::eq), a,
                              b);
  if (isBool(t))
    return create<mlir::arith::CmpIOp>(l, mlir::arith::CmpIPredicate::eq, a, b);
  if (mlir::isa<RecType>(t))
    return create<RecEqOp>(l, a, b);
  // A buffer field, such as a short string's bytes or a lease's slot
  // (#1325), in a contract's `=` on its record: the same length and
  // elements, as `=` on two buffers is there.
  if (mlir::isa<ArrayType, SliceType>(t) && eqNode_ && !frame) {
    R r = genBufferEq(*eqNode_, "=", TV{a, t}, TV{b, t});
    return r ? r->value : Value();
  }
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt)
    return Value();
  auto field = [&](Value v, llvm::StringRef name, Type ft) -> Value {
    return create<FieldOp>(l, ft, v, b_.getStringAttr(name));
  };
  if (types_.isVariant(t)) {
    Type tt = rt.getFieldTypes()[*rt.fieldIndex("tag")];
    Value ta = field(a, "tag", tt), tb = field(b, "tag", tt);
    Value all = cmp(l, CmpPredicate::eq, ta, tb);
    for (const sema::Ctor *c : types_.ctorsOf(t)) {
      if (!c->payload)
        continue;
      Value same = sameValue(l, field(a, c->name, c->payload),
                             field(b, c->name, c->payload), c->payload, frame);
      if (!same && frame)
        same = boolConst(l, true);
      if (!same)
        return Value();
      Value k =
          create<ConstantOp>(l, tt,
                             b_.getIntegerAttr(b_.getIntegerType(kWidth),
                                               llvm::APInt(kWidth, c->tag)));
      Value holds = cmp(l, CmpPredicate::eq, ta, k);
      all = create<mlir::arith::AndIOp>(l, all, implies(l, holds, same));
    }
    return all;
  }
  Value all = boolConst(l, true);
  for (auto [name, ft] : llvm::zip(rt.getFieldNames(), rt.getFieldTypes())) {
    Value same = sameValue(l, field(a, name.getValue(), ft),
                           field(b, name.getValue(), ft), ft, frame);
    if (!same && frame)
      continue;
    if (!same)
      return Value();
    all = create<mlir::arith::AndIOp>(l, all, same);
  }
  return all;
}

Type Gen::elementType(Type buffer) {
  if (auto a = mlir::dyn_cast<ArrayType>(buffer))
    return a.getElementType();
  if (auto s = mlir::dyn_cast<SliceType>(buffer))
    return s.getElementType();
  return {};
}

// The index of `xs.[i]`, as an `index` value.
std::optional<Value> Gen::genIndexValue(const Node &index) {
  if (index.kind == NodeKind::Range) {
    fail(index, "a slice 'xs.[a .. b]' is a view to read or pass on; "
                "write through one inside a function that takes it 'out'");
    return std::nullopt;
  }
  R i = genExpr(index, types_.usize());
  if (!i)
    return std::nullopt;
  if (!mlir::isa<IntType>(i->type)) {
    fail(index, cat("an index must be an integer, found ", typeName(i->type)));
    return std::nullopt;
  }
  return toIndex(loc(index), i->value);
}

// `Pia.Mem.Map.ref<v>`: the proxy a container's `index` lends for one
// of its values (ADR 0103, section 4).
bool Gen::isRefType(Type t) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt)
    return false;
  llvm::StringRef name = rt.getName();
  return name == "Pia.Mem.Map.ref" || name.starts_with("Pia.Mem.Map.ref<");
}

// `Pia.Mem.Map.spot`: where a container's `entry m k ?` found k, or made
// room for it (ADR 0103, "Upsert with entry").
bool Gen::isSpotType(Type t) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  return rt && rt.getName() == "Pia.Mem.Map.spot";
}

// A spot bound here from `entry m k ?`, which reads and writes through
// its container.
BindingPtr Gen::boundSpot(const Node &at, Type t) {
  if (!isSpotType(t) || at.kind != NodeKind::Name || !at.flags.empty())
    return nullptr;
  BindingPtr b = lookup(at.text);
  return b && b->refMap ? b : nullptr;
}

// `m` and `k` when `n` is `entry m k ?`, `insert m k v ?`, or either
// through a path such as `M.entry m k ?`: both give k's spot, which
// `e <- v` writes with `put_at`. By the time a `let` binds it, genTry
// has replaced the `?` with the payload of its hidden result,
// `#payload #tryN Ok`.
std::optional<std::pair<const Node *, const Node *>>
Gen::entryCall(const Node &n) {
  const Node *t = &n;
  if (n.kind == NodeKind::Apply && n.kids.size() == 3 &&
      n.kids[0]->text == "#payload" && n.kids[2]->text == "Ok")
    if (auto it = tryNodes_.find(n.kids[1]->text); it != tryNodes_.end())
      t = it->second;
  if (t->kind != NodeKind::Try || t->kids.empty())
    return std::nullopt;
  const Node &call = *t->kids[0];
  if (call.kind != NodeKind::Apply ||
      (call.kids.size() != 3 && call.kids.size() != 4))
    return std::nullopt;
  // `entry`, or a path to it such as `Pia.Mem.HashMap.entry`: one
  // dotted name once resolved, or fields of a name before. A map's
  // `insert` takes the value too; a set's, with none, gives a bool.
  const Node *fn = call.kids[0].get();
  llvm::StringRef name = fn->text;
  llvm::StringRef want = call.kids.size() == 3 ? "entry" : "insert";
  // `insert_by m w y ?` searches by a borrowed form of the key and
  // leaves the key it found or made in the spot's slot, so its spot is
  // read and written by its own module's `read_by` and `put_at_by`,
  // which take w (ADR 0114, section 3).
  bool by = call.kids.size() == 4 &&
            (name == "insert_by" || name.ends_with(".insert_by"));
  if (!(by || name == want || name.ends_with(("." + want).str())) ||
      !fn->flags.empty())
    return std::nullopt;
  while (fn->kind == NodeKind::Field && fn->kids.size() == 1)
    fn = fn->kids[0].get();
  if (fn->kind != NodeKind::Name)
    return std::nullopt;
  if (by) {
    size_t dot = name.rfind('.');
    spotsBy_[call.kids[2].get()] =
        dot == llvm::StringRef::npos ? "" : name.substr(0, dot + 1).str();
  }
  return std::make_pair(call.kids[1].get(), call.kids[2].get());
}

// Which call made the spot that entryCall found in `n`, for an error to
// name: "entry" or "insert", or with `whole`, "entry m k" or
// "insert m k v".
std::string Gen::spotMaker(const Node &n, bool whole) {
  if (n.kind == NodeKind::Field) // element 0 of an insert's tuple
    return whole ? "insert m k v" : "insert";
  const Node *t = &n;
  if (n.kind == NodeKind::Apply && n.kids.size() == 3 &&
      n.kids[0]->text == "#payload")
    if (auto it = tryNodes_.find(n.kids[1]->text); it != tryNodes_.end())
      t = it->second;
  if (t->kind == NodeKind::Try && !t->kids.empty() &&
      t->kids[0]->kids.size() == 4)
    return whole ? "insert m k v" : "insert";
  return whole ? "entry m k" : "entry";
}

// The value a ref lends: its slot's one cell, which the type's invariant
// keeps in bounds. A ref reads through wherever a value is wanted. A ref
// bound here from `m.[k]` is read with the container's `read m k r.at`
// instead, whose contract ties the value to the container's model; a
// slot's elements are not tied to it (ADR 0103, section 3).
R Gen::readRef(const Node &at, const TV &r) {
  if (at.kind == NodeKind::Name && at.flags.empty())
    if (BindingPtr b = lookup(at.text); b && b->refMap) {
      BindingPtr m = lookup(b->refMap->text);
      std::string from = m ? moduleOf(m->type) : "";
      std::string fn = from.empty() ? "read" : cat(from, ".read");
      if (auto by = spotsBy_.find(b->refKey); by != spotsBy_.end())
        fn = cat(by->second, "read_by");
      if (m && !overloadSet(fn).empty()) {
        syntax::NodePtr pos = syntax::makeNode(NodeKind::Field, at.loc, "at");
        pos->add(syntax::makeNode(NodeKind::Name, at.loc, b->name));
        const Node &posNode = *keep(std::move(pos));
        return genExpr(synthCall(at, fn, {b->refMap, b->refKey, &posNode}),
                       Type());
      }
    }
  // A spot has no slot of its own to read: only its container's `read`
  // reads through it.
  if (!isRefType(r.type))
    return fail(at, cat("'", at.text,
                        "' is a spot, and its container has no 'read' to "
                        "read its value through it; '",
                        at.text, ".found' says whether the key was there"));
  return readThrough(loc(at), r);
}

TV Gen::readThrough(Location l, const TV &r) {
  auto rt = mlir::cast<RecordType>(r.type);
  Type st = rt.getFieldTypes()[*rt.fieldIndex("slot")];
  Value slot = create<FieldOp>(l, st, r.value, "slot");
  Type elem = elementType(st);
  Value zero = create<mlir::arith::ConstantIndexOp>(l, 0);
  return TV{create<LoadOp>(l, elem, slot, zero), elem};
}

// `f a b ...` at `at`, a call that a construct such as `m.[k]` means.
const Node &Gen::synthCall(const Node &at, const std::string &fn,
                           const std::vector<const Node *> &args) {
  syntax::NodePtr call = syntax::makeNode(NodeKind::Apply, at.loc);
  call->add(syntax::makeNode(NodeKind::Name, at.loc, fn));
  for (const Node *a : args)
    call->add(syntax::clone(*a));
  return *keep(std::move(call));
}

// A key `m.[k]` passes to both `index` and `set`, so evaluated twice: a
// literal, or a name that cannot change, or a field of one.
bool Gen::stableKey(const Node &k) {
  if (isLiteral(k) || k.kind == NodeKind::BoolLit)
    return true;
  if (k.kind == NodeKind::Field && !k.kids.empty())
    return stableKey(*k.kids[0]);
  if (k.kind != NodeKind::Name || !k.flags.empty())
    return false;
  BindingPtr b = lookup(k.text);
  return b && !b->isMutable && !(b->isParam && writableValue(*b));
}

// `m.[k]` on a container (ADR 0103, section 4): `let r = m.[k]` calls
// `index` from the module that defines the container's type, which
// lends a ref; read as a value, it calls that module's `value`, which
// reads it in one search. Nothing when `m` is not a named record.
std::optional<R> Gen::genContainerIndex(const Node &n, bool wantRef) {
  const Node &obj = *n.kids[0];
  if (obj.kind != NodeKind::Name || !obj.flags.empty() ||
      n.kids[1]->kind == NodeKind::Range)
    return std::nullopt;
  BindingPtr b = lookup(obj.text);
  if (!b)
    return std::nullopt;
  auto rt = mlir::dyn_cast<RecordType>(b->type);
  if (!rt || isRefType(rt))
    return std::nullopt;
  std::string from = moduleOf(rt);
  std::string what = wantRef ? "index" : "value";
  std::string fn = from.empty() ? what : cat(from, ".", what);
  if (overloadSet(fn).empty())
    return R(fail(n, cat(typeName(rt), " cannot be indexed: '", fn,
                         "' is not defined, which the Indexable concept "
                         "needs (ADR 0103)")));
  const Node &call = synthCall(n, fn, {&obj, n.kids[1].get()});
  R c = genExpr(call, Type());
  if (!c)
    return c;
  passLenders(n, call);
  return c;
}

// `r <- y` for `let r = m.[k]`, and `m.[k] <- y`: a call of the
// container's `set m k r.at y`, which writes the slot `index` found with
// no second search, and whose contract says what the container holds
// after it. A write through the slot alone would not reach the
// container's model (#824).
R Gen::genRefWrite(const Node &n, const Node &mapNode, const Node &keyNode,
                   const std::string &ref) {
  BindingPtr m = lookup(mapNode.text);
  if (!m)
    return fail(mapNode, cat("unknown name '", mapNode.text, "'"));
  std::string from = moduleOf(m->type);
  std::string fn = from.empty() ? "set" : cat(from, ".set");
  if (overloadSet(fn).empty())
    return fail(n, cat(typeName(m->type), " lends refs but defines no '", fn,
                       "' to write them (ADR 0103)"));
  syntax::NodePtr at = syntax::makeNode(NodeKind::Field, n.loc, "at");
  at->add(syntax::makeNode(NodeKind::Name, n.loc, ref));
  const Node &atNode = *keep(std::move(at));
  const Node &call =
      synthCall(n, fn, {&mapNode, &keyNode, &atNode, n.kids[1].get()});
  return genExpr(call, Type());
}

// `e <- y` for `let e = entry m k ?`: a call of the container's
// `put_at m k e y`, which fills the slot `entry` found or made, with no
// second search and no allocation.
R Gen::genSpotWrite(const Node &n, const Binding &e) {
  BindingPtr m = lookup(e.refMap->text);
  if (!m)
    return fail(*e.refMap, cat("unknown name '", e.refMap->text, "'"));
  std::string from = moduleOf(m->type);
  std::string fn = from.empty() ? "put_at" : cat(from, ".put_at");
  if (auto by = spotsBy_.find(e.refKey); by != spotsBy_.end())
    fn = cat(by->second, "put_at_by");
  if (overloadSet(fn).empty())
    return fail(n, cat(typeName(m->type), " has 'entry' but no '", fn,
                       "' to write its spots (ADR 0103)"));
  const Node &call =
      synthCall(n, fn, {e.refMap, e.refKey, n.kids[0].get(), n.kids[1].get()});
  return genExpr(call, Type());
}

// `m.[k] <- y`: the ref `index` lends, written at once.
R Gen::genIndexWrite(const Node &n) {
  const Node &place = *n.kids[0];
  if (!stableKey(*place.kids[1]))
    return fail(*place.kids[1],
                "the key of 'm.[k] <- v' is passed to both 'index' and "
                "'set'; bind it first, as in 'let k = ... in m.[k] <- v'");
  std::optional<R> r = genContainerIndex(place, true);
  if (!*r)
    return std::nullopt;
  if (!isRefType((*r)->type))
    return fail(n, cat("an element of ",
                       typeName(lookup(place.kids[0]->text)->type),
                       " is read-only: writing it would change its hash, "
                       "and so its slot; take it and insert the new one "
                       "(ADR 0103)"));
  std::string name = cat("#ref", refCount_++);
  pushScope();
  BindingPtr b = bind(name, (*r)->value, (*r)->type, false);
  b->lenders = lendersOf(place);
  R w = genRefWrite(n, *place.kids[0], *place.kids[1], name);
  popScope();
  return w;
}

R Gen::genIndex(const Node &n) {
  if (n.kids[1]->kind == NodeKind::Range)
    if (std::optional<std::string> t = literalText(n))
      return textValue(n, *t);
  if (std::optional<R> c = genContainerIndex(n, refLet_ == &n))
    return *c;
  // `m.[lo .. hi]` of a walkable container, used as a value, is a
  // range view that borrows m (ADR 0105, section 5).
  if (!contract_ && !ghost_ && rangeViewSource(n))
    return genView(n);
  R buf = genExpr(*n.kids[0], Type());
  if (!buf)
    return buf;
  Operands made(*this);
  made.add(*n.kids[0], *buf);
  unconsume(*n.kids[0]);
  Type elem = elementType(buf->type);
  if (!elem)
    return fail(*n.kids[0], cat("only arrays and slices can be indexed, found ",
                                typeName(buf->type)));
  if (n.kids[1]->kind == NodeKind::Range) {
    // `xs.[a .. b]`: a view of elements [a, b). A missing end is the
    // buffer's own, `xs.[a ..]` is `xs.[a .. len xs]` and `xs.[.. b]` is
    // `xs.[0 .. b]`, with no bounds goal on it (ADR 0105, section 1).
    const Node &range = *n.kids[1];
    Location rl = loc(range);
    std::optional<Value> lo =
        range.kids[0]->kind == NodeKind::None
            ? std::optional<Value>(create<mlir::arith::ConstantIndexOp>(rl, 0))
            : genIndexValue(*range.kids[0]);
    if (!lo)
      return std::nullopt;
    std::optional<Value> hi = range.kids[1]->kind == NodeKind::None
                                  ? std::optional<Value>(create<LenOp>(
                                        rl, b_.getIndexType(), buf->value))
                                  : genIndexValue(*range.kids[1]);
    if (!hi)
      return std::nullopt;
    Type t = SliceType::get(&ctx_, elem);
    Value v = create<SliceOp>(loc(n), t, buf->value, *lo, *hi);
    return TV{v, t};
  }
  if (mlir::isa<AtomicType>(elem))
    return fail(n, "an atomic cell of a buffer is read and written by the "
                   "atomic operations, as in 'atomic_load acquire c.[i]' "
                   "(ADR 0052)");
  std::optional<Value> idx;
  // `xs.[k]` of an array over a range reads its cell `k - r.lo`, which
  // the bounds goal keeps within it (ADR 0086).
  BindingPtr ranged =
      n.kids[0]->kind == NodeKind::Name ? lookup(n.kids[0]->text) : nullptr;
  if (ranged && ranged->over) {
    R k = genExpr(*n.kids[1], types_.usize());
    if (!k)
      return std::nullopt;
    R ku = coerce(*k, types_.usize(), *n.kids[1]);
    if (!ku)
      return std::nullopt;
    Location il = loc(*n.kids[1]);
    Value lo = create<FieldOp>(il, types_.usize(), ranged->over->value, "lo");
    if (!contract_ && !ghost_) {
      auto inRange = create<contract::AssertOp>(
          il, cmp(il, CmpPredicate::ge, ku->value, lo));
      inRange->setAttr("pia.claim",
                       b_.getStringAttr(cat("the position is in '",
                                            ranged->over->name, "'")));
    }
    // The position goal above keeps the subtraction exact.
    idx = toIndex(il, exactWrap(create<SubOp>(
                          il, types_.usize(), ku->value, lo,
                          OverflowModeAttr::get(&ctx_, OverflowMode::wrap))));
  } else {
    idx = genIndexValue(*n.kids[1]);
  }
  if (!idx)
    return std::nullopt;
  if (spread_ && n.kids[0]->kind == NodeKind::Name)
    if (BindingPtr b = lookup(n.kids[0]->text))
      if (!ownedHere(n, b, *idx, false))
        return std::nullopt;
  auto load = create<LoadOp>(loc(n), elem, buf->value, *idx);
  Value v = load;
  // A slice the element only shares is a value: replacing the element
  // later does not change what it views (#1715).
  if (!contract_ && !ghost_ && viewsStorage(elem) && !ownsSlicesWithin(elem))
    load->setAttr("pia.shared", b_.getUnitAttr());
  // A move out of the element empties its slices (#2060).
  if (ownsSlices(elem))
    load->setAttr("pia.owns", b_.getUnitAttr());
  if (!contract_ && !ghost_ && ownsSlices(elem))
    noteMoveOut(n, buf->value, *idx, v, elem);
  else if (!contract_ && !ghost_ &&
           (hasOneOwner(elem) || standIns_.contains(elem)) && !launchItem_)
    noteMoveOutOwner(n, buf->value, *idx, v, elem);
  return TV{v, elem};
}

// `xs.[i]` read as a value moves the element out when it is linear or
// has a drop and holds no slices (#1210, #1227). Its slot keeps its
// bits, so the store that marks it is of the value read, and the
// verifier keeps which slots are empty: the read requires the slot
// full and leaves it empty, as `moved xs.[i]` says in a contract. A
// read that turns out to be a borrow undoes it (`keepElement`).
void Gen::noteMoveOutOwner(const Node &n, Value buf, Value idx, Value v,
                           Type elem) {
  const Node &place = *n.kids[0];
  if (!dropsSlots_ && !writable(place) && !writablePath(place)) {
    // A stand-in is copied at a plain instance; a linear one is checked
    // where it is made.
    if (!standIns_.contains(elem))
      copiedOwner_[&n] = {n.loc, elem};
    return;
  }
  slotTaken(place, n, true);
  auto store = create<StoreOp>(loc(n), v, buf, idx);
  store->setAttr("pia.moved_out", b_.getUnitAttr());
  movedOut_[&n] = store;
  trustView(loc(n), buf, v, elem, store);
}

// What is in a full slot is a value of the element's type, so the one moved
// out meets its `where`. An `unsafe view`'s slots are full only where the
// program says so, which is its word that a value is there (#2572). The goal
// of `store`, that the slot is full, comes first, and the fact goes with it.
void Gen::trustView(Location l, Value buf, Value v, Type elem,
                    mlir::Operation *store) {
  auto view = buf.getDefiningOp<ViewOp>();
  if (!view || !view->hasAttr("pia.unsafe") || !holdsRefined(elem))
    return;
  llvm::SmallVector<Value> facts;
  if (!typeFacts(v, elem, facts) || facts.empty())
    return;
  // One that holds slices is there while one of them is not empty.
  Value all = allOf(l, facts);
  if (Value held = slotHeld(l, v))
    all = implies(l, held, all);
  viewFacts_[store] = derivedAssume(l, all);
}

// `xs.[i]` read as a value moves the element out when it owns slices,
// as a box does (ADR 0048, section 6): the element left behind keeps
// empty slices, so it owns nothing and its old slots are the moved
// value's alone. The emptying store is spec-only; codegen erases it. A
// read that turns out to be a borrow, `xs.[i].slot`, undoes it
// (`unconsume`).
void Gen::noteMoveOut(const Node &n, Value buf, Value idx, Value v, Type elem) {
  const Node &place = *n.kids[0];
  if (!dropsSlots_ && !writable(place) && !writablePath(place)) {
    copiedOut_[&n] = n.loc;
    return;
  }
  Location l = loc(n);
  slotTaken(place, n, true);
  auto store = create<StoreOp>(l, emptied(l, v, elem), buf, idx);
  store->setAttr("pia.moved_out", b_.getUnitAttr());
  movedOut_[&n] = store;
  trustView(l, buf, v, elem, store);
}

// `v` with every slice it holds, directly or in a field, empty.
Value Gen::emptied(Location l, Value v, Type t) {
  if (mlir::isa<SliceType>(t)) {
    Value zero = create<mlir::arith::ConstantIndexOp>(l, 0);
    // An empty view at 0 is within any slice, whose length is never
    // negative: no goal (#961).
    auto empty = create<SliceOp>(l, t, v, zero, zero);
    empty->setAttr("pia.emptied", b_.getUnitAttr());
    return empty;
  }
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || types_.isVariant(rt) || !holdsSlice(t))
    return v;
  llvm::SmallVector<Value> fields;
  for (auto [ft, name] : llvm::zip(rt.getFieldTypes(), rt.getFieldNames()))
    fields.push_back(emptied(l, create<FieldOp>(l, ft, v, name), ft));
  return create<RecordOp>(l, rt, fields);
}

bool Gen::holdsSlice(Type t) {
  if (mlir::isa<SliceType>(t))
    return true;
  if (auto rt = mlir::dyn_cast<RecordType>(t))
    return llvm::any_of(rt.getFieldTypes(), holdsSlice);
  return false;
}

// Whether a `t` holds a slice that its holder may write through: one
// outside every `borrowed` field, whose loans are read-only (ADR 0105).
bool Gen::holdsOwnSlice(Type t) {
  if (mlir::isa<SliceType>(t))
    return true;
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt)
    return false;
  for (auto [i, ft] : llvm::enumerate(rt.getFieldTypes()))
    if (!rt.isLentField(i) && holdsOwnSlice(ft))
      return true;
  return false;
}

// An element read only to be borrowed was not moved out: erase the
// emptying store and what fed it.
void Gen::keepElement(const Node &n) {
  copiedOut_.erase(&n);
  copiedOwner_.erase(&n);
  if (auto r = elementRoots_.find(&n); r != elementRoots_.end()) {
    addLenders(lent_[&n], {r->second});
    elementRoots_.erase(r);
  }
  auto m = movedOut_.find(&n);
  if (m == movedOut_.end())
    return;
  slotTaken(*n.kids[0], n, false);
  mlir::Operation *store = m->second;
  movedOut_.erase(m);
  if (auto f = viewFacts_.find(store); f != viewFacts_.end()) {
    f->second->erase();
    viewFacts_.erase(f);
  }
  // The store, then each record, field read, view and constant made
  // only for it, once nothing else uses it.
  llvm::SmallVector<mlir::Operation *> work{store};
  llvm::SmallPtrSet<mlir::Operation *, 8> erased;
  while (!work.empty()) {
    mlir::Operation *op = work.pop_back_val();
    if (erased.count(op) || !op->use_empty())
      continue;
    llvm::SmallVector<mlir::Operation *> feeds;
    for (Value o : op->getOperands())
      if (mlir::Operation *d = o.getDefiningOp();
          d &&
          mlir::isa<RecordOp, FieldOp, SliceOp, mlir::arith::ConstantIndexOp>(
              d))
        feeds.push_back(d);
    erased.insert(op);
    op->erase();
    for (mlir::Operation *d : feeds)
      if (!erased.count(d))
        work.push_back(d);
  }
}

// `[e for i < n]` (ADR 0088, section 5): in a specification, the array
// of the expected type whose element i is e, for each i below n, which
// is its length. It is the array literal of its n elements, with each
// `i` a literal, so the prover sees each element's value directly.
R Gen::genArrayFor(const Node &n, Type expected) {
  if (!contract_ && !ghost_)
    return fail(n, "'[e for i < n]' builds an array in a specification "
                   "only: a spec function, a contract or a lemma");
  auto arr = mlir::dyn_cast_or_null<ArrayType>(expected);
  if (!arr)
    return fail(n, cat("'[e for ", n.text,
                       " < n]' needs its type from the "
                       "context, as in 'let spec f (a : [u8; 4]) : [u8; 4] = "
                       "[a.[i] + 1 for i < 4]'"));
  uint64_t length = arr.getLength();
  R bound = genExpr(*n.kids[1], types_.usize());
  if (!bound)
    return bound;
  auto c = bound->value.getDefiningOp<ConstantOp>();
  if (!c || c.getValue() != length)
    return fail(*n.kids[1], cat("the length of '[e for ", n.text,
                                " < n]' must be the "
                                "array's, ",
                                length, ", as a literal or a value parameter"));
  if (length > 1024)
    return fail(n, cat("'[e for ", n.text,
                       " < n]' takes at most 1024 "
                       "elements for now"));
  auto list = syntax::makeNode(NodeKind::ListLit, n.loc);
  auto index = [&](Node &root, uint64_t i) {
    syntax::preorder(root, [&](Node &e) {
      // The resolver does not know the index binds, so it may have marked
      // it a top-level name; no shadowing means it cannot be one.
      if (e.kind == NodeKind::Name && e.text == n.text &&
          (e.flags.empty() || e.flags == "toplevel")) {
        e.kind = NodeKind::IntLit;
        e.text = std::to_string(i);
        e.kids.clear();
        return false;
      }
      return true;
    });
  };
  for (uint64_t i = 0; i < length; ++i) {
    syntax::NodePtr e = syntax::clone(*n.kids[0]);
    index(*e, i);
    list->add(std::move(e));
  }
  Type elem = arr.getElementType();
  llvm::SmallVector<Value> elements;
  for (const syntax::NodePtr &k : list->kids) {
    R e = genExpr(*k, elem);
    if (!e)
      return e;
    R c = coerce(*e, elem, *k);
    if (!c)
      return c;
    elements.push_back(c->value);
  }
  generated_.push_back(std::move(list));
  auto op = create<ArrayOfOp>(loc(n), arr, elements);
  return TV{op.getResult(), arr};
}

// The record types of this program whose fields are exactly those `n`,
// a record literal, writes.
std::vector<RecordType> Gen::recordsWithFields(const Node &n) {
  std::set<std::string> written;
  for (const syntax::NodePtr &f : n.kids)
    written.insert(f->text);
  std::vector<RecordType> matches;
  for (const auto &[name, t] : types_.namedTypes()) {
    auto r = mlir::dyn_cast<RecordType>(t);
    if (!r || r.getName() != name || types_.isVariant(r))
      continue;
    std::set<std::string> fields;
    for (mlir::StringAttr f : r.getFieldNames())
      fields.insert(f.str());
    if (fields == written)
      matches.push_back(r);
  }
  return matches;
}

// A record literal no one record type names by its fields, such as `{
// val = v }` for a generic `just v`: an overloaded call types it from
// the parameter it is passed to, once the other arguments have chosen
// that parameter's type (ADR 0103, `update m k { val = v }`).
bool Gen::untypedRecord(const Node &n) {
  if (n.kind != NodeKind::RecordLit || n.kids.empty())
    return false;
  for (const syntax::NodePtr &f : n.kids)
    if (f->kind != NodeKind::FieldInit ||
        llvm::StringRef(f->text).starts_with("raw#"))
      return false;
  std::vector<RecordType> matches = recordsWithFields(n);
  // An imported body cannot mean a record of this program, whose fields
  // only happen to have the names of the library's own.
  return matches.size() != 1 || (syntax::sourceOrigin(n.loc.origin) &&
                                 !matches[0].getName().contains('.'));
}

// Whether `t` is a record whose fields are exactly those `n` writes.
bool Gen::hasExactlyFields(Type t, const Node &n) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt || types_.isVariant(rt) || rt.getFieldNames().size() != n.kids.size())
    return false;
  for (const syntax::NodePtr &f : n.kids)
    if (!rt.fieldIndex(f->text))
      return false;
  return true;
}

R Gen::genRecordLit(const Node &n, Type expected) {
  bool own = std::exchange(ownsArrays_, false);
  if (n.flags == "tuple") {
    std::string generic = cat("__pia_tuple", n.kids.size());
    auto want = mlir::dyn_cast_or_null<RecordType>(expected);
    const sema::Instance *in = want ? types_.instanceOf(want) : nullptr;
    if (!in || in->generic != generic)
      return genTuple(n, generic, own);
  }
  auto rt = mlir::dyn_cast_or_null<RecordType>(expected);
  if (rt && types_.isVariant(rt))
    return fail(n, cat(typeName(rt), " is a variant; build it with one of its "
                                     "constructors"));
  if (!rt) {
    std::vector<RecordType> matches = recordsWithFields(n);
    if (matches.size() != 1)
      return fail(n, matches.empty()
                         ? "no record type has exactly these fields"
                         : "more than one record type has these fields; "
                           "annotate the type, as in 'let p : T = { ... }'");
    rt = matches[0];
  }
  for (const syntax::NodePtr &f : n.kids)
    if (!rt.fieldIndex(f->text))
      return fail(*f, cat(typeName(rt), " has no field '", f->text, "'"));
  if (!mayBuild(rt, n, "built"))
    return std::nullopt;
  llvm::SmallVector<Value> fields;
  // Each field's value, for checkApartFields.
  std::vector<std::tuple<std::string, const Node *, Value>> sources;
  Operands made(*this);
  for (auto [name, ft] : llvm::zip(rt.getFieldNames(), rt.getFieldTypes())) {
    const Node *init = nullptr;
    for (const syntax::NodePtr &f : n.kids) {
      if (f->text != name.getValue())
        continue;
      if (init)
        return fail(*f, cat("the field '", f->text, "' is given twice"));
      init = f.get();
    }
    if (!init)
      return fail(n, cat("the field '", name.str(), "' of ", typeName(rt),
                         " is missing"));
    // A spec field's value is specification (ADR 0058). An array one
    // has storage of its own, which codegen erases.
    if (rt.isSpecField(*rt.fieldIndex(name.getValue())) && !contract_ &&
        !ghost_) {
      contract_ = true;
      specArray_ = mlir::isa<ArrayType>(ft);
      R sv = specArray_
                 ? genLocalArray(*init->kids[0], mlir::cast<ArrayType>(ft))
                 : genExpr(*init->kids[0], ft);
      specArray_ = false;
      if (sv && !mlir::isa<ArrayType>(ft))
        sv = coerce(*sv, ft, *init->kids[0]);
      contract_ = false;
      if (!sv)
        return sv;
      if (mlir::isa<ArrayType>(ft) &&
          !keepsType(loc(*init), sv->value, ft, "the spec array", Keep::made))
        return std::nullopt;
      if (mlir::isa<ArrayType>(ft))
        sv->value.getDefiningOp()->setAttr(PiaDialect::getSpecStateAttrName(),
                                           b_.getUnitAttr());
      fields.push_back(sv->value);
      continue;
    }
    if (mlir::isa<mlir::FunctionType>(ft)) {
      R r = referenceFieldValue(rt, *rt.fieldIndex(name.getValue()),
                                *init->kids[0]);
      if (!r)
        return r;
      fields.push_back(r->value);
      continue;
    }
    // A field that holds a loan (ADR 0105) borrows its value: a local,
    // a parameter, a field of one, or what another loan reads. The
    // record is then lent from it (noteLenders), so the lender cannot
    // change while the record is used.
    if (rt.isLentField(*rt.fieldIndex(name.getValue())) && !contract_ &&
        !ghost_) {
      const Node &lv = *init->kids[0];
      R v = genExpr(lv, ft);
      if (!v)
        return v;
      R c = coerce(*v, ft, lv);
      if (!c)
        return c;
      std::vector<std::string> path;
      if (!placeOf(lv, path) && !lentReads_.count(&lv) && owning(ft))
        return fail(lv, cat("the field '", name.str(), "' of ", typeName(rt),
                            " holds a loan, so it is given a named value "
                            "to borrow, such as a local, a parameter or a "
                            "field of one; bind this value first"));
      unconsume(lv);
      fields.push_back(c->value);
      sources.emplace_back(name.str(), &lv, c->value);
      continue;
    }
    const Node &fv = *init->kids[0];
    bool nested = own && fv.kind == NodeKind::RecordLit;
    ownsArrays_ = nested;
    R v = genExpr(fv, ft);
    ownsArrays_ = false;
    if (!v)
      return v;
    R c = coerce(*v, ft, fv);
    if (!c)
      return c;
    if (!keepsProgram(fv, rt, name.getValue(), lendersOf(fv)))
      return std::nullopt;
    keepsWritable(fv, c->value, rt, name.getValue());
    // An array field is the record's own: one read from a mutable local
    // is copied, so a later write to the local does not reach it. A
    // mutable record's are copied from anywhere, so a write to the record
    // does not reach what it was built from (#1770). What a lambda writes
    // of a captured array is the variable's own.
    if (init->flags == "inout") {
      // Lent in place.
    } else if (own && !contract_ && !ghost_) {
      if (!nested && !makesArrays(fv))
        c->value = ownArrays(loc(fv), c->value);
    } else if (auto at = mlir::dyn_cast<ArrayType>(ft);
               at && !contract_ && !ghost_ && fv.kind == NodeKind::Name)
      if (BindingPtr fb = lookup(fv.text); fb && fb->writable && !fb->isParam) {
        Value storage = create<RegionOp>(loc(fv), at);
        create<CopyOp>(loc(fv), c->value, storage);
        c = TV{storage, at};
      }
    fields.push_back(c->value);
    made.add(fv, *c);
    sources.emplace_back(name.str(), &fv, c->value);
  }
  if (!contract_ && !ghost_ && !checkApartFields(rt, sources, 0))
    return std::nullopt;
  if (const Side *side = contract_ || ghost_ ? nullptr : sideOf(rt))
    for (const syntax::NodePtr &f : n.kids)
      if (f->text == side->field && !sideMade(rt, n, *f->kids[0]))
        return std::nullopt;
  return TV{create<RecordOp>(loc(n), rt, fields), rt};
}

// `(a, b)` where no tuple type is expected: its type is the tuple of its
// elements' types (ADR 0112).
// `own` as in genRecordLit: each array gets storage of the tuple's own.
R Gen::genTuple(const Node &n, const std::string &generic, bool own) {
  llvm::SmallVector<Value> fields;
  llvm::SmallVector<Type> types;
  std::vector<std::tuple<std::string, const Node *, Value>> sources;
  Operands made(*this);
  for (const syntax::NodePtr &f : n.kids) {
    R v = genExpr(*f->kids[0], Type());
    if (!v)
      return v;
    if (own && !contract_ && !ghost_ && !makesArrays(*f->kids[0]))
      v->value = ownArrays(loc(*f->kids[0]), v->value);
    made.add(*f->kids[0], *v);
    fields.push_back(v->value);
    types.push_back(v->type);
    sources.emplace_back(f->text, f->kids[0].get(), v->value);
  }
  Type t = types_.instantiate(generic, types, n.loc);
  if (!t)
    return std::nullopt;
  auto rt = mlir::cast<RecordType>(t);
  if (!contract_ && !ghost_ && !checkApartFields(rt, sources, 0))
    return std::nullopt;
  return TV{create<RecordOp>(loc(n), rt, fields), rt};
}

// `rec` with the field at `path[at..]` replaced by `v`.
Value Gen::withField(Location l, Value rec,
                     const std::vector<std::string> &path, size_t at, Value v) {
  if (at == path.size())
    return v;
  auto rt = mlir::cast<RecordType>(rec.getType());
  llvm::SmallVector<Value> fields;
  for (auto [name, ft] : llvm::zip(rt.getFieldNames(), rt.getFieldTypes())) {
    Value f = create<FieldOp>(l, ft, rec, name);
    fields.push_back(
        name.getValue() == path[at] ? withField(l, f, path, at + 1, v) : f);
  }
  return create<RecordOp>(l, rt, fields);
}

R Gen::genField(const Node &n, Type expected) {
  if (std::optional<std::string> resolved = resolveTheoryInstanceMember(n))
    return genName(*keep(syntax::makeNode(NodeKind::Name, n.loc, *resolved)),
                   expected);
  // `p.1` after `let moved a, _ = p`: the read checks its whole path
  // against the parts moved out of `p` (ADR 0112, section 2).
  if (!parts_.empty() && !inFieldChain_ && !contract_ && !ghost_) {
    std::vector<std::string> path;
    if (BindingPtr r = placeOf(n, path))
      if (!wholeUsable(r, path, n))
        return std::nullopt;
  }
  bool saved = inFieldChain_;
  bool temp = temporary(*n.kids[0]);
  inFieldChain_ = !temp && (n.kids[0]->kind == NodeKind::Name ||
                            n.kids[0]->kind == NodeKind::Field);
  R obj = genExpr(*n.kids[0], Type());
  inFieldChain_ = saved;
  if (!obj)
    return obj;
  // A field read off a temporary leaves the rest of it to be dropped.
  if (temp && droppable(obj->type) && !types_.isVariant(obj->type))
    return withOwned(n, *obj, expected);
  unconsume(*n.kids[0]);
  auto rt = mlir::dyn_cast<RecordType>(obj->type);
  if (!rt || types_.isVariant(rt))
    return fail(n, cat("'.", n.text, "' needs a record, found ",
                       typeName(obj->type),
                       (rt ? "; use 'match' to read a variant" : "")));
  std::optional<unsigned> i = rt.fieldIndex(n.text);
  if (!i)
    return fail(n, noField(rt, n.text));
  Type ft = rt.getFieldTypes()[*i];
  // A spec field (ADR 0058) is read only by specification, or for a
  // spec write into it.
  if (rt.isSpecField(*i) && !contract_ && !ghost_ && !specPlace_)
    return fail(n, cat("'.", n.text, "' is a spec field of ", typeName(rt),
                       ", which code may write but not read: only "
                       "contracts, loop invariants, asserts, lemma calls "
                       "and spec parameters may read it, so that codegen "
                       "can erase it (ADR 0058)"));
  if (!rt.isSpecField(*i) && !mayRead(rt, n))
    return std::nullopt;
  if (rt.isSpecField(*i))
    specFieldSeen_ = true;
  auto read = create<FieldOp>(loc(n), ft, obj->value, b_.getStringAttr(n.text));
  if (!rt.isSpecField(*i) && !markSecretRead(rt, n, read))
    return std::nullopt;
  Value v = read;
  // A read through a loan a field holds (ADR 0105) is a borrow of the
  // lender: it may be read and lent again, never moved out.
  bool lent = rt.isLentField(*i) || lentReads_.count(n.kids[0].get());
  if (lent)
    lentReads_.insert(&n);
  else
    lentReads_.erase(&n);
  // The outer read of a chain, `x.b` in `x.b.c`, borrows this one.
  if (!inFieldChain_) {
    if (lent)
      noteLentRead(n, ft);
    else
      consumeField(n, ft);
  }
  return TV{v, ft};
}

// A write to part of an element of the buffer `xs`, as `xs.[k].[i] <- v`,
// `xs.[k].f.[i] <- v` and `xs.[k].f.g <- v` are, and so a write to part of
// what a module state holds (#2410). Each array or record on the way is read,
// changed and stored back, and the marks have codegen write the one part where
// it lies. Nothing for a place of another shape.
std::optional<R> Gen::genPartAssign(const Node &n) {
  // The way from the buffer to the part, each step a field or an index.
  llvm::SmallVector<const Node *> steps;
  const Node *at = n.kids[0].get();
  for (; (at->kind == NodeKind::Field && !at->kids.empty()) ||
         (at->kind == NodeKind::Index && at->kids[1]->kind != NodeKind::Range);
       at = at->kids[0].get())
    steps.push_back(at);
  if (at->kind != NodeKind::Name || !at->flags.empty())
    return std::nullopt;
  std::reverse(steps.begin(), steps.end());
  // One field of an element is genElementFieldAssign's.
  if (steps.size() < 2 || steps[0]->kind != NodeKind::Index ||
      (steps.size() == 2 && steps[1]->kind == NodeKind::Field))
    return std::nullopt;
  const Node &obj = *at;
  const Node &valueNode = *n.kids[1];
  BindingPtr b = lookup(obj.text);
  Type whole = b ? elementType(b->type) : Type();
  if (!whole)
    return std::nullopt;
  bool specWrite = b->spec;
  Type part = whole;
  for (const Node *step : llvm::ArrayRef(steps).drop_front()) {
    if (step->kind == NodeKind::Index) {
      auto array = mlir::dyn_cast<ArrayType>(part);
      if (!array)
        return std::nullopt;
      part = array.getElementType();
      continue;
    }
    auto rt = mlir::dyn_cast<RecordType>(part);
    if (!rt || types_.isVariant(rt) || isLinear(rt) || hasDrop(rt))
      return std::nullopt;
    std::optional<unsigned> i = rt.fieldIndex(step->text);
    if (!i)
      return fail(*step, cat(typeName(rt), " has no field '", step->text, "'"));
    if (!mayBuild(rt, *step, "changed") ||
        !keepsProgram(valueNode, rt, step->text, lendersOf(valueNode)))
      return R();
    specWrite |= rt.isSpecField(*i);
    part = rt.getFieldTypes()[*i];
  }
  if (isUnit(part) || droppable(part) || isLinear(part) || viewsStorage(part) ||
      mlir::isa<mlir::FunctionType>(part))
    return std::nullopt;
  if (!writableBuffer(*b))
    return fail(obj, cat("cannot write to '", obj.text,
                         "': declare the parameter 'out' or 'inout'"));
  if (spread_ && !contract_ && !ghost_)
    return fail(obj, "writing part of a buffer's element is not supported in "
                     "a spread yet; name the part (ADR 0060)");
  // A write to spec state is specification (ADR 0058).
  specWrite &= !contract_ && !ghost_;
  llvm::SmallVector<Value> indices;
  Value v;
  {
    llvm::SaveAndRestore spec(contract_, contract_ || specWrite);
    for (const Node *step : steps)
      if (step->kind == NodeKind::Index) {
        auto i = genIndexValue(*step->kids[1]);
        if (!i)
          return R();
        indices.push_back(*i);
      }
    R given = genExpr(valueNode, part);
    R c = given ? coerce(*given, part, valueNode) : std::nullopt;
    if (!c)
      return R();
    v = c->value;
  }
  Location l = loc(n);
  if (!keepsType(l, v, part, "the element", Keep::slot, specWrite))
    return R();
  if (!storePart(l, b->value, steps, indices, v, specWrite))
    return R();
  if (!specWrite) {
    if (!notKept(b, obj) || !wroteThrough(obj, b, b->value, whole))
      return R();
    forgetBorrowers(l, b, whole, {}, nullptr, false, b->value);
  }
  return unit();
}

// Stores `v` in the part of `buffer` that `steps` lead to, the first of them
// an index. The element that holds the part is read, marked so that codegen
// writes through it, and stored back once its part was changed.
bool Gen::storePart(Location l, Value buffer,
                    llvm::ArrayRef<const Node *> steps,
                    llvm::ArrayRef<Value> indices, Value v, bool spec) {
  Value index = indices.front();
  steps = steps.drop_front();
  if (steps.empty()) {
    create<StoreOp>(l, v, buffer, index);
    return true;
  }
  auto fields = steps.take_while(
      [](const Node *s) { return s->kind == NodeKind::Field; });
  Type whole = elementType(buffer.getType());
  mlir::UnitAttr mark = b_.getUnitAttr();
  if (fields.size() < steps.size()) {
    auto held = create<LoadOp>(l, whole, buffer, index);
    held->setAttr(PiaDialect::getInPlaceAttrName(), mark);
    Value array = held;
    for (const Node *f : fields)
      array = fieldOf(l, array, f->text);
    if (!storePart(l, array, steps.drop_front(fields.size()),
                   indices.drop_front(), v, spec))
      return false;
    v = array;
  }
  // The records around the part are made again, so that what their `where`
  // says is asked of the part as it is now. The rest of them is read apart:
  // the element marked above is no longer the one that met its `where`.
  if (!fields.empty()) {
    auto rest = create<LoadOp>(l, whole, buffer, index);
    llvm::SmallVector<Value> around{rest};
    for (const Node *f : fields.drop_back())
      around.push_back(fieldOf(l, around.back(), f->text));
    for (auto [record, f] :
         llvm::zip_equal(llvm::reverse(around), llvm::reverse(fields))) {
      auto rt = mlir::cast<RecordType>(record.getType());
      llvm::SmallVector<Value> values;
      for (llvm::StringRef name : rt.getFieldNames())
        values.push_back(name == f->text ? v : fieldOf(l, record, name));
      v = create<RecordOp>(l, rt, values);
    }
    if (!keepsType(l, v, whole, "the element", Keep::slot, spec))
      return false;
  }
  auto back = create<StoreOp>(l, v, buffer, index);
  if (fields.size() < steps.size())
    back->setAttr(PiaDialect::getInPlaceAttrName(), mark);
  return true;
}

// The field `name` of the record `r`.
Value Gen::fieldOf(Location l, Value r, llvm::StringRef name) {
  auto rt = mlir::cast<RecordType>(r.getType());
  return create<FieldOp>(l, rt.getFieldTypes()[*rt.fieldIndex(name)], r, name);
}

// `xs.[i].r <- v` reads element i, replaces its field and writes it back.
// Once records are scalarized, only the field's own buffer is written.
R Gen::genElementFieldAssign(const Node &n) {
  const Node &place = *n.kids[0];
  const Node &index = *place.kids[0];
  const Node &obj = *index.kids[0];
  if (obj.kind != NodeKind::Name)
    return fail(obj, "only a named array or slice can be written");
  BindingPtr b = lookup(obj.text);
  if (!b)
    return fail(obj, cat("unknown name '", obj.text, "'"));
  Type elem = elementType(b->type);
  if (!elem)
    return fail(obj, cat("only arrays and slices can be indexed, found ",
                         typeName(b->type)));
  auto rt = mlir::dyn_cast<RecordType>(elem);
  if (!rt || types_.isVariant(rt))
    return fail(place, cat("'.", place.text, "' needs a record, found ",
                           typeName(elem)));
  if (!writableBuffer(*b))
    return fail(obj, cat("cannot write to '", obj.text,
                         "': declare the parameter 'out' or 'inout'"));
  std::optional<unsigned> i = rt.fieldIndex(place.text);
  if (!i)
    return fail(place, cat(typeName(rt), " has no field '", place.text, "'"));
  if (!mayBuild(rt, place, "changed"))
    return std::nullopt;
  auto idx = genIndexValue(*index.kids[1]);
  if (!idx)
    return std::nullopt;
  Type ft = rt.getFieldTypes()[*i];
  // A linear element's slices are what it owns, and a moved-out slot
  // owns nothing: only a whole element, stored where one was moved out,
  // fills them, after the old ones were given back (#1415).
  if ((isLinear(rt) || hasDrop(rt)) && !rt.isSpecField(*i) &&
      !rt.isLentField(*i) && (mlir::isa<SliceType>(ft) || ownsSlices(ft)))
    return fail(place,
                cat("'.", place.text, "' holds slices that ", typeName(rt),
                    " owns, being @linear or having a 'drop', so it is "
                    "not written in place: move the element out, change "
                    "it, and store it back whole"));
  // A spec field's new value is specification (ADR 0058).
  bool specValue = rt.isSpecField(*i) && !contract_ && !ghost_;
  if (specValue)
    contract_ = true;
  R c = mlir::isa<mlir::FunctionType>(ft)
            ? referenceFieldValue(rt, *i, *n.kids[1])
            : genExpr(*n.kids[1], ft);
  if (c && !mlir::isa<mlir::FunctionType>(ft))
    c = coerce(*c, ft, *n.kids[1]);
  if (specValue)
    contract_ = false;
  if (!c || !keepsProgram(*n.kids[1], rt, place.text, lendersOf(*n.kids[1])))
    return std::nullopt;
  keepsWritable(*n.kids[1], c->value, rt, place.text);
  // Whether the slot still holds a value is a fact the prover has, so the
  // field's old one cannot be dropped here (#1709).
  if (droppable(ft) && !contract_ && !ghost_)
    return fail(place,
                cat("'.", place.text,
                    "' holds a value with a 'drop', which "
                    "this would write over in place: move the element out, "
                    "change it, and store it back whole"));
  Location l = loc(n);
  Value old = create<LoadOp>(l, rt, b->value, *idx);
  llvm::SmallVector<Value> fields;
  for (auto [j, name] : llvm::enumerate(rt.getFieldNames()))
    fields.push_back(
        j == *i
            ? c->value
            : create<FieldOp>(l, rt.getFieldTypes()[j], old, name).getResult());
  Value changed = create<RecordOp>(l, rt, fields);
  if (!keepsType(l, changed, rt, "the element", Keep::slot, b->spec))
    return std::nullopt;
  create<StoreOp>(l, changed, b->value, *idx);
  // The buffer now holds what the value borrows, as a whole element
  // stored would: a local's storage kept in an inout buffer, or in a
  // module state, would outlive the frame (#1270).
  if (!specValue) {
    if (viewsStorage(ft)) {
      lendInto(b, elementLenders(*n.kids[1], rt));
      viewsOf(b, *n.kids[1]);
    }
    lentByState(b, l, c->value, *n.kids[1]);
    // What `b` views was written too, as by a whole element.
    if (!notKept(b, obj) || !wroteThrough(obj, b, b->value, rt))
      return std::nullopt;
    forgetBorrowers(l, b, rt, {}, nullptr, false, b->value);
  }
  return unit();
}

// What `v`, assigned to `b`, borrows. An `inout` binder's write back
// puts back what it took from `b`, so it borrows nothing from `b`
// itself or its parts for that.
std::vector<BindingPtr> Gen::lendersBack(const BindingPtr &b, const Node &v) {
  // A copied number or bool borrows nothing (#1812).
  if (b->type && copied(b->type))
    return {};
  std::vector<BindingPtr> l = lendersOf(v);
  if (!writingBack_)
    return l;
  llvm::erase_if(l, [&](const BindingPtr &x) {
    if (x == b)
      return true;
    for (auto it = parts_.lower_bound({b.get(), ""});
         it != parts_.end() && it->first.first == b.get(); ++it)
      if (it->second == x)
        return true;
    return false;
  });
  return l;
}

R Gen::genAssign(const Node &n) {
  // The write and the count that a generator's `yield` stands for
  // (Generators.h).
  if (n.flags == "yield") {
    if (n.kids[0]->kind == NodeKind::Index && !keepsAcross(n))
      return std::nullopt;
    BindingPtr sequence = lookup("yielded");
    if (sequence)
      sequence->isSequence = true;
    if (n.kids[0]->kind != NodeKind::Index)
      debugYield(n);
    NodePtr write = syntax::clone(n);
    write->flags.clear();
    R r = genAssign(*write);
    // Only the write into the sequence is marked: a store or a sum in the
    // value that the program yields keeps its own goals.
    BindingPtr length = lookup(irgen::kYieldedLength);
    if (!r || !sequence || !length)
      return r;
    for (mlir::Operation &op : llvm::reverse(*b_.getInsertionBlock())) {
      auto store = mlir::dyn_cast<StoreOp>(op);
      if (store ? store.getBuffer() == sequence->value
                : op.getNumResults() == 1 && mlir::isa<AddOp>(op) &&
                      op.getResult(0) == length->value) {
        op.setAttr("pia.yielded", b_.getUnitAttr());
        break;
      }
    }
    return r;
  }
  // An `inout` binder's write back into its source, at the end of its
  // loan, which is what the loan was for.
  if (n.flags == "writeback" && !writingBack_) {
    writingBack_ = true;
    R r = genAssign(n);
    writingBack_ = false;
    // The binder goes back where it came from, which still owns it: its
    // use here, `Some x` for a payload, consumes nothing.
    const Node *back = n.kids[1].get();
    if (back->kind == NodeKind::Apply)
      back = back->kids.back().get();
    unconsume(*back);
    return r;
  }
  const Node &place = *n.kids[0];
  const Node &valueNode = *n.kids[1];
  if (!writingBack_ &&
      !notThroughLoan(place, place.kind == NodeKind::Index
                                 ? "its elements cannot be written"
                                 : "it cannot be assigned"))
    return std::nullopt;
  // `r <- y` through a ref, and `m.[k] <- y` on a container (ADR 0103).
  if (place.kind == NodeKind::Name && place.flags.empty())
    if (BindingPtr r = lookup(place.text); r && isRefType(r->type)) {
      if (!r->refMap)
        return fail(place, cat("'", r->name,
                               "' is a ref not bound here "
                               "from 'm.[k]', so it cannot be written yet; "
                               "write 'm.[k] <- v'"));
      return genRefWrite(n, *r->refMap, *r->refKey, r->name);
    }
  if (place.kind == NodeKind::Name && place.flags.empty())
    if (BindingPtr e = lookup(place.text); e && isSpotType(e->type)) {
      if (!e->refMap)
        return fail(place, cat("'", e->name,
                               "' is a spot not bound here from "
                               "'entry m k ?' or 'insert m k v ?', so it "
                               "cannot be written; "
                               "bind it with 'let ",
                               e->name, " = entry m k ? in'"));
      return genSpotWrite(n, *e);
    }
  if (place.kind == NodeKind::Index && place.kids[0]->kind == NodeKind::Name &&
      place.kids[0]->flags.empty() && place.kids[1]->kind != NodeKind::Range)
    if (BindingPtr m = lookup(place.kids[0]->text);
        m && mlir::isa<RecordType>(m->type) && !isRefType(m->type))
      return genIndexWrite(n);
  if (place.kind == NodeKind::Field || place.kind == NodeKind::Index)
    if (std::optional<R> part = genPartAssign(n))
      return *part;
  if (place.kind == NodeKind::Field) {
    // `p.r <- v` rebuilds the record `p` with one field replaced.
    const Node &obj = *place.kids[0];
    if (obj.kind == NodeKind::Index)
      return genElementFieldAssign(n);
    if (obj.kind != NodeKind::Name)
      return fail(obj, "only a field of a named record can be assigned");
    BindingPtr b = lookup(obj.text);
    if (!b)
      return fail(obj, cat("unknown name '", obj.text, "'"));
    if (!usable(b, obj))
      return std::nullopt;
    auto rt = mlir::dyn_cast<RecordType>(b->type);
    if (!rt)
      return fail(place, cat("'.", place.text, "' needs a record, found ",
                             typeName(b->type)));
    if (!b->isMutable)
      return fail(obj, cat("'", obj.text,
                           "' is not mutable; declare it "
                           "as 'let ",
                           obj.text, " : mutable T = ...'"));
    if (!notLent(b, obj, "assigned"))
      return std::nullopt;
    if (!mayBuild(rt, place, "changed"))
      return std::nullopt;
    std::optional<unsigned> i = rt.fieldIndex(place.text);
    if (i && !rt.isSpecField(*i) &&
        !keepsStorage(place, rt.getFieldTypes()[*i],
                      cat("its field '", place.text, "' cannot be replaced")))
      return std::nullopt;
    struct AddLenders {
      Gen &g;
      BindingPtr b;
      const Node &v;
      Type field;
      ~AddLenders() {
        g.outlivesLoop(b, v);
        addLenders(b->lenders, g.lendersBack(b, v));
        g.rebound(b, v, field);
      }
    } addAfter{*this, b, valueNode, i ? Type(rt.getFieldTypes()[*i]) : Type()};
    if (!i)
      return fail(place, cat(typeName(rt), " has no field '", place.text, "'"));
    Type ft = rt.getFieldTypes()[*i];
    // A spec field's new value is specification (ADR 0058).
    bool specValue = rt.isSpecField(*i) && !contract_ && !ghost_;
    if (specValue && mlir::isa<ArrayType>(ft))
      return fail(place, "assigning a whole spec array is not supported "
                         "yet; write its elements");
    if (specValue)
      contract_ = true;
    R c = mlir::isa<mlir::FunctionType>(ft)
              ? referenceFieldValue(rt, *i, valueNode)
              : genExpr(valueNode, ft);
    if (c && !mlir::isa<mlir::FunctionType>(ft))
      c = coerce(*c, ft, valueNode);
    if (specValue)
      contract_ = false;
    if (!c ||
        !keepsProgram(valueNode, rt, place.text, lendersBack(b, valueNode)))
      return std::nullopt;
    keepsWritable(valueNode, c->value, rt, place.text);
    if (!specValue && !rt.isLentField(*i) &&
        (!linearOverwritten(b, place, ft) || !dropOverwritten(b, place, ft)))
      return std::nullopt;
    // The field holds a value again, as a moved local does once it is
    // assigned (#1225).
    std::string key = place.text;
    for (auto it = parts_.lower_bound({b.get(), key});
         it != parts_.end() && it->first.first == b.get() &&
         llvm::StringRef(it->first.second).starts_with(key);
         ++it)
      if (it->first.second.size() == key.size() ||
          it->first.second[key.size()] == '.')
        moved_.erase(it->second);
    Location l = loc(n);
    // Copied, as a whole record assigned is: `w.y <- w.x` leaves the two
    // apart (#1770).
    if (!specValue && !contract_ && !ghost_)
      c->value = ownArrays(l, c->value);
    llvm::SmallVector<Value> fields;
    for (auto [j, name] : llvm::enumerate(rt.getFieldNames()))
      fields.push_back(
          j == *i ? c->value
                  : create<FieldOp>(l, rt.getFieldTypes()[j], b->value, name)
                        .getResult());
    // The new buffer is apart from the record's other buffers. Their
    // nodes are not at hand, so only their values are compared, and the
    // new one's storage against the record's own.
    if (!specValue && !contract_ && !ghost_ &&
        mlir::isa<SliceType>(c->value.getType())) {
      std::vector<std::tuple<std::string, const Node *, Value>> sources;
      for (auto [j, name] : llvm::enumerate(rt.getFieldNames()))
        if (j != *i)
          sources.emplace_back(name.str(), nullptr, fields[j]);
      sources.emplace_back(place.text, &valueNode, c->value);
      if (!checkApartFields(rt, sources, sources.size() - 1))
        return std::nullopt;
      if (Value bv = bufferOf(c->value))
        // A slice of the field itself replaces what it views (#1973).
        if (auto f = fieldSource(bv).getDefiningOp<FieldOp>();
            f && f.getField() != place.text &&
            sameStorage(fieldSource(f->getOperand(0)), fieldSource(b->value)))
          return fail(valueNode,
                      cat("the field '", place.text, "' of ", typeName(rt),
                          " would share storage with its field '",
                          f.getField().str(),
                          "': a record's borrowed buffers must be apart"));
    }
    b->value = create<RecordOp>(l, rt, fields);
    return unit();
  }
  if (place.kind == NodeKind::Name) {
    BindingPtr b = lookup(place.text);
    if (place.flags == sema::kCellsRefFlag)
      return fail(place, cat("'", place.text,
                             "' is made of atomic cells: write one with "
                             "'atomic_store', as in 'atomic_store release ",
                             place.text, " v'"));
    if (!b)
      return fail(place, cat("unknown name '", place.text, "'"));
    if (b->spec && mlir::isa<ArrayType>(b->type))
      return fail(place, "assigning a whole spec array is not supported "
                         "yet; write its elements");
    if (!b->isMutable)
      return fail(place, cat("'", place.text,
                             "' is not mutable; declare it "
                             "as 'let ",
                             place.text, " : mutable T = ...'"));
    // A whole array is copied into the local's own storage.
    if (auto at = mlir::dyn_cast<ArrayType>(b->type); at && b->writable) {
      R v = genExpr(valueNode, at);
      if (!v)
        return v;
      R c = coerce(*v, at, valueNode);
      if (!c)
        return c;
      if (!notKept(b, place))
        return std::nullopt;
      create<CopyOp>(loc(n), c->value, b->value);
      if (!contract_ && !ghost_) {
        if (holdsViews(at))
          lendElements(b, lendersOf(valueNode));
        rebound(b, valueNode);
        forgetViews(loc(n), {b}, at.getElementType(), b->value);
        // The verifier sees the copy in a slice taken here, `xs.[..]`, but
        // not in one that a call lent (#1921).
        forgetBorrowers(loc(n), b, at.getElementType(), {b->value}, nullptr,
                        false, b->value);
      }
      return unit();
    }
    if (mlir::isa<ArrayType, SliceType>(b->type))
      return fail(place, "assigning a whole array is not supported yet");
    // `h <- twice`: rebinding a mutable function reference (ADR 0071).
    if (auto ft = mlir::dyn_cast<mlir::FunctionType>(b->type);
        ft && b->arrowType) {
      R v = referenceValue(valueNode, arrowOf(*b->arrowType), ft,
                           cat("'", place.text, "'"));
      if (!v)
        return std::nullopt;
      b->value = v->value;
      return unit();
    }
    if (!notLent(b, place, "assigned"))
      return std::nullopt;
    if (!keepsStorage(place, b->type, "it cannot be assigned"))
      return std::nullopt;
    // A spec local's new value is specification, and may read what a
    // counter has spent (#1981).
    bool specValue = b->spec && !contract_ && !ghost_;
    bool savedOk = spentOk_;
    if (specValue)
      contract_ = spentOk_ = true;
    R v = genExpr(valueNode, b->type);
    if (specValue) {
      contract_ = false;
      spentOk_ = savedOk;
    }
    if (!v)
      return v;
    R c = coerce(*v, b->type, valueNode);
    if (!c)
      return c;
    if (!emptiesBox(valueNode) && (!linearOverwritten(b, place, b->type) ||
                                   !dropOverwritten(b, place, b->type)))
      return std::nullopt;
    // The arrays a record holds are copied into storage of this
    // assignment's own: an array a call made in a loop lives in storage
    // the next iteration's call reuses, and the local outlives it.
    if (outlivesLoop(b, valueNode))
      return std::nullopt;
    b->value = contract_ || ghost_ ? c->value : ownArrays(loc(n), c->value);
    debugName(b->value, b->name, b->type, &n);
    addLenders(b->lenders, lendersBack(b, valueNode));
    rebound(b, valueNode);
    moved_.erase(b); // a moved local holds a value again
    for (auto it = parts_.lower_bound({b.get(), ""});
         it != parts_.end() && it->first.first == b.get(); ++it)
      moved_.erase(it->second);
    return unit();
  }
  if (place.kind == NodeKind::Index) {
    const Node &obj = *place.kids[0];
    // `r.f.[i] <- v` writes the buffer the field holds, as
    // `let b = r.f in b.[i] <- v` does.
    if (obj.kind == NodeKind::Field) {
      if (spread_ && !contract_ && !ghost_)
        return fail(obj, "writing a record's buffer in a spread is not "
                         "supported yet; name the buffer (ADR 0060)");
      // `r.hist.[i] <- v` into a spec field is a spec write (ADR 0058).
      bool savedPlace = specPlace_;
      specPlace_ = true;
      specFieldSeen_ = false;
      R buf = genExpr(obj, Type());
      specPlace_ = savedPlace;
      bool specBuffer = specFieldSeen_ && !contract_ && !ghost_;
      if (!buf)
        return buf;
      Type elem = elementType(buf->type);
      if (!elem)
        return fail(obj, cat("only arrays and slices can be indexed, found ",
                             typeName(buf->type)));
      if (isUnit(elem))
        return unitElementStore(place);
      // The record the field chain starts from: an `out` or `inout`
      // parameter, or a writable borrow, lets its buffers be written.
      const Node *root = &obj;
      while (root->kind == NodeKind::Field && !root->kids.empty())
        root = root->kids[0].get();
      BindingPtr rb = root->kind == NodeKind::Name && root->flags.empty()
                          ? lookup(root->text)
                          : nullptr;
      // A spec field of a mutable local record is its own spec state. What
      // else a mutable record holds may be written as through a slice of it,
      // `let s : mutable = y.a` (#2589): wroteThrough refuses what the function
      // may only read.
      bool held = !contract_ && !ghost_ && rb && !rb->spec &&
                  loanIn(obj).empty() && writableArgument(obj);
      if (!writable(obj) && !(rb && writableValue(*rb)) && !held &&
          !(specBuffer && rb && rb->isMutable))
        return fail(obj, "cannot write to this buffer: its record must be "
                         "an 'out' or 'inout' parameter or a writable "
                         "borrow");
      if (specBuffer) {
        contract_ = true;
        auto idx = genIndexValue(*place.kids[1]);
        R v = idx ? genExpr(valueNode, elem) : std::nullopt;
        R c = v ? coerce(*v, elem, valueNode) : std::nullopt;
        contract_ = false;
        if (!c)
          return std::nullopt;
        if (!keepsType(loc(n), c->value, elem, "the element", Keep::slot,
                       /*spec=*/true))
          return std::nullopt;
        create<StoreOp>(loc(n), c->value, buf->value, *idx);
        return unit();
      }
      auto idx = genIndexValue(*place.kids[1]);
      if (!idx)
        return std::nullopt;
      R v = genExpr(valueNode, elem);
      if (!v)
        return v;
      R c = coerce(*v, elem, valueNode);
      if (!c)
        return c;
      if (!keepsType(loc(n), c->value, elem, "the element"))
        return std::nullopt;
      fillElement(create<StoreOp>(loc(n), c->value, buf->value, *idx), elem);
      if (rb)
        lendInto(rb, elementLenders(valueNode, elem));
      if (rb && (!notKept(rb, obj) || !wroteThrough(obj, rb, buf->value, elem)))
        return std::nullopt;
      if (rb) {
        forgetBorrowers(loc(n), rb, elem, {}, nullptr, false, buf->value);
        if (viewsStorage(elem))
          viewsOf(rb, valueNode);
        forgetViews(loc(n), {rb}, elem, buf->value);
      }
      return unit();
    }
    if (obj.kind != NodeKind::Name)
      return fail(obj, "only a named array or slice can be written");
    BindingPtr b = lookup(obj.text);
    if (!b) {
      if (obj.flags == sema::kCellsRefFlag)
        return fail(obj, cat("'", obj.text,
                             "' is made of atomic cells: write one with "
                             "'atomic_store', as in 'atomic_store release ",
                             obj.text, ".[i] v'"));
      if (consts_.contains(obj.text) || texts_.contains(obj.text) ||
          embeds_.contains(obj.text))
        return fail(obj, cat("cannot write to '", obj.text,
                             "': it is fixed read-only data"));
      return fail(obj, cat("unknown name '", obj.text, "'"));
    }
    Type elem = elementType(b->type);
    if (!elem)
      return fail(obj, cat("only arrays and slices can be indexed, found ",
                           typeName(b->type)));
    if (isUnit(elem))
      return unitElementStore(place);
    // An element is read as a copy, so a slice of an array in one views that.
    auto ofCopy = [&] {
      StorageKey key = storageKey(b->value);
      Type t = key.first.getType();
      for (llvm::StringRef f : key.second) {
        auto rt = mlir::cast<RecordType>(t);
        t = rt.getFieldTypes()[*rt.fieldIndex(f)];
      }
      return key.first.getDefiningOp<LoadOp>() && mlir::isa<ArrayType>(t);
    };
    if (!writableBuffer(*b) && b->isMutable && !b->isParam && ofCopy())
      return fail(obj, cat("cannot write to '", obj.text,
                           "': it is a slice of a copy, since reading an "
                           "element copies it; write the element itself, as "
                           "in 'xs.[i].a.[j] <- v'"));
    if (!writableBuffer(*b))
      return fail(obj,
                  cat("cannot write to '", obj.text, "': ",
                      (b->isParam     ? "declare the parameter 'out' or 'inout'"
                       : b->isMutable ? "what it holds was borrowed read-only"
                                      : "declare the local 'mutable'")));
    // A lambda that captures the buffer reads it until its last use.
    if (!contract_ && !ghost_)
      for (const auto &scope : scopes_)
        for (const auto &[name, x] : scope)
          if (x->closure && llvm::is_contained(x->lenders, b))
            if (const Node *use = usedAfter(x, obj))
              return fail(obj, cat("'", b->name, "' is lent to '", x->name,
                                   "', so it cannot be assigned here; ",
                                   stillUsed(x, obj, use),
                                   ", and a borrow lasts until its last "
                                   "use"));
    // A write to spec state is specification: its index and value may
    // read spec state, and codegen erases it (ADR 0058). A spec write
    // is per-thread state, so it is no spread's ownership goal.
    if (b->spec && !contract_ && !ghost_) {
      contract_ = true;
      auto idx = genIndexValue(*place.kids[1]);
      R v = idx ? genExpr(valueNode, elem) : std::nullopt;
      R c = v ? coerce(*v, elem, valueNode) : std::nullopt;
      contract_ = false;
      if (!c)
        return std::nullopt;
      if (!keepsType(loc(n), c->value, elem, "the element", Keep::slot,
                     /*spec=*/true))
        return std::nullopt;
      create<StoreOp>(loc(n), c->value, b->value, *idx);
      return unit();
    }
    auto idx = genIndexValue(*place.kids[1]);
    if (!idx)
      return std::nullopt;
    if (!ownedHere(place, b, *idx, true))
      return std::nullopt;
    R v = genExpr(valueNode, elem);
    if (!v)
      return v;
    R c = coerce(*v, elem, valueNode);
    if (!c)
      return c;
    if (!keepsType(loc(n), c->value, elem, "the element"))
      return std::nullopt;
    fillElement(create<StoreOp>(loc(n), c->value, b->value, *idx), elem);
    lendInto(b, elementLenders(valueNode, elem));
    lentByState(b, loc(n), c->value, valueNode);
    if (!notKept(b, obj) || !wroteThrough(obj, b, b->value, elem))
      return std::nullopt;
    forgetBorrowers(loc(n), b, elem, {}, nullptr, false, b->value);
    if (viewsStorage(elem))
      viewsOf(b, valueNode);
    forgetViews(loc(n), {b}, elem, b->value);
    return unit();
  }
  return fail(place, "only a name or an element can be assigned");
}

} // namespace pia::irgen
