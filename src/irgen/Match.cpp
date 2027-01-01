// Gen's methods for variants and matches.
#include "irgen/Gen.h"

namespace pia::irgen {

// The instance of the generic that owns constructor `name`, when the
// expected type is one.
Type Gen::instanceFor(const std::string &name, Type expected) {
  const sema::GenericCtor *g = types_.genericCtor(name);
  const sema::Instance *inst = expected ? types_.instanceOf(expected) : nullptr;
  return g && inst && inst->generic == g->generic ? expected : Type();
}

// The constructor `name` builds: of its own variant, or of the instance
// of its generic that the expected type or the payload's type gives.
const sema::Ctor *Gen::ctorFor(const Node &at, const std::string &name,
                               Type expected, std::optional<Type> payload) {
  if (const sema::Ctor *c = types_.ctor(name))
    return c;
  const sema::GenericCtor *g = types_.genericCtor(name);
  if (!g) {
    fail(at, cat("unknown constructor '", name, "'"));
    return nullptr;
  }
  Type variant = instanceFor(name, expected);
  if (!variant) {
    const sema::Generic *gen = types_.generic(g->generic);
    std::map<std::string, Type> bound;
    if (payload && *payload && g->payload &&
        !types_.unify(*g->payload, *payload, gen->params, bound)) {
      fail(at, cat("cannot tell which ", g->generic, " '", name,
                   "' builds from a payload of type ", typeName(*payload)));
      return nullptr;
    }
    llvm::SmallVector<Type> args;
    for (const std::string &p : gen->params) {
      auto it = bound.find(p);
      if (it == bound.end()) {
        fail(at,
             cat("cannot tell which ", g->generic, " '", name, "' builds: '", p,
                 "' is unknown; give the type, as "
                 "in 'let r : ",
                 g->generic, " ... = ", name, " ...'"));
        return nullptr;
      }
      args.push_back(it->second);
    }
    variant = types_.instantiate(g->generic, args, at.loc);
    if (!variant)
      return nullptr;
  }
  const sema::Ctor *c = types_.ctorIn(name, variant);
  if (!c)
    fail(at, cat("internal error: no constructor '", name, "' in ",
                 typeName(variant)));
  return c;
}

// The constructors of every variant in `t`, by the name of its record: a
// record type does not say which of its tags is which (`pia_test_show`).
void Gen::shownVariants(Type t, std::set<std::string> &seen,
                        llvm::SmallVectorImpl<mlir::NamedAttribute> &out) {
  while (mlir::isa<ArrayType, SliceType>(t))
    t = mlir::isa<ArrayType>(t) ? mlir::cast<ArrayType>(t).getElementType()
                                : mlir::cast<SliceType>(t).getElementType();
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt && !mlir::isa<RecType>(t))
    return;
  if (!seen.insert(typeName(t)).second)
    return;
  std::vector<const sema::Ctor *> ctors = types_.ctorsOf(t);
  llvm::SmallVector<mlir::Attribute> names;
  names.reserve(ctors.size());
  for (const sema::Ctor *c : ctors) {
    names.push_back(b_.getStringAttr(c->name));
    if (c->payload)
      shownVariants(c->payload, seen, out);
  }
  if (rt && !ctors.empty())
    out.push_back(b_.getNamedAttr(rt.getName(), b_.getArrayAttr(names)));
  if (rt && ctors.empty())
    for (Type field : rt.getFieldTypes())
      shownVariants(field, seen, out);
}

// `payload` with the constructor `ctor`. Code marks what it makes, since it
// proved that the payload is of its type (keepsType), which a contract or a
// lemma did not.
Value Gen::makeRec(Location l, RecType rec, llvm::StringRef ctor,
                   mlir::ValueRange payload) {
  auto made = create<RecMakeOp>(l, rec, b_.getStringAttr(ctor), payload);
  if (!contract_ && !ghost_)
    made->setAttr("pia.kept", b_.getUnitAttr());
  return made.getResult();
}

// A variant value: its tag, the payload in its constructor's field, and a
// fixed value in every other payload field, which nothing reads.
R Gen::genCtor(const Node &n, const sema::Ctor &c, std::optional<TV> payload) {
  Location l = loc(n);
  // A recursive variant (ADR 0047) is built by its constructor's name.
  if (auto rec = mlir::dyn_cast<RecType>(c.variant)) {
    llvm::SmallVector<Value> operands;
    if (payload && c.payload) {
      if (!keepsType(l, payload->value, c.payload,
                     cat("the payload of '", c.name, "'"), Keep::payload))
        return std::nullopt;
      operands.push_back(payload->value);
    }
    return TV{makeRec(l, rec, c.name, operands), rec};
  }
  auto rt = mlir::cast<RecordType>(c.variant);
  llvm::SmallVector<Value> fields;
  for (auto [name, ft] : llvm::zip(rt.getFieldNames(), rt.getFieldTypes())) {
    if (name.getValue() == "tag") {
      fields.push_back(
          create<ConstantOp>(l, ft,
                             b_.getIntegerAttr(b_.getIntegerType(kWidth),
                                               llvm::APInt(kWidth, c.tag))));
    } else if (name.getValue() == c.name && payload) {
      fields.push_back(payload->value);
    } else {
      Value d = defaultValue(l, ft);
      if (!d)
        return fail(n, cat("cannot build a value of ", typeName(ft),
                           " for an unused payload"));
      fields.push_back(d);
    }
  }
  return TV{create<RecordOp>(l, rt, fields).getResult(), rt};
}

// The tag of the constructor that carries a reference, when `t` is a
// variant of two constructors, one with no payload and one whose
// payload is only a function reference, perhaps inside one-field
// records such as a distinct arrow type (ADR 0071, amendment of
// 2026-11-28). Such a value crosses the C boundary as one address, zero
// for the constructor without a payload.
std::optional<unsigned> Gen::oneAddressTag(Type t) {
  std::vector<const sema::Ctor *> ctors = types_.ctorsOf(t);
  if (ctors.size() != 2)
    return std::nullopt;
  const sema::Ctor *some = ctors[0]->payload ? ctors[0] : ctors[1];
  const sema::Ctor *none = some == ctors[0] ? ctors[1] : ctors[0];
  if (none->payload || !some->payload)
    return std::nullopt;
  Type leaf = some->payload;
  while (auto r = mlir::dyn_cast<RecordType>(leaf)) {
    if (r.getFieldTypes().size() != 1 || types_.isVariant(r))
      return std::nullopt;
    leaf = r.getFieldTypes()[0];
  }
  if (!mlir::isa<mlir::FunctionType>(leaf))
    return std::nullopt;
  return some->tag;
}

// Where a value of `t` holds an `option` of a reference, as pairs of
// its tag's leaf, in the order ScalarizeRecords gives a record's leaves,
// and the tag of the constructor with the reference; null when it holds
// none. A buffer's elements keep their own layout.
mlir::DenseI64ArrayAttr Gen::oneAddresses(Type t) {
  llvm::SmallVector<int64_t> marks;
  int64_t leaf = 0;
  std::function<void(Type)> walk = [&](Type u) {
    if (auto tag = oneAddressTag(u)) {
      marks.append({leaf, int64_t(*tag)});
      leaf += 2;
      return;
    }
    if (auto r = mlir::dyn_cast<RecordType>(u)) {
      for (Type f : r.getFieldTypes())
        walk(f);
      return;
    }
    llvm::SmallVector<Type> leaves;
    transforms::recordLeaves(u, leaves);
    leaf += leaves.size();
  };
  walk(t);
  if (marks.empty())
    return {};
  return b_.getDenseI64ArrayAttr(marks);
}

// A function reference that nothing calls, for an unused payload of a
// variant (ADR 0071): the address of a private function per type, which
// returns its result's default. Only the constructor's own payload is
// ever read, so no call reaches it.
Value Gen::placeholderReference(Location l, mlir::FunctionType ft) {
  std::string symbol = cat("pia$no_function$", placeholders_.size());
  if (auto it = placeholders_.find(ft.getAsOpaquePointer());
      it != placeholders_.end())
    symbol = it->second;
  else {
    placeholders_[ft.getAsOpaquePointer()] = symbol;
    mlir::OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToEnd(module_.getBody());
    auto fn = create<mlir::func::FuncOp>(l, symbol, ft);
    fn.setPrivate();
    b_.setInsertionPointToStart(fn.addEntryBlock());
    llvm::SmallVector<Value> rets;
    for (Type r : ft.getResults())
      rets.push_back(defaultValue(l, r));
    create<mlir::func::ReturnOp>(l, rets);
  }
  return create<mlir::func::ConstantOp>(
             l, ft, mlir::FlatSymbolRefAttr::get(b_.getContext(), symbol))
      .getResult();
}

// Some value of `t`: its lowest integer, false, an empty slice, an
// arbitrary spec-only value, or a record of those.
Value Gen::defaultValue(Location l, Type t) {
  if (auto it = mlir::dyn_cast<IntType>(t)) {
    llvm::APInt v = it.contains(llvm::APInt(kWidth, 0))
                        ? llvm::APInt(kWidth, 0)
                        : it.getLo().sextOrTrunc(kWidth);
    return create<ConstantOp>(l, it,
                              b_.getIntegerAttr(b_.getIntegerType(kWidth), v));
  }
  if (isBool(t))
    return boolConst(l, false);
  // A spec-only `int`, such as a block's owner (ADR 0041): 0, exactly.
  if (mlir::isa<UnboundedIntType>(t)) {
    llvm::APInt zero(kWidth, 0);
    Type z = IntType::get(&ctx_, zero, zero);
    Value c = create<ConstantOp>(
        l, z, b_.getIntegerAttr(b_.getIntegerType(kWidth), zero));
    return create<ExactConvertOp>(l, t, c);
  }
  // A theory's sort or a real, such as an allocator's spec-only heap: a
  // value the verifier knows nothing of, since nothing reads it, and
  // codegen erases it.
  if (mlir::isa<SortType, RealType>(t))
    return create<ArbitraryOp>(l, t).getResult();
  if (auto st = mlir::dyn_cast<SliceType>(t))
    return create<EmptyOp>(l, st).getResult();
  if (auto ft = mlir::dyn_cast<mlir::FunctionType>(t))
    return placeholderReference(l, ft);
  // An array of integers: constant data of each element's default.
  if (auto at = mlir::dyn_cast<ArrayType>(t)) {
    Type et = at.getElementType();
    llvm::SmallVector<mlir::Attribute> values;
    llvm::APInt v(kWidth, 0);
    if (auto it = mlir::dyn_cast<IntType>(et)) {
      if (!it.contains(v))
        v = it.getLo().sextOrTrunc(kWidth);
    } else if (isBool(et)) {
      // Constant data holds integers; zeroed storage is every `false`.
      return create<RegionOp>(l, at).getResult();
    } else {
      return Value();
    }
    for (uint64_t i = 0; i < at.getLength(); ++i)
      values.push_back(b_.getIntegerAttr(b_.getIntegerType(kWidth), v));
    return create<ConstArrayOp>(l, at, b_.getArrayAttr(values),
                                mlir::StringAttr())
        .getResult();
  }
  if (auto rt = mlir::dyn_cast<RecordType>(t)) {
    llvm::SmallVector<Value> fields;
    for (Type ft : rt.getFieldTypes()) {
      Value d = defaultValue(l, ft);
      if (!d)
        return Value();
      fields.push_back(d);
    }
    return create<RecordOp>(l, rt, fields).getResult();
  }
  // A recursive value (ADR 0047): a constructor that needs no value of
  // the type, which inhabitation guarantees, such as `Leaf`, or one
  // whose payload has a default without one, such as an empty vec.
  if (auto rec = mlir::dyn_cast<RecType>(t)) {
    if (!defaulting_.insert(t).second)
      return Value();
    Value out;
    // One with no `where` to meet, if there is one.
    std::vector<const sema::Ctor *> ctors = types_.ctorsOf(rec);
    std::stable_partition(ctors.begin(), ctors.end(), [&](const sema::Ctor *c) {
      return !c->payload || !holdsRefined(c->payload);
    });
    for (const sema::Ctor *c : ctors) {
      llvm::SmallVector<Value> payload;
      if (c->payload) {
        llvm::SmallVector<int64_t> leaves = startingLeaves(l, c->payload);
        llvm::ArrayRef<int64_t> rest = leaves;
        Value d = holdsRefined(c->payload) ? fromLeaves(l, c->payload, rest)
                                           : defaultValue(l, c->payload);
        if (!d)
          continue;
        if (!keepsType(l, d, c->payload, cat("the payload of '", c->name, "'"),
                       Keep::madePayload))
          break;
        payload.push_back(d);
      }
      out = makeRec(l, rec, c->name, payload);
      break;
    }
    defaulting_.erase(t);
    return out;
  }
  return Value();
}

// `match e with | C x -> a | D -> b | _ -> c` on a variant. It becomes a
// chain of `if`s on the tag, each arm binding its payload, so carried
// mutable locals and result types work as they do for `if`. The arms must
// cover every constructor, and none may be redundant.
R Gen::genMatch(const Node &n, Type expected) {
  lastEmptied_ = {};
  // A named scrutinee may have parts moved out already: its pattern
  // checks the parts it takes (genRecordMatch).
  std::vector<std::string> path;
  bool saved = matchSource_;
  matchSource_ = placeOf(*n.kids[0], path) != nullptr;
  R s = genExpr(*n.kids[0], Type());
  matchSource_ = saved;
  if (!s)
    return s;
  // A match on `take b d` or `consume b`: `b` is emptied in the `Ok`
  // arms only.
  BindingPtr emptied;
  if (lastEmptied_.first)
    for (const syntax::NodePtr &k : n.kids[0]->kids)
      if (k.get() == lastEmptied_.second)
        emptied = lastEmptied_.first;
  lastEmptied_ = {};
  // A temporary is given a name for the match, so that what its patterns
  // leave of it is dropped at the match's end as a local's is (#1704).
  if (!emptied && temporary(*n.kids[0]) && droppable(s->type))
    return withOwned(n, *s, expected);
  if (auto rt = mlir::dyn_cast<RecordType>(s->type);
      rt && !types_.isVariant(rt))
    return genRecordMatch(n, *s, rt, expected);
  if (isText(s->type))
    return genTextMatch(n, *s, expected);
  if (!types_.isVariant(s->type))
    return fail(*n.kids[0], cat("'match' on ", typeName(s->type),
                                " is not supported yet; it works on "
                                "variants, records and strings of bytes"));
  std::vector<const sema::Ctor *> ctors = types_.ctorsOf(s->type);
  std::string hidden = cat("#match", matchCounter_++);
  // Matching a value this function only borrows binds its payload as a
  // borrow: the caller still owns it, so the arm must not drop it
  // (#1241).
  bool borrowedSource = false;
  if (!contract_ && !ghost_) {
    std::vector<std::string> p;
    if (BindingPtr root = placeOf(*n.kids[0], p))
      borrowedSource =
          !root->refMode.empty() || root->borrowedPart ||
          (root->isParam && !sema::hasModifier(root->modifiers, "moved"));
    // What a loan a record field holds reads is borrowed too (ADR 0105).
    borrowedSource |= lentReads_.count(n.kids[0].get()) > 0;
  }
  if (borrowedSource && lentReads_.count(n.kids[0].get()))
    unconsume(*n.kids[0]);
  // Reading a borrowed @linear value, or one with a drop, to test its tag
  // moves nothing out of it (#1279); its payloads are loans, checked in
  // `consumed`.
  if (borrowedSource && owning(s->type))
    unconsume(*n.kids[0]);

  // Each arm: the constructor it tests (null for a catch-all) and the name
  // it binds (empty for none, or `_`).
  struct ArmInfo {
    const sema::Ctor *ctor = nullptr;
    std::string bind;
    std::string as; // `p as x` binds `x` to the whole value
    syntax::SourceLoc asAt;
    const Node *contracts = nullptr; // `requires` and `ensures` (ADR 0035)
    const Node *body = nullptr;
    const Node *at = nullptr;
    // A record or tuple pattern on the payload, `Ok (e, found)`, which
    // takes apart the payload bound to `bind` (ADR 0112).
    const Node *payloadPattern = nullptr;
    // "borrowed" or "inout" when `Some (borrowed x)` or `Some (inout x)`
    // binds the payload as a ref to the matched value in place.
    std::string mode;
    // The constructor as written, which an `inout` binder's write back
    // applies to its final value.
    std::string ctorName;
  };
  std::vector<ArmInfo> arms;
  std::set<std::string> covered;
  bool catchAll = false;
  for (size_t i = 1; i < n.kids.size(); ++i) {
    const Node &arm = *n.kids[i];
    const Node &pat = corePattern(*arm.kids[0]);
    ArmInfo a;
    if (arm.kids.size() > 2)
      a.contracts = arm.kids[2].get();
    if (arm.kids[0]->kind == NodeKind::PAs) {
      a.as = arm.kids[0]->text;
      a.asAt = arm.kids[0]->loc;
    }
    a.body = arm.kids[1].get();
    a.at = &pat;
    if (catchAll)
      return fail(pat, "this arm is never reached: an earlier arm "
                       "matches everything");
    if (pat.kind == NodeKind::PVar && !types_.isCtorName(pat.text)) {
      if (pat.flags == "borrowed" || pat.flags == "inout")
        return fail(pat, cat("a '", pat.flags,
                             "' binder on a variant is "
                             "not supported yet; bind it by value, or "
                             "'moved'"));
      catchAll = true;
      if (pat.text != "_")
        a.bind = pat.text;
      else if (a.as.empty() && !borrowedSource && !contract_ && !ghost_)
        for (const sema::Ctor *c : ctors)
          if (!covered.count(c->name) && c->payload && isLinear(c->payload))
            return fail(pat, cat("this arm drops the @linear payload of '",
                                 c->name, "'; match '", c->name,
                                 "' with a name and consume it"));
    } else if (pat.kind == NodeKind::PVar || (pat.kind == NodeKind::PCtor)) {
      const sema::Ctor *c = types_.ctorIn(pat.text, s->type);
      if (!c && !types_.isCtorName(pat.text))
        return fail(pat, cat("unknown constructor '", pat.text, "'"));
      if (!c) {
        if (const sema::Ctor *other = types_.ctor(pat.text))
          return fail(pat, cat("'", pat.text, "' is a constructor of ",
                               typeName(other->variant), ", not of ",
                               typeName(s->type)));
        return fail(pat, cat("'", pat.text, "' is not a constructor of ",
                             typeName(s->type)));
      }
      if (covered.count(c->name))
        return fail(pat, cat("'", c->name,
                             "' is already matched by an "
                             "earlier arm"));
      size_t subs = pat.kind == NodeKind::PCtor ? pat.kids.size() : 0;
      // `Ok ()` matches a constructor whose payload is unit.
      bool unitSub = subs == 1 && !c->payload &&
                     pat.kids[0]->kind == NodeKind::PLit &&
                     pat.kids[0]->text == "()";
      // In a generic's instance at unit, a name in `Ok v` stands for `()`.
      if (subs == 1 && !c->payload && types_.standsForUnit() &&
          pat.kids[0]->kind == NodeKind::PVar &&
          !types_.isCtorName(pat.kids[0]->text)) {
        unitSub = true;
        a.body = keep(withUnit(*a.body, pat.kids[0]->text));
        if (a.contracts)
          a.contracts = keep(withUnit(*a.contracts, pat.kids[0]->text));
      }
      if (subs > (c->payload || unitSub ? 1u : 0u))
        return fail(pat, cat("'", c->name, "' has ",
                             (c->payload ? "one payload" : "no payload")));
      if (subs == 1 && !unitSub) {
        const Node &sub = *pat.kids[0];
        // A constructor that is its variant's only one matches every
        // payload, as `OutOfMemory` does in `Err OutOfMemory`.
        bool only = sub.kind == NodeKind::PVar &&
                    types_.ctorIn(sub.text, c->payload) &&
                    types_.ctorsOf(c->payload).size() == 1;
        if (sub.kind == NodeKind::PRecord || sub.kind == NodeKind::PTyped) {
          a.bind = droppable(c->payload) ? ownedName()
                                         : cat("#pat", matchCounter_++);
          a.payloadPattern = &sub;
          covered.insert(c->name);
          a.ctor = c;
          arms.push_back(a);
          continue;
        }
        if (sub.kind == NodeKind::PVar &&
            (sub.flags == "borrowed" || sub.flags == "inout")) {
          a.mode = sub.flags;
          a.ctorName = pat.text;
        }
        if (!only &&
            (sub.kind != NodeKind::PVar || types_.isCtorName(sub.text)))
          return fail(sub, "only a name, '_' or a variant's only "
                           "constructor can match a payload for now");
        if (!only && sub.text != "_")
          a.bind = sub.text;
        // A borrowed scrutinee, or one a contract reads, gives up
        // nothing, so '_' drops nothing either (#1279).
        if (!only && sub.text == "_" && a.as.empty() && isLinear(c->payload) &&
            !borrowedSource && !contract_ && !ghost_)
          return fail(sub, "'_' drops this @linear payload; bind it with a "
                           "name and consume it");
      }
      covered.insert(c->name);
      a.ctor = c;
    } else {
      return fail(pat, "this pattern is not supported yet; match a "
                       "constructor, a name or '_'");
    }
    arms.push_back(a);
  }
  // An arm that takes a payload, or the whole value, with a drop takes it
  // out of a named scrutinee, which is then consumed in every arm: an arm
  // that leaves its payload to `_` drops it there. Where no arm takes
  // anything, the match only read the value, which stays whole and is
  // dropped by its own scope (#1703, #1704).
  if (!borrowedSource && !contract_ && !ghost_ && droppable(s->type)) {
    bool takes = false;
    for (const ArmInfo &a : arms)
      takes |= a.mode.empty() &&
               (!a.as.empty() ||
                (!a.bind.empty() && (!a.ctor || droppable(a.ctor->payload))));
    if (!takes) {
      unconsume(*n.kids[0]);
    } else {
      for (ArmInfo &a : arms) {
        if (!a.bind.empty() || !a.as.empty())
          continue;
        bool left = a.ctor && droppable(a.ctor->payload);
        if (!a.ctor)
          for (const sema::Ctor *c : ctors)
            left |= !covered.count(c->name) && droppable(c->payload);
        if (left)
          a.bind = ownedName();
      }
    }
  }
  // A `borrowed` or `inout` payload binder (ADR 0112, section 2) refers
  // to the payload in place: a loan of the matched value, which must be a
  // named value or a field of one, and which the match then leaves
  // whole. An `inout` one writes back as `place <- Ctor x` at its last
  // use, so the arm keeps the tag, and needs a place it may assign.
  std::vector<std::string> refBase;
  BindingPtr refRoot;
  {
    bool refs = false, moves = false;
    for (const ArmInfo &a : arms) {
      if (!a.mode.empty())
        refs = true;
      else if (!a.bind.empty() && a.ctor && a.ctor->payload &&
               owning(a.ctor->payload))
        moves = true;
    }
    if (refs && !contract_ && !ghost_) {
      refRoot = placeOf(*n.kids[0], refBase);
      for (const ArmInfo &a : arms) {
        if (a.mode.empty())
          continue;
        if (!refRoot)
          return fail(*a.at, cat("'", a.bind, "' is bound '", a.mode,
                                 "', a ref to the "
                                 "matched value's payload in place, but "
                                 "that value is a temporary; bind it with "
                                 "'let' first, or bind '",
                                 a.bind, "' by value"));
        if (a.mode != "inout")
          continue;
        if (refBase.size() > 1)
          return fail(*a.at, cat("'", a.bind,
                                 "' is bound 'inout', which writes the "
                                 "payload back into the matched value, "
                                 "and only a named value or one field of "
                                 "one can be assigned; bind the record "
                                 "that holds it with 'let { inout ...; _ "
                                 "}' first"));
        if (!refRoot->isMutable)
          return fail(*a.at, cat("'", a.bind,
                                 "' is bound 'inout', which writes the "
                                 "payload back into '",
                                 refRoot->name, "', and '", refRoot->name,
                                 "' is not mutable; take it 'inout "
                                 "mutable', or declare it 'let ",
                                 refRoot->name, " : mutable T = ...'"));
      }
      if (moves)
        return fail(n, "a 'match' that both refers to a payload and "
                       "moves one out is not supported yet; bind every "
                       "payload 'borrowed' or 'inout', or none");
      unconsume(*n.kids[0]);
    }
  }
  if (!catchAll) {
    std::string missing;
    for (const sema::Ctor *c : ctors)
      if (!covered.count(c->name))
        missing += (missing.empty() ? "" : ", ") + c->name;
    if (!missing.empty())
      return fail(n, cat("the match does not cover ", missing,
                         "; add an arm for each, or '_'"));
  } else if (covered.size() == ctors.size()) {
    return fail(*arms.back().at, "this arm is never reached: the arms "
                                 "before it cover every constructor");
  }

  // The chain, built as syntax over the hidden name: the last arm needs
  // no test, since the arms are exhaustive.
  syntax::SourceLoc at = n.loc;
  auto hiddenName = [&]() {
    return syntax::makeNode(NodeKind::Name, at, hidden);
  };
  auto letIn = [&](const std::string &name, syntax::SourceLoc l,
                   syntax::NodePtr value, syntax::NodePtr body) {
    auto let = syntax::makeNode(NodeKind::LetIn, l, name);
    madeLets_.insert(let.get());
    if (borrowedSource)
      borrowedLets_.insert(let.get());
    let->add(syntax::makeNode(NodeKind::Params, l));
    let->add(syntax::makeNode(NodeKind::None, l));
    let->add(syntax::makeNode(NodeKind::Contracts, l));
    let->add(std::move(value));
    let->add(std::move(body));
    return let;
  };
  bool tail = !frames_.empty() && frames_.back().tails.count(&n);
  auto armBody = [&](const ArmInfo &a) -> syntax::NodePtr {
    syntax::NodePtr body = syntax::clone(*a.body);
    if (a.contracts)
      body = withArmContracts(*a.contracts, std::move(body));
    // An arm of a match that ends its scope ends it too, so a `?` there
    // can end it as well.
    if (tail)
      addTails(*body);
    if (a.payloadPattern) {
      auto m = syntax::makeNode(NodeKind::Match, a.payloadPattern->loc);
      m->flags = "let";
      m->add(syntax::makeNode(NodeKind::Name, a.payloadPattern->loc, a.bind));
      auto arm = syntax::makeNode(NodeKind::Arm, a.payloadPattern->loc);
      arm->add(syntax::clone(*a.payloadPattern));
      arm->add(std::move(body));
      m->add(std::move(arm));
      body = std::move(m);
    }
    if (!a.bind.empty()) {
      syntax::NodePtr value;
      if (a.ctor) {
        value = syntax::makeNode(NodeKind::Apply, a.at->loc);
        auto fn = syntax::makeNode(NodeKind::Name, a.at->loc, "#payload");
        fn->flags = "prelude";
        value->add(std::move(fn));
        value->add(hiddenName());
        value->add(syntax::makeNode(NodeKind::Name, a.at->loc, a.ctor->name));
      } else {
        value = hiddenName();
      }
      body = letIn(a.bind, a.at->loc, std::move(value), std::move(body));
      if (!a.mode.empty() && refRoot)
        refLets_[body.get()] = {refRoot, refBase, a.mode, n.kids[0].get(),
                                a.ctorName};
    }
    if (!a.as.empty()) {
      body = letIn(a.as, a.asAt, hiddenName(), std::move(body));
      // `Yes f as whole`: `f` owns the payload, so `whole` only reads it.
      if (!a.bind.empty() && (!a.ctor || owning(a.ctor->payload)))
        borrowedLets_.insert(body.get());
    }
    if (emptied && a.ctor && a.ctor->name == "Err")
      unmoveAt_[body.get()] = emptied;
    return body;
  };
  syntax::NodePtr chain = armBody(arms.back());
  for (size_t i = arms.size() - 1; i-- > 0;) {
    auto test = syntax::makeNode(NodeKind::Apply, arms[i].at->loc);
    auto fn = syntax::makeNode(NodeKind::Name, arms[i].at->loc, "#is");
    fn->flags = "prelude";
    test->add(std::move(fn));
    test->add(hiddenName());
    test->add(
        syntax::makeNode(NodeKind::Name, arms[i].at->loc, arms[i].ctor->name));
    auto ifNode = syntax::makeNode(NodeKind::If, arms[i].at->loc);
    ifNode->add(std::move(test));
    ifNode->add(armBody(arms[i]));
    ifNode->add(std::move(chain));
    chain = std::move(ifNode);
  }
  pushScope();
  {
    BindingPtr h = bind(hidden, s->value, s->type, false);
    h->lenders = lendersOf(*n.kids[0]);
    nameArrays(h, *n.kids[0]);
    h->writable = writable(*n.kids[0]);
  }
  R r = genExpr(*chain, expected);
  popScope();
  passLenders(n, *chain);
  matchTrees_.push_back(std::move(chain)); // diagnostics may point into it
  return r;
}

// Whether `n`'s value is a temporary: neither a place, an element of a
// buffer, nor what a loan a record field holds reads, so nothing else
// owns it.
bool Gen::temporary(const Node &n) {
  if (contract_ || ghost_ || specPlace_ || lentReads_.count(&n))
    return false;
  const Node *at = &n;
  while (at->kind == NodeKind::Field && !at->kids.empty())
    at = at->kids[0].get();
  return at->kind != NodeKind::Name && at->kind != NodeKind::Index;
}

// `n`, whose first child is a temporary with the value `s`, with that
// value in a local of its own, which the end of `n` drops.
R Gen::withOwned(const Node &n, const TV &s, Type expected) {
  std::string held = cat("#match", matchCounter_++), name = ownedName();
  auto let = syntax::makeNode(NodeKind::LetIn, n.loc, name);
  madeLets_.insert(let.get());
  let->add(syntax::makeNode(NodeKind::Params, n.loc));
  let->add(syntax::makeNode(NodeKind::None, n.loc));
  let->add(syntax::makeNode(NodeKind::Contracts, n.loc));
  let->add(syntax::makeNode(NodeKind::Name, n.loc, held));
  syntax::NodePtr body = syntax::clone(n);
  body->kids[0] = syntax::makeNode(NodeKind::Name, n.kids[0]->loc, name);
  let->add(std::move(body));
  const Node &made = *keep(std::move(let));
  if (!frames_.empty() && frames_.back().tails.count(&n))
    addTails(made);
  pushScope();
  {
    BindingPtr h = bind(held, s.value, s.type, false);
    h->lenders = lendersOf(*n.kids[0]);
    h->writable = writable(*n.kids[0]);
  }
  R r = genExpr(made, expected);
  popScope();
  passLenders(n, made);
  return r;
}

// `match r with | { a; b = x } -> e` on a record: binds its fields, as
// `let a = r.a in let x = r.b in e`. Matching consumes `r`, so this is
// how a @linear record is finally taken apart (#56). A tuple is the record
// whose fields are `_0`, `_1`, ... (ADR 0112), so `let a, b = t in e` and
// `| (0, y) -> e` come here too: a field's pattern may be a name, `_`, a
// typed name, a nested record or tuple, or, when a later arm matches
// every value, a literal, which the arm tests.
R Gen::genRecordMatch(const Node &n, const TV &s, RecordType rt,
                      Type expected) {
  std::string hidden = cat("#match", matchCounter_++);
  struct ArmShape {
    std::vector<RecordBind> binds;
    std::vector<std::pair<std::vector<std::string>, const Node *>>
        tests; // field path, literal
    const Node *arm = nullptr;
  };
  std::vector<ArmShape> shapes;
  for (size_t k = 1; k < n.kids.size(); ++k) {
    const Node &arm = *n.kids[k];
    if (arm.kids.size() > 2 && !arm.kids[2]->kids.empty())
      return fail(*arm.kids[2], "arm contracts on a record 'match' are not "
                                "supported yet");
    ArmShape shape;
    shape.arm = &arm;
    if (!recordPattern(*arm.kids[0], rt, {}, /*top=*/true, shape.binds,
                       shape.tests))
      return std::nullopt;
    if (!shapes.empty() && shapes.back().tests.empty())
      return fail(*arm.kids[0], "this arm is never reached: an earlier arm "
                                "matches every value");
    shapes.push_back(std::move(shape));
  }
  if (!shapes.back().tests.empty())
    return fail(n, cat("the match does not cover every value of ", typeName(rt),
                       "; end it with an arm that matches "
                       "every value, such as '_'"));
  // Binder modes (ADR 0112, section 2): what each binder consumes out of
  // the matched value, or refers to in place.
  std::vector<std::string> base;
  BindingPtr root = contract_ || ghost_ ? nullptr : placeOf(*n.kids[0], base);
  auto isRef = [](const RecordBind &b) {
    return b.mode == "borrowed" || b.mode == "inout";
  };
  auto consumes = [&](const RecordBind &b) {
    return !isRef(b) && owning(b.elem);
  };
  auto full = [&](const RecordBind &b) {
    std::vector<std::string> p = base;
    p.insert(p.end(), b.path.begin(), b.path.end());
    return p;
  };
  bool refs = false, moves = false, whole = false;
  for (const ArmShape &shape : shapes)
    for (const RecordBind &b : shape.binds) {
      if (contract_ || ghost_)
        break;
      if (isRef(b)) {
        refs = true;
        if (!root)
          return failAt(b.at, cat("'", b.name, "' is bound '", b.mode,
                                  "', a ref to the matched value in place, "
                                  "but that value is a temporary, which "
                                  "ends at 'in'; bind it with 'let' first, "
                                  "or bind '",
                                  b.name, "' by value"));
        if (b.mode == "inout" && !root->isMutable && !writableValue(*root))
          return failAt(b.at, cat("'", b.name,
                                  "' is bound 'inout', so its "
                                  "writes go back into '",
                                  root->name,
                                  "', which cannot be written; make it "
                                  "'mutable', or take it 'inout'"));
        if (b.mode == "inout" && (!base.empty() || b.path.size() > 1))
          return failAt(b.at, "an 'inout' binder takes an element of a "
                              "named value for now; bind the value that "
                              "holds this one 'inout' first, and take that "
                              "apart");
      }
      if (!consumes(b))
        continue;
      moves = true;
      if (full(b).empty())
        whole = true;
      // An `inout` parameter may be taken apart if it is put back whole
      // before every exit, which the function's end checks.
      if (root && root->isParam &&
          !sema::hasModifier(root->modifiers, "moved") &&
          !sema::hasModifier(root->modifiers, "inout"))
        return failAt(b.at, cat("'", root->name,
                                "' is borrowed by this "
                                "function, so '",
                                b.name,
                                "' cannot "
                                "take ",
                                typeName(b.elem),
                                " out of it; "
                                "bind it 'borrowed', or take '",
                                root->name, "' as 'moved'"));
    }
  if (refs && moves && shapes.size() > 1)
    return fail(n, "a 'match' with several arms that both refers to and "
                   "moves parts of its value is not supported yet; take "
                   "the value apart with 'let' first");
  // Matching a value marked @linear, or one with a `drop`, releases it
  // whole, so its drop does not run, unless a ref keeps it.
  bool release = (markedLinear(rt) || hasDrop(rt)) && !refs;
  if (root) {
    for (const ArmShape &shape : shapes) {
      for (const RecordBind &b : shape.binds)
        if (!wholeUsable(root, full(b), *n.kids[0]))
          return std::nullopt;
      for (auto &[path, lit] : shape.tests) {
        std::vector<std::string> p = base;
        p.insert(p.end(), path.begin(), path.end());
        if (!wholeUsable(root, p, *n.kids[0]))
          return std::nullopt;
      }
    }
    if (!whole && (refs || (shapes.size() == 1 && !release)))
      unconsume(*n.kids[0]);
    if (!whole && shapes.size() == 1 && !release)
      for (const RecordBind &b : shapes[0].binds)
        if (consumes(b))
          moved_[part(root, full(b))] = Move{b.at,  "moved out by a pattern",
                                             false, n.kids[0].get(),
                                             false, loopDepth_};
  }
  auto fieldPath = [&](const std::vector<std::string> &path,
                       syntax::SourceLoc l) {
    syntax::NodePtr e = syntax::makeNode(NodeKind::Name, l, hidden);
    for (const std::string &f : path) {
      auto fld = syntax::makeNode(NodeKind::Field, l, f);
      fld->add(std::move(e));
      e = std::move(fld);
    }
    return e;
  };
  bool tail = !frames_.empty() && frames_.back().tails.count(&n);
  auto armBody = [&](const ArmShape &shape) {
    syntax::NodePtr body = syntax::clone(*shape.arm->kids[1]);
    if (tail)
      addTails(*body);
    for (auto it = shape.binds.rbegin(); it != shape.binds.rend(); ++it) {
      auto let = syntax::makeNode(NodeKind::LetIn, it->at, it->name);
      madeLets_.insert(let.get());
      if (isRef(*it) && root)
        refLets_[let.get()] = {root, full(*it), it->mode, n.kids[0].get(), ""};
      let->add(syntax::makeNode(NodeKind::Params, it->at));
      if (it->type) {
        auto ret = syntax::makeNode(NodeKind::RetAnnot, it->at);
        auto annot = syntax::makeNode(NodeKind::Annot, it->at);
        annot->add(syntax::makeNode(NodeKind::Modifiers, it->at));
        annot->add(syntax::clone(*it->type));
        annot->add(syntax::makeNode(NodeKind::None, it->at));
        ret->add(std::move(annot));
        ret->add(syntax::makeNode(NodeKind::Attrs, it->at));
        let->add(std::move(ret));
      } else {
        let->add(syntax::makeNode(NodeKind::None, it->at));
      }
      let->add(syntax::makeNode(NodeKind::Contracts, it->at));
      let->add(it->path.empty()
                   ? syntax::makeNode(NodeKind::Name, it->at, hidden)
                   : fieldPath(it->path, it->at));
      let->add(std::move(body));
      body = std::move(let);
    }
    return body;
  };
  syntax::NodePtr chain = armBody(shapes.back());
  for (size_t k = shapes.size() - 1; k-- > 0;) {
    syntax::NodePtr test;
    for (auto &[field, lit] : shapes[k].tests) {
      syntax::NodePtr eq;
      if (lit->text[0] == '"') {
        const auto &read = field;
        eq = textTest([&] { return fieldPath(read, lit->loc); }, *lit);
      } else {
        eq = syntax::makeNode(NodeKind::Apply, lit->loc);
        auto fn = syntax::makeNode(NodeKind::Name, lit->loc, "eq");
        fn->flags = "prelude";
        eq->add(std::move(fn));
        eq->add(fieldPath(field, lit->loc));
        eq->add(literalOf(*lit));
      }
      if (!test) {
        test = std::move(eq);
        continue;
      }
      auto both = syntax::makeNode(NodeKind::Apply, lit->loc);
      auto andFn = syntax::makeNode(NodeKind::Name, lit->loc, "and");
      andFn->flags = "prelude";
      both->add(std::move(andFn));
      both->add(std::move(test));
      both->add(std::move(eq));
      test = std::move(both);
    }
    auto ifNode = syntax::makeNode(NodeKind::If, shapes[k].arm->loc);
    ifNode->add(std::move(test));
    ifNode->add(armBody(shapes[k]));
    ifNode->add(std::move(chain));
    chain = std::move(ifNode);
  }
  if (!frames_.empty() && frames_.back().tails.count(&n))
    addTails(*chain);
  const Node &body = *chain;
  matchTrees_.push_back(std::move(chain)); // diagnostics may point into it
  pushScope();
  {
    BindingPtr h = bind(hidden, s.value, s.type, false);
    h->lenders = lendersOf(*n.kids[0]);
    nameArrays(h, *n.kids[0]);
    h->taken = ownsSlices(s.type);
    // Taken apart, a lease's slices are the arm's alone, and its type
    // lends them `mutable`, so they may be written.
    h->writable = writable(*n.kids[0]) || h->taken;
  }
  if (auto mk = entryCall(*n.kids[0]))
    tupleSpots_[hidden] = *mk;
  R r = genExpr(body, expected);
  popScope();
  passLenders(n, body);
  return r;
}

// That `rt` has no field `name`, or for a tuple, no element `_N`.
std::string Gen::noField(RecordType rt, const std::string &name) {
  if (rt.getName().contains("__pia_tuple") && name.size() > 1 && name[0] == '_')
    return cat(typeName(rt), " has no element ", name.substr(1), "; it has ",
               rt.getFieldNames().size());
  return cat(typeName(rt), " has no field '", name, "'");
}

// Whether `t` is a slice or an array of bytes, which a string literal may be
// a pattern of.
bool Gen::isText(Type t) {
  if (auto s = mlir::dyn_cast<SliceType>(t))
    return isByte(s.getElementType());
  auto a = mlir::dyn_cast<ArrayType>(t);
  return a && isByte(a.getElementType());
}

// `value = "ab"`, as the comparisons it means: `len value = 2 && value.[0] =
// 97 && value.[1] = 98`.
syntax::NodePtr Gen::textTest(const std::function<syntax::NodePtr()> &value,
                              const Node &lit) {
  auto number = [&](size_t v) {
    return syntax::makeNode(NodeKind::IntLit, lit.loc, std::to_string(v));
  };
  auto binary = [&](const char *op, syntax::NodePtr a, syntax::NodePtr b) {
    auto e = syntax::makeNode(NodeKind::Binary, lit.loc, op);
    e->add(std::move(a));
    e->add(std::move(b));
    return e;
  };
  std::string bytes = syntax::stringValue(lit.text);
  auto len = syntax::makeNode(NodeKind::Apply, lit.loc);
  len->add(syntax::makeNode(NodeKind::Name, lit.loc, "len"));
  len->add(value());
  syntax::NodePtr test = binary("=", std::move(len), number(bytes.size()));
  for (size_t i = 0; i < bytes.size(); ++i) {
    auto at = syntax::makeNode(NodeKind::Index, lit.loc);
    at->add(value());
    at->add(number(i));
    test = binary("&&", std::move(test),
                  binary("=", std::move(at),
                         number(static_cast<unsigned char>(bytes[i]))));
  }
  return test;
}

// `match s with | "build" -> a | _ -> b` on bytes (ADR 0145): an `if` for
// each literal in turn, ended by the arm that takes the rest, which it needs.
R Gen::genTextMatch(const Node &n, const TV &s, Type expected) {
  std::string hidden = cat("#match", matchCounter_++);
  auto value = [&](const Node &at) {
    return syntax::makeNode(NodeKind::Name, at.loc, hidden);
  };
  auto array = mlir::dyn_cast<ArrayType>(s.type);
  // The body of `arm`, with `name`, if it has one, bound to the value.
  auto body = [&](const Node &arm, const std::string &name, const Node &at) {
    syntax::NodePtr b = syntax::clone(*arm.kids[1]);
    if (name.empty() || name == "_")
      return b;
    auto let = syntax::makeNode(NodeKind::LetIn, at.loc, name);
    madeLets_.insert(let.get());
    let->add(syntax::makeNode(NodeKind::Params, at.loc));
    let->add(syntax::makeNode(NodeKind::None, at.loc));
    let->add(syntax::makeNode(NodeKind::Contracts, at.loc));
    let->add(value(at));
    let->add(std::move(b));
    return let;
  };
  std::set<std::string> seen;
  std::vector<std::pair<syntax::NodePtr, syntax::NodePtr>> tests;
  std::vector<const Node *> arms;
  syntax::NodePtr chain;
  for (size_t k = 1; k < n.kids.size(); ++k) {
    const Node &arm = *n.kids[k];
    const Node &pat = corePattern(*arm.kids[0]);
    if (arm.kids.size() > 2 && !arm.kids[2]->kids.empty())
      return fail(*arm.kids[2], "arm contracts on a 'match' of a string are "
                                "not supported yet");
    if (chain)
      return fail(pat, "this arm is never reached: an earlier arm matches "
                       "everything");
    std::string as =
        arm.kids[0]->kind == NodeKind::PAs ? arm.kids[0]->text : "";
    if (pat.kind == NodeKind::PVar && !types_.isCtorName(pat.text)) {
      chain = body(arm, as.empty() ? pat.text : as, *arm.kids[0]);
      continue;
    }
    if (pat.kind != NodeKind::PLit || pat.text.empty() || pat.text[0] != '"')
      return fail(pat, cat("a pattern on ", typeName(s.type),
                           " is a string literal, a name or '_'"));
    std::string bytes = syntax::stringValue(pat.text);
    if (array && array.getLength() != bytes.size())
      return fail(pat, cat("this arm is never reached: ", pat.text, " is ",
                           bytes.size(), bytes.size() == 1 ? " byte" : " bytes",
                           ", and the value is ", typeName(s.type)));
    if (!seen.insert(bytes).second)
      return fail(pat, cat("this arm is never reached: an earlier arm "
                           "matches ",
                           pat.text));
    tests.emplace_back(textTest([&] { return value(pat); }, pat),
                       body(arm, as, *arm.kids[0]));
    arms.push_back(&arm);
  }
  if (!chain)
    return fail(n, cat("the match does not cover every value of ",
                       typeName(s.type),
                       "; end it with an arm that takes the "
                       "rest, '| _ -> ...'"));
  for (size_t k = tests.size(); k-- > 0;) {
    auto ifNode = syntax::makeNode(NodeKind::If, arms[k]->loc);
    ifNode->add(std::move(tests[k].first));
    ifNode->add(std::move(tests[k].second));
    ifNode->add(std::move(chain));
    chain = std::move(ifNode);
  }
  if (!frames_.empty() && frames_.back().tails.contains(&n))
    addTails(*chain);
  const Node &whole = *chain;
  matchTrees_.push_back(std::move(chain)); // diagnostics may point into it
  pushScope();
  {
    BindingPtr h = bind(hidden, s.value, s.type, false);
    h->lenders = lendersOf(*n.kids[0]);
    nameArrays(h, *n.kids[0]);
    h->writable = writable(*n.kids[0]);
  }
  R out = genExpr(whole, expected);
  popScope();
  passLenders(n, whole);
  return out;
}

// The literal a pattern compares with, as an expression.
syntax::NodePtr Gen::literalOf(const Node &lit) {
  const std::string &t = lit.text;
  if (t == "()")
    return syntax::makeNode(NodeKind::Unit, lit.loc);
  if (t == "true" || t == "false")
    return syntax::makeNode(NodeKind::BoolLit, lit.loc, t);
  if (!t.empty() && t[0] == '"')
    return syntax::makeNode(NodeKind::StringLit, lit.loc, t);
  return syntax::makeNode(NodeKind::IntLit, lit.loc, t);
}

// Walks a record pattern `p` against the record type `rt`, at `path` from
// the matched value: each name it binds, and each literal it tests. False
// after an error.
bool Gen::recordPattern(
    const Node &p, RecordType rt, const std::vector<std::string> &path,
    bool top, std::vector<RecordBind> &binds,
    std::vector<std::pair<std::vector<std::string>, const Node *>> &tests) {
  const Node *pat = &p;
  const Node *type = nullptr;
  if (pat->kind == NodeKind::PTyped) {
    type = pat->kids[1].get();
    pat = pat->kids[0].get();
  }
  if (pat->kind == NodeKind::PVar && !types_.isCtorName(pat->text)) {
    if (pat->text == "_") {
      if (isLinear(rt)) {
        fail(*pat, "'_' drops this @linear value; bind its fields "
                   "and consume the @linear ones");
        return false;
      }
      return true;
    }
    binds.push_back({pat->text, path, type, pat->loc, pat->flags, rt});
    return true;
  }
  if (pat->kind != NodeKind::PRecord) {
    fail(*pat, top ? "a record is matched by '{ a; b = x }', a tuple by "
                     "'(a, b)', or either by a name or '_'"
                   : "this pattern is not supported in a record or tuple "
                     "yet; match a name, '_', a literal, or a record or "
                     "tuple of those");
    return false;
  }
  if (!mayRead(rt, *pat))
    return false;
  if (isSecret(rt) && !contract_ && !ghost_) {
    fail(*pat, cat("a ", typeName(rt),
                   " is secret, so a pattern does not take it apart; read its "
                   "fields by name"));
    return false;
  }
  bool tuple = pat->flags == "tuple";
  // How a message names a field: "element 0" of a tuple, "'at'" of a
  // record.
  auto which = [&](const std::string &f) {
    return tuple ? cat("element ", f.substr(1)) : cat("the field '", f, "'");
  };
  if (tuple && pat->kids.size() != rt.getFieldNames().size()) {
    fail(*pat,
         cat("this pattern takes ", pat->kids.size(), " elements apart, but ",
             typeName(rt), " has ", rt.getFieldNames().size()));
    return false;
  }
  std::set<std::string> seen;
  for (const syntax::NodePtr &f : pat->kids) {
    std::optional<unsigned> i = rt.fieldIndex(f->text);
    if (!i) {
      fail(*f, tuple ? cat(typeName(rt), " is not a tuple")
                     : cat(typeName(rt), " has no field '", f->text, "'"));
      return false;
    }
    if (!seen.insert(f->text).second) {
      fail(*f, cat("'", f->text, "' is already matched"));
      return false;
    }
    Type ft = rt.getFieldTypes()[*i];
    std::vector<std::string> sub = path;
    sub.push_back(f->text);
    // A field that holds a loan of a value that owns something is read
    // through its record, as `v.src`: a name bound to it would own what
    // its lender owns (ADR 0105).
    if (rt.isLentField(*i) && owning(ft) &&
        !(!f->kids.empty() && f->kids[0]->kind == NodeKind::PVar &&
          f->kids[0]->text == "_")) {
      fail(*f, cat(which(f->text), " of ", typeName(rt),
                   " holds a loan of a value it does not own, so a "
                   "pattern cannot take it out; leave it with '_' and "
                   "read it through the record, as in 'v.",
                   f->text, "'"));
      return false;
    }
    if (f->kids.empty() || f->kids[0]->kind == NodeKind::None) {
      binds.push_back({f->text, sub, nullptr, f->loc, "", ft});
      continue;
    }
    const Node &sp = *f->kids[0];
    if (sp.kind == NodeKind::PLit) {
      tests.emplace_back(sub, &sp);
      continue;
    }
    const Node &core = sp.kind == NodeKind::PTyped ? *sp.kids[0] : sp;
    const Node *subType =
        sp.kind == NodeKind::PTyped ? sp.kids[1].get() : nullptr;
    if (core.kind == NodeKind::PVar && !types_.isCtorName(core.text)) {
      if (core.text != "_") {
        binds.push_back({core.text, sub, subType, core.loc, core.flags, ft});
        continue;
      }
      if (!rt.isLentField(*i) && !rt.isSpecField(*i) && isLinear(ft)) {
        fail(*f, cat("'_' drops ", which(f->text),
                     ", which is @linear; bind it and consume it"));
        return false;
      }
      continue;
    }
    if (core.kind == NodeKind::PRecord) {
      auto inner = mlir::dyn_cast<RecordType>(ft);
      if (!inner || types_.isVariant(inner)) {
        fail(core, cat((tuple ? cat("element ", f->text.substr(1))
                              : cat("'", f->text, "'")),
                       " is ", typeName(ft), ", not a record or tuple"));
        return false;
      }
      if (!recordPattern(core, inner, sub, false, binds, tests))
        return false;
      continue;
    }
    fail(core, "this pattern is not supported in a record or tuple yet; "
               "match a name, '_', a literal, or a record or tuple of "
               "those");
    return false;
  }
  // A record pattern names every field, or says with `; _` that it
  // leaves the rest, so a field added later finds every pattern that
  // meant to see them all (ADR 0112, section 2). Spec fields are not
  // read by code, so a pattern need not name them.
  for (auto [j, field] : llvm::enumerate(rt.getFieldNames())) {
    std::string name = field.getValue().str();
    if (seen.count(name))
      continue;
    if (!rt.isLentField(j) && !rt.isSpecField(j) &&
        isLinear(rt.getFieldTypes()[j])) {
      fail(*pat, cat("this pattern drops ", which(name),
                     ", which is @linear; bind it and consume it"));
      return false;
    }
    if (!tuple && pat->flags != "rest" && !rt.isSpecField(j)) {
      fail(*pat, cat("this pattern does not name the field '", name, "' of ",
                     typeName(rt),
                     "; name it, or end the "
                     "pattern with '; _' to leave the other fields"));
      return false;
    }
  }
  return true;
}

// `body` of an `inout` binder `name`, with `back`, the write into its
// source, deferred to the end of the statements up to its last use at
// the top of `body`'s sequence: so the source may be read again after
// that, and every exit before it, such as a `?`, writes back too.
syntax::NodePtr Gen::writtenBack(const Node &body, const Node &back,
                                 const std::string &name) {
  auto mentions = [&](const Node &n) {
    return firstNode(n, [&](const Node &k) {
             return k.kind == NodeKind::Name && k.text == name;
           }) != nullptr;
  };
  // Splits the sequence `n` into the statements up to the last use and
  // the rest, if any.
  std::function<std::pair<syntax::NodePtr, syntax::NodePtr>(const Node &)>
      split =
          [&](const Node &n) -> std::pair<syntax::NodePtr, syntax::NodePtr> {
    if (n.kind != NodeKind::Sequence || n.kids.size() != 2 ||
        n.kids[0]->kind == NodeKind::Defer)
      return {syntax::clone(n), nullptr};
    if (!mentions(*n.kids[1]))
      return {syntax::clone(*n.kids[0]), syntax::clone(*n.kids[1])};
    auto [region, rest] = split(*n.kids[1]);
    auto seq = syntax::makeNode(NodeKind::Sequence, n.loc);
    seq->add(syntax::clone(*n.kids[0]));
    seq->add(std::move(region));
    return {std::move(seq), std::move(rest)};
  };
  auto [region, rest] = split(body);
  auto defer = syntax::makeNode(NodeKind::Defer, back.loc);
  defer->add(syntax::clone(back));
  auto inner = syntax::makeNode(NodeKind::Sequence, body.loc);
  inner->add(std::move(defer));
  inner->add(std::move(region));
  if (!rest)
    return inner;
  auto seq = syntax::makeNode(NodeKind::Sequence, body.loc);
  seq->add(std::move(inner));
  seq->add(std::move(rest));
  return seq;
}

// An arm's contracts (ADR 0035) as assertions: each `requires` is proved
// for every value that reaches the arm, before its body, and each
// `ensures` of the arm's value, named `result` there.
syntax::NodePtr Gen::withArmContracts(const Node &contracts,
                                      syntax::NodePtr body) {
  syntax::SourceLoc at = contracts.loc;
  std::string value = cat("#arm", matchCounter_++);
  std::vector<const Node *> ensures;
  for (const syntax::NodePtr &c : contracts.kids)
    if (c->kind == NodeKind::Ensures)
      ensures.push_back(c.get());
  if (!ensures.empty()) {
    syntax::NodePtr rest = syntax::makeNode(NodeKind::Name, at, value);
    for (auto it = ensures.rbegin(); it != ensures.rend(); ++it) {
      auto assert = syntax::makeNode(NodeKind::Assert, (*it)->loc);
      assert->add(renamed(*(*it)->kids[0], "result", value));
      auto seq = syntax::makeNode(NodeKind::Sequence, (*it)->loc);
      seq->add(std::move(assert));
      seq->add(std::move(rest));
      rest = std::move(seq);
    }
    auto let = syntax::makeNode(NodeKind::LetIn, at, value);
    madeLets_.insert(let.get());
    let->add(syntax::makeNode(NodeKind::Params, at));
    let->add(syntax::makeNode(NodeKind::None, at));
    let->add(syntax::makeNode(NodeKind::Contracts, at));
    let->add(std::move(body));
    let->add(std::move(rest));
    body = std::move(let);
  }
  for (size_t i = contracts.kids.size(); i-- > 0;) {
    const Node &c = *contracts.kids[i];
    if (c.kind != NodeKind::Requires)
      continue;
    auto assert = syntax::makeNode(NodeKind::Assert, c.loc);
    assert->add(syntax::clone(*c.kids[0]));
    auto seq = syntax::makeNode(NodeKind::Sequence, c.loc);
    seq->add(std::move(assert));
    seq->add(std::move(body));
    body = std::move(seq);
  }
  return body;
}

// A copy of `n` with the name `from` spelled `to`.
syntax::NodePtr Gen::renamed(const Node &n, const std::string &from,
                             const std::string &to) {
  syntax::NodePtr c = syntax::clone(n);
  syntax::preorder(*c, [&](Node &x) {
    if (x.kind == NodeKind::Name && x.text == from)
      x.text = to;
    return true;
  });
  return c;
}

// `#is s C` and `#payload s C`, which only `match` produces.
R Gen::genMatchBuiltin(const Node &n) {
  BindingPtr b = lookup(n.kids[1]->text);
  const sema::Ctor *c = b ? types_.ctorIn(n.kids[2]->text, b->type) : nullptr;
  if (!b || !c)
    return fail(n, "internal error in 'match'");
  Location l = loc(n);
  if (auto rec = mlir::dyn_cast<RecType>(b->type)) {
    if (n.kids[0]->text == "#is") {
      size_t count = types_.ctorsOf(rec).size();
      Type tt = IntType::get(&ctx_, llvm::APInt(kWidth, 0),
                             llvm::APInt(kWidth, count - 1));
      Value tag = create<RecTagOp>(l, tt, b->value);
      Value k =
          create<ConstantOp>(l, tt,
                             b_.getIntegerAttr(b_.getIntegerType(kWidth),
                                               llvm::APInt(kWidth, c->tag)));
      return TV{tagTest(cmp(l, CmpPredicate::eq, tag, k)), boolType()};
    }
    auto p = create<RecPayloadOp>(l, mlir::TypeRange{c->payload}, b->value,
                                  b_.getStringAttr(c->name));
    // The payload met its `where` when the value was built (keepsType).
    if (!contract_ && !ghost_ && holdsRefined(c->payload)) {
      llvm::SmallVector<Value> facts;
      if (!typeFacts(p->getResult(0), c->payload, facts))
        return std::nullopt;
      if (!facts.empty())
        derivedAssume(l, allOf(l, facts));
    }
    passPayloadLenders(n, *b);
    return stored(n, TV{p->getResult(0), c->payload});
  }
  auto rt = mlir::cast<RecordType>(b->type);
  if (n.kids[0]->text == "#is") {
    Type tt = rt.getFieldTypes()[*rt.fieldIndex("tag")];
    Value tag = create<FieldOp>(l, tt, b->value, b_.getStringAttr("tag"));
    Value k =
        create<ConstantOp>(l, tt,
                           b_.getIntegerAttr(b_.getIntegerType(kWidth),
                                             llvm::APInt(kWidth, c->tag)));
    return TV{tagTest(cmp(l, CmpPredicate::eq, tag, k)), boolType()};
  }
  Value v = create<FieldOp>(l, c->payload, b->value, b_.getStringAttr(c->name));
  passPayloadLenders(n, *b);
  return stored(n, TV{v, c->payload});
}

// Marks `c`, a test of a variant's tag (`#is`, which `match`, `?` and
// handlers are made of), so that the verifier asks whether each arm it
// guards can run (#685), however records are laid out by then.
Value Gen::tagTest(Value c) {
  if (mlir::Operation *op = c.getDefiningOp())
    op->setAttr("pia.tag_test", b_.getUnitAttr());
  return c;
}

// A payload is lent from whatever its variant was, so `match find m x
// with Some w -> ...` keeps `m` lent while `w` is live, as binding the
// option with `let` first does.
void Gen::passPayloadLenders(const Node &n, const Binding &b) {
  if (contract_ || ghost_ || b.lenders.empty())
    return;
  lent_[&n] = b.lenders;
  if (writableValue(b))
    writable_.insert(&n);
}

} // namespace pia::irgen
