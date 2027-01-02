// Gen's methods for references to functions and mutable places.
#include "irgen/Gen.h"

namespace pia::irgen {

// A `let` of a function type: the reference is a proxy for the function
// (ADR 0071, section 1), so the body calls the function itself, through
// the arrow's contract when it has one.
R Gen::genReferenceLet(const Node &n, Type expected) {
  const Node &annot = *n.kids[1]->kids[0];
  const Node &value = *n.kids[3];
  const std::string &mods = annot.kids[0]->text;
  if (mods == "mutable")
    return genMutableReferenceLet(n, expected);
  if (!mods.empty())
    return fail(annot, "a function reference takes no modifiers");
  if (contract_ || ghost_)
    return fail(n, "a function reference is code, not part of a contract");
  if (!checkFresh(n.text, n.loc))
    return std::nullopt;
  Arrow arrow = arrowOf(*annot.kids[1]);
  std::optional<std::string> symbol;
  if (namesFunction(value)) {
    symbol = functionArgument(value, arrow, cat("'", n.text, "'"),
                              /*reference=*/true);
  } else if (value.kind == NodeKind::Lambda) {
    symbol = liftedReference(value, arrow, cat("'", n.text, "'"));
    if (symbol)
      symbol = functionArgument(
          *keep(syntax::makeNode(NodeKind::Name, value.loc, *symbol)), arrow,
          cat("'", n.text, "'"), /*reference=*/true);
  } else if (value.kind == NodeKind::Name && lookup(value.text)) {
    return fail(value, cat("'", value.text,
                           "' is a local; a function "
                           "reference names a top-level function (ADR 0071)"));
  } else {
    return fail(value, cat("a function reference is made from a top-level "
                           "function's name, as in 'let ",
                           n.text, " : u8 -> u8 = succ' (ADR 0071)"));
  }
  if (!symbol)
    return std::nullopt;
  NodePtr body = syntax::clone(*n.kids[4]);
  std::map<std::string, std::string> rename{{n.text, *symbol}};
  if (body->kind == NodeKind::Name && body->text == n.text)
    body->text = *symbol;
  renameNames(*body, rename, nullptr);
  return genInstead(n, std::move(body), expected);
}

// The function type a reference to `arrow` holds at run time, or null
// with an error when its parameters or result are not yet ones a
// reference can carry.
mlir::FunctionType Gen::referenceType(const Arrow &arrow, const Node &at) {
  llvm::SmallVector<Type> inputs, results;
  auto scalar = [&](Type t) {
    return t && (mlir::isa<IntType>(t) || isBool(t) || isFloat(t));
  };
  for (const Node *d : arrow.domains) {
    if (!d->kids[0]->text.empty()) {
      fail(*d, "a parameter of a stored function reference takes no "
               "modifiers yet (ADR 0071)");
      return {};
    }
    Type t = types_.resolve(*d->kids[1]);
    // A fixed array travels as its first element's address, as C passes
    // `const T *`, and a slice as that address and its length.
    auto array = mlir::dyn_cast_or_null<ArrayType>(t);
    auto slice = mlir::dyn_cast_or_null<SliceType>(t);
    if (!scalar(t) && !(array && scalar(array.getElementType())) &&
        !(slice && scalar(slice.getElementType()))) {
      fail(*d, "a stored function reference takes integers, bools, "
               "floats, and fixed arrays and slices of them, for now "
               "(ADR 0071)");
      return {};
    }
    inputs.push_back(t);
  }
  Type r = types_.resolve(*arrow.result);
  if (!scalar(r) && !(r && isUnit(r))) {
    fail(*arrow.result, "a stored function reference returns an integer, "
                        "a bool, a float or unit for now (ADR 0071)");
    return {};
  }
  if (!isUnit(r))
    results.push_back(r);
  return b_.getFunctionType(inputs, results);
}

// The function every call through a mutable reference to `arrow` goes
// to: its first parameter is the reference, its contract is the arrow's,
// and its body calls the reference. Every function the reference can
// hold was checked against the arrow where it was bound, so the
// verifier takes the contract as given and callers see only it.
std::optional<std::string> Gen::referenceProxy(const std::string &name,
                                               const Arrow &arrow,
                                               mlir::FunctionType ft,
                                               const Node &use) {
  std::string symbol = cat(name, "@", placeOf(use));
  if (sigs_.count(symbol))
    return symbol;
  syntax::SourceLoc at = use.loc;
  auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
  Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
  auto call = syntax::makeNode(NodeKind::Apply, at);
  const std::string self = "pia$reference";
  call->add(syntax::makeNode(NodeKind::Name, at, self));
  // The reference's own parameter is typed below: no type written in Pia
  // names a function's address.
  Node *first = params->add(syntax::makeNode(NodeKind::Param, at, self));
  first->add(annotOf(*syntax::makeNode(NodeKind::TypeName, at, "bool"), at));
  for (size_t i = 0; i < arrow.domains.size(); ++i) {
    const Node &d = *arrow.domains[i];
    std::string pname = d.text.empty() ? cat("pia$a", i) : d.text;
    Node *p = params->add(syntax::makeNode(NodeKind::Param, at, pname));
    auto a = syntax::makeNode(NodeKind::Annot, at);
    for (const NodePtr &k : d.kids)
      a->add(syntax::clone(*k));
    p->add(std::move(a));
    call->add(syntax::makeNode(NodeKind::Name, at, pname));
  }
  item->add(retAnnotNode(annotOf(*arrow.result, at), at));
  Node *cs = item->add(syntax::makeNode(NodeKind::Contracts, at));
  arrowContracts(arrow, NodeKind::Requires, {}, *cs);
  arrowContracts(arrow, NodeKind::Ensures, {}, *cs, at);
  item->add(std::move(call));
  sema::FuncSig sig;
  sig.name = symbol;
  sig.item = item.get();
  synthesized_.push_back(std::move(item));
  if (!sema::resolveSignature(sig, types_, diags_))
    return std::nullopt;
  sig.params[0].type = ft;
  sigs_.emplace(symbol, std::move(sig));
  addOverload(symbol, symbol);
  pendingInstances_.push_back(symbol);
  proxies_.insert(symbol);
  return symbol;
}

// The top-level function that a lambda stored as a reference is: one that
// captures nothing, since a reference is an address with no place for more.
std::optional<std::string> Gen::liftedReference(const Node &fn,
                                                const Arrow &arrow,
                                                const std::string &what) {
  std::optional<Captures> caps = capturesOf(fn);
  if (!caps)
    return std::nullopt;
  if (!caps->empty()) {
    fail(fn, cat(what, " is a function reference, which is one address, so a "
                       "lambda it takes captures nothing (ADR 0071)"));
    return std::nullopt;
  }
  std::optional<std::string> name = liftLambda(fn, &arrow, {}, what);
  if (!name)
    return std::nullopt;
  if (auto it = sigs_.find(*name); it != sigs_.end()) {
    ensureStaticParams(it->second);
    const auto &params = it->second.params;
    // Each call finds its own thread's state.
    auto state = llvm::find_if(
        params, [&](auto &p) { return p.isStatic && !perThread(p.name); });
    if (state != params.end()) {
      fail(fn, cat(what,
                   " is a function reference, and the lambda it takes "
                   "uses the module state '",
                   state->name,
                   "', in what it calls or was given; whoever calls the "
                   "reference does not hold it"));
      return std::nullopt;
    }
  }
  if (!overloads_.contains(*name))
    addOverload(*name, *name);
  return name;
}

// The reference a mutable function reference is bound or rebound to:
// the address of `value`, a top-level function checked against `arrow`.
R Gen::referenceValue(const Node &value, const Arrow &arrow,
                      mlir::FunctionType ft, const std::string &what) {
  if (value.kind == NodeKind::Lambda) {
    std::optional<std::string> name = liftedReference(value, arrow, what);
    if (!name)
      return std::nullopt;
    return referenceValue(
        *keep(syntax::makeNode(NodeKind::Name, value.loc, *name)), arrow, ft,
        what);
  }
  if (!namesFunction(value)) {
    if (value.kind == NodeKind::Name && lookup(value.text))
      return fail(value, cat("'", value.text,
                             "' is a local; a mutable "
                             "function reference is bound to a top-level "
                             "function by its name (ADR 0071)"));
    return fail(value, "a function reference is made from a top-level "
                       "function's name, as in 'let h : mutable (u8 -> "
                       "u8) = succ' (ADR 0071)");
  }
  std::optional<std::string> symbol =
      functionArgument(value, arrow, what, /*reference=*/true);
  if (!symbol)
    return std::nullopt;
  auto c = create<mlir::func::ConstantOp>(
      loc(value), ft, mlir::FlatSymbolRefAttr::get(b_.getContext(), *symbol));
  return TV{c.getResult(), ft};
}

// `let h : mutable (u8 -> u8) = succ in ... h <- twice ...` (ADR 0071,
// section 1): the reference is a value, the address of the function it
// was last bound to, and a call through it is indirect.
R Gen::genMutableReferenceLet(const Node &n, Type expected) {
  const Node &annot = *n.kids[1]->kids[0];
  const Node &arrowNode = *annot.kids[1];
  Arrow arrow = arrowOf(arrowNode);
  mlir::FunctionType ft = referenceType(arrow, arrowNode);
  if (!ft)
    return std::nullopt;
  if (!referenceProxy(n.text, arrow, ft, arrowNode))
    return std::nullopt;
  R v = referenceValue(*n.kids[3], arrow, ft, cat("'", n.text, "'"));
  if (!v)
    return std::nullopt;
  pushScope();
  BindingPtr b = bind(n.text, v->value, ft, /*isMutable=*/true);
  b->arrowType = &arrowNode;
  b->scope = n.kids[4].get();
  R body = genExpr(*n.kids[4], expected);
  popScope();
  return body;
}

// The value stored in the function reference field `i` of `rt` (ADR
// 0071): a top-level function or a lambda that captures nothing, checked
// against the field's arrow, or the same field of another record, which holds
// one already checked.
R Gen::referenceFieldValue(RecordType rt, unsigned i, const Node &value) {
  auto ft = mlir::cast<mlir::FunctionType>(rt.getFieldTypes()[i]);
  std::string field = rt.getFieldNames()[i].str();
  const Node *arrow = types_.fieldArrow(rt.getName().str(), field);
  if (!arrow)
    return fail(value, cat("the field '", field, "' of ", typeName(rt),
                           " holds a function reference of no known arrow"));
  std::string takes = cat("the field '", field, "' of ", typeName(rt),
                          " takes a top-level function by its name, a "
                          "lambda that captures nothing, or the same field "
                          "of another ",
                          typeName(rt), " (ADR 0071)");
  if (value.kind == NodeKind::Field) {
    R v = genField(value);
    if (!v)
      return v;
    if (auto from = fieldRecord(*v);
        from && types_.fieldArrow(from.getName().str(), value.text) == arrow)
      return v;
    return fail(value, takes);
  }
  if (!namesFunction(value) && value.kind != NodeKind::Lambda)
    return fail(value, (value.kind == NodeKind::Name && lookup(value.text)
                            ? cat("'", value.text, "' is a local; ")
                            : std::string()) +
                           takes);
  return referenceValue(value, arrowOf(*arrow), ft,
                        cat("the field '", field, "' of ", typeName(rt)));
}

// The record a field read `v` came from.
RecordType Gen::fieldRecord(const TV &v) {
  auto read = v.value.getDefiningOp<FieldOp>();
  return read ? mlir::dyn_cast<RecordType>(read->getOperand(0).getType())
              : RecordType();
}

// Whether the arrow `a` has a contract on any of its levels.
bool Gen::hasContract(const Node &a) {
  for (const Node *n = &a; n->kind == NodeKind::ArrowType; n = n->kids[1].get())
    if (n->kids.size() > 2 && !n->kids[2]->kids.empty())
      return true;
  return false;
}

// Whether `at` makes a function reference known to have no contract: a
// top-level function's name, which the context checked against a bare
// arrow, a local bound to a bare arrow, or a payload of one, which only
// such references fill.
bool Gen::bareReference(const Node &at) {
  if (at.kind == NodeKind::Name && at.flags.empty()) {
    BindingPtr b = lookup(at.text);
    if (!b)
      return !overloadSet(at.text).empty();
    return b->arrowType && !hasContract(*b->arrowType);
  }
  return at.kind == NodeKind::Apply && !at.kids.empty() &&
         at.kids[0]->kind == NodeKind::Name && at.kids[0]->flags == "prelude" &&
         at.kids[0]->text == "#payload";
}

// Whether a value of `t` holds a function reference, in a field at any
// depth.
bool Gen::holdsReference(Type t) {
  if (mlir::isa<mlir::FunctionType>(t))
    return true;
  if (auto r = mlir::dyn_cast<RecordType>(t))
    return llvm::any_of(r.getFieldTypes(),
                        [&](Type f) { return holdsReference(f); });
  return false;
}

// The field of a distinct arrow type (ADR 0071, amendment of
// 2026-11-28), a record whose one field holds a function reference, or
// none for any other type.
std::optional<std::string> Gen::arrowField(Type t) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt || types_.isVariant(rt) || rt.getFieldNames().size() != 1 ||
      !mlir::isa<mlir::FunctionType>(rt.getFieldTypes()[0]))
    return std::nullopt;
  std::string field = rt.getFieldNames()[0].str();
  if (!llvm::StringRef(field).starts_with("raw#") ||
      !types_.fieldArrow(rt.getName().str(), field))
    return std::nullopt;
  return field;
}

// `r.op x` through a function reference field: a call of the field's
// proxy, which every record with this field shares. A field of a
// distinct arrow type is called through that type's own field.
R Gen::genFieldReferenceCall(const Node &n, Type expected) {
  const Node *fnp = n.kids[0].get();
  if (std::optional<std::string> resolved = resolveTheoryInstanceMember(*fnp)) {
    auto call = syntax::makeNode(NodeKind::Apply, n.loc);
    call->add(syntax::makeNode(NodeKind::Name, fnp->loc, *resolved));
    for (size_t i = 1; i < n.kids.size(); ++i)
      call->add(syntax::clone(*n.kids[i]));
    return genInstead(n, std::move(call), expected);
  }
  R f = genField(*fnp);
  if (!f)
    return f;
  if (std::optional<std::string> inner = arrowField(f->type)) {
    auto field = syntax::makeNode(NodeKind::Field, fnp->loc, *inner);
    field->add(syntax::clone(*fnp));
    fnp = keep(std::move(field));
    f = genField(*fnp);
    if (!f)
      return f;
  }
  const Node &fn = *fnp;
  auto ft = mlir::dyn_cast<mlir::FunctionType>(f->type);
  // A field that holds a closure or a function object, such as a view's
  // stage (ADR 0105, section 5): applied through its `apply`.
  size_t passed = passesNothing(n) ? 0 : n.kids.size() - 1;
  if (!ft && applyFor(f->type, passed)) {
    auto call = syntax::makeNode(NodeKind::Apply, n.loc);
    call->flags = kAppliesObject;
    call->add(syntax::makeNode(NodeKind::Name, fn.loc, "apply"));
    call->add(syntax::clone(fn));
    for (size_t i = 1; i <= passed; ++i)
      call->add(syntax::clone(*n.kids[i]));
    return genInstead(n, std::move(call), expected);
  }
  if (!ft)
    return fail(fn, cat("'.", fn.text, "' is ", typeName(f->type),
                        ", not a function reference, so it cannot be "
                        "called"));
  RecordType rt = fieldRecord(*f);
  const Node *arrowNode = types_.fieldArrow(rt.getName().str(), fn.text);
  if (!arrowNode)
    return fail(fn, cat("the field '", fn.text, "' of ", typeName(rt),
                        " holds a function reference of no known arrow"));
  if (contract_ || ghost_)
    return fail(n, "a call through a function reference field is code, "
                   "not part of a contract");
  std::optional<std::string> proxy =
      referenceProxy(cat(rt.getName().str(), ".", fn.text), arrowOf(*arrowNode),
                     ft, *arrowNode);
  if (!proxy)
    return std::nullopt;
  std::vector<const Node *> all{&fn};
  referenceSelf_.insert(&fn);
  for (size_t i = 1; i <= passed; ++i)
    all.push_back(n.kids[i].get());
  std::vector<std::optional<TV>> early(all.size());
  early[0] = *f;
  return genCall(n, sigs_.at(*proxy), all, &early);
}

// The parameters and call of a function with `arrow`'s parameters
// after `first`, as a reference's proxy and adapter take them: each
// parameter keeps its modifiers, and an unnamed one is `pia$a<i>`.
void Gen::arrowParams(const Arrow &arrow, Node &params, Node &call,
                      syntax::SourceLoc at) {
  for (size_t i = 0; i < arrow.domains.size(); ++i) {
    const Node &d = *arrow.domains[i];
    std::string pname = d.text.empty() ? cat("pia$a", i) : d.text;
    Node *p = params.add(syntax::makeNode(NodeKind::Param, at, pname));
    auto a = syntax::makeNode(NodeKind::Annot, at);
    for (const NodePtr &k : d.kids)
      a->add(syntax::clone(*k));
    p->add(std::move(a));
    call.add(syntax::makeNode(NodeKind::Name, at, pname));
  }
}

// A generated function that the verifier and callers see only by its
// contract, `arrow`'s, and whose first parameter, `first`, has the type
// `firstType`. With `env`, the second parameter is `pia$env : usize`.
std::optional<std::string>
Gen::arrowFunction(const std::string &symbol, const Arrow &arrow, NodePtr call,
                   const std::string &first, Type firstType, bool env,
                   syntax::SourceLoc at, bool proxy, Node *argsTo) {
  if (sigs_.count(symbol))
    return symbol;
  auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
  Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
  if (!first.empty()) {
    Node *p = params->add(syntax::makeNode(NodeKind::Param, at, first));
    // Typed below: no type written in Pia names a function's address.
    p->add(annotOf(*syntax::makeNode(NodeKind::TypeName, at, "bool"), at));
  }
  if (env) {
    Node *p = params->add(syntax::makeNode(NodeKind::Param, at, "pia$env"));
    p->add(annotOf(*syntax::makeNode(NodeKind::TypeName, at, "usize"), at));
  }
  // The arguments go to `call`, or to the call inside it at `argsTo`.
  arrowParams(arrow, *params, argsTo ? *argsTo : *call, at);
  item->add(retAnnotNode(annotOf(*arrow.result, at), at));
  Node *cs = item->add(syntax::makeNode(NodeKind::Contracts, at));
  arrowContracts(arrow, NodeKind::Requires, {}, *cs);
  arrowContracts(arrow, NodeKind::Ensures, {}, *cs, at);
  item->add(std::move(call));
  if (!proxy)
    item->flags = "reference_entry";
  sema::FuncSig sig;
  sig.name = symbol;
  sig.item = item.get();
  synthesized_.push_back(std::move(item));
  if (!sema::resolveSignature(sig, types_, diags_))
    return std::nullopt;
  if (!first.empty())
    sig.params[0].type = firstType;
  sigs_.emplace(symbol, std::move(sig));
  addOverload(symbol, symbol);
  pendingInstances_.push_back(symbol);
  wrappers_.insert(symbol);
  if (proxy)
    proxies_.insert(symbol);
  return symbol;
}

// `f x` through a borrowed reference: its proxy, whose contract is the
// arrow's, calls its code with its closure's address and the arguments.
R Gen::genBorrowedCall(const Node &n, const BindingPtr &h) {
  if (contract_ || ghost_)
    return fail(n, "a call through a borrowed function reference is code, "
                   "not part of a contract");
  auto rt = mlir::cast<RecordType>(h->type);
  Arrow arrow = arrowOf(*types_.borrowedArrow(rt));
  auto code = mlir::cast<mlir::FunctionType>(rt.getFieldTypes()[0]);
  Type usize = rt.getFieldTypes()[1];
  syntax::SourceLoc at = n.loc;
  auto call = syntax::makeNode(NodeKind::Apply, at);
  call->add(syntax::makeNode(NodeKind::Name, at, "pia$reference"));
  call->add(syntax::makeNode(NodeKind::Name, at, "pia$env"));
  std::optional<std::string> proxy =
      arrowFunction(cat(rt.getName().str(), "@call"), arrow, std::move(call),
                    "pia$reference", code, true, at, true);
  if (!proxy)
    return std::nullopt;
  Location l = loc(n);
  Value c = create<FieldOp>(l, code, h->value, b_.getStringAttr("code"));
  Value e = create<FieldOp>(l, usize, h->value, b_.getStringAttr("env"));
  std::vector<const Node *> all{
      keep(syntax::makeNode(NodeKind::Name, at, "pia$reference")),
      keep(syntax::makeNode(NodeKind::Name, at, "pia$env"))};
  referenceSelf_.insert(all[0]);
  for (size_t i = 1; i < n.kids.size() && !passesNothing(n); ++i)
    all.push_back(n.kids[i].get());
  std::vector<std::optional<TV>> early(all.size());
  early[0] = TV{c, code};
  early[1] = TV{e, usize};
  return genCall(n, sigs_.at(*proxy), all, &early);
}

// The code of a borrowed reference of type `rt` to `target`, which takes
// a closure of type `closureType` first when there is one, `inout` when it
// `writes` what it captures.
std::optional<std::string>
Gen::borrowedAdapter(const std::string &target, Type closureType, bool writes,
                     const Arrow &arrow, RecordType rt, syntax::SourceLoc at) {
  if (!overloads_.count(target))
    overloads_[target].push_back(target);
  auto call = syntax::makeNode(NodeKind::Apply, at);
  call->add(syntax::makeNode(NodeKind::Name, at, target));
  Node *callNode = call.get();
  std::optional<std::string> unpack;
  if (closureType) {
    unpack = closureUnpack(closureType, at);
    if (!unpack)
      return std::nullopt;
    if (!writes) {
      Node *read = call->add(syntax::makeNode(NodeKind::Apply, at));
      read->add(syntax::makeNode(NodeKind::Name, at, *unpack));
      read->add(syntax::makeNode(NodeKind::Name, at, "pia$env"));
    } else {
      call->add(syntax::makeNode(NodeKind::Name, at, "pia$closure"));
    }
  }
  // A lambda that writes what it captures takes its closure `inout`:
  //   let pia$closure : mutable c = unpack[c] pia$env in
  //   let pia$result = apply[c] pia$closure x in
  //   store[c] pia$env pia$closure; pia$result
  // so its maker reads the writes back after the call.
  if (writes) {
    std::optional<std::string> store = closureStore(closureType, at);
    if (!store)
      return std::nullopt;
    auto letIn = [&](const std::string &name, NodePtr annot, NodePtr value,
                     NodePtr body) {
      auto let = syntax::makeNode(NodeKind::LetIn, at, name);
      madeLets_.insert(let.get());
      let->add(syntax::makeNode(NodeKind::Params, at));
      let->add(annot ? std::move(annot) : syntax::makeNode(NodeKind::None, at));
      let->add(syntax::makeNode(NodeKind::Contracts, at));
      let->add(std::move(value));
      let->add(std::move(body));
      return let;
    };
    auto apply2 = [&](const std::string &f,
                      const std::vector<std::string> &args) {
      auto n = syntax::makeNode(NodeKind::Apply, at);
      n->add(syntax::makeNode(NodeKind::Name, at, f));
      for (const std::string &x : args)
        n->add(syntax::makeNode(NodeKind::Name, at, x));
      return n;
    };
    NodePtr annot = retAnnotNode(
        annotOf(*syntax::makeNode(
                    NodeKind::TypeName, at,
                    mlir::cast<RecordType>(closureType).getName().str()),
                at),
        at);
    annot->kids[0]->kids[0]->text = "mutable";
    NodePtr result = syntax::makeNode(NodeKind::Sequence, at);
    if (arrow.result->kind == NodeKind::UnitType ||
        (arrow.result->kind == NodeKind::TypeName &&
         arrow.result->text == "unit")) {
      // A call that returns unit is a statement.
      result->add(std::move(call));
      result->add(apply2(*store, {"pia$env", "pia$closure"}));
    } else {
      NodePtr stored = syntax::makeNode(NodeKind::Sequence, at);
      stored->add(apply2(*store, {"pia$env", "pia$closure"}));
      stored->add(syntax::makeNode(NodeKind::Name, at, "pia$result"));
      result = letIn("pia$result", nullptr, std::move(call), std::move(stored));
    }
    call = letIn("pia$closure", std::move(annot), apply2(*unpack, {"pia$env"}),
                 std::move(result));
  }
  return arrowFunction(cat(target, "$", rt.getName().str()), arrow,
                       std::move(call), "", Type(), true, at, false, callNode);
}

// `stack f` in code (ADR 0119, section 1): the bytes of stack that a call
// of `f` through a borrowed reference uses, a constant the object gives.
// `f` is a function's name, or a function parameter or a local that holds
// a lambda. `stack f n` is for an `f` that calls functions whose bounds
// are over their arguments: they use at most the n bytes the caller found.
R Gen::genStackOf(const Node &n) {
  const Node &a = *n.kids[1];
  if (a.kind != NodeKind::Name)
    return fail(a, "'stack' takes the name of a function");
  const sema::FuncSig *f = nullptr;
  Type closureType;
  BindingPtr b = a.flags.empty() ? lookup(a.text) : nullptr;
  if (b) {
    for (const sema::FuncSig *s : overloadSet("apply"))
      if (!s->isGeneric() && !s->params.empty() && s->params[0].type == b->type)
        f = s;
    closureType = b->type;
  } else if (std::vector<sema::FuncSig *> set = overloadSet(a.text);
             set.size() == 1 && !set[0]->isGeneric()) {
    f = set[0];
  }
  // Over any function argument, any number.
  if (checking_ && (!f || !retAnnotOf(*f)))
    return TV{create<ArbitraryOp>(loc(n), counterType()).getResult(),
              counterType()};
  if (!f || !retAnnotOf(*f))
    return fail(a, cat("'stack ", a.text,
                       "' needs one function whose types are written"));
  std::vector<const Node *> ps = valueParamsOf(*f);
  auto arrowNode = syntax::clone(*retAnnotOf(*f)->kids[1]);
  for (size_t i = ps.size(); i > (closureType ? 1 : 0); --i) {
    auto arrow = syntax::makeNode(NodeKind::ArrowType, a.loc);
    Node *d = arrow->add(syntax::makeNode(NodeKind::Domain, a.loc));
    for (const NodePtr &k : ps[i - 1]->kids[0]->kids)
      d->add(syntax::clone(*k));
    arrow->add(std::move(arrowNode));
    arrowNode = std::move(arrow);
  }
  const Node &at = *keep(std::move(arrowNode));
  if (at.kind != NodeKind::ArrowType)
    return fail(a, cat("'", a.text,
                       "' takes nothing, so there is no "
                       "reference to it"));
  Arrow arrow = arrowOf(at);
  mlir::FunctionType ft = referenceType(arrow, at);
  if (!ft)
    return std::nullopt;
  auto rt = mlir::cast<RecordType>(types_.borrowedReference(ft, &at));
  std::optional<std::string> adapter = borrowedAdapter(
      f->name, closureType, b && !b->refs.empty(), arrow, rt, a.loc);
  if (!adapter)
    return std::nullopt;
  auto code = mlir::cast<mlir::FunctionType>(rt.getFieldTypes()[0]);
  Value c = create<mlir::func::ConstantOp>(
      loc(n), code, mlir::FlatSymbolRefAttr::get(&ctx_, *adapter));
  if (n.kids.size() == 2)
    return TV{create<StackDepthOp>(loc(n), counterType(), c, /*beside=*/false),
              counterType()};
  R room = genExpr(*n.kids[2], counterType());
  if (!room || !(room = coerce(*room, counterType(), *n.kids[2])))
    return std::nullopt;
  Value d = create<StackDepthOp>(loc(n), counterType(), c, /*beside=*/true);
  return TV{create<AddOp>(loc(n), counterType(), d, room->value,
                          OverflowModeAttr::get(&ctx_, OverflowMode::saturate)),
            counterType()};
}

// The argument for a borrowed reference parameter (ADR 0071, section
// 4): a function's name, a lambda, or another borrowed reference of the
// same arrow. Its code is an adapter with the arrow's contract that
// calls the function, after reading the closure at its address when
// the lambda captures; for one that captures nothing the address is 0.
R Gen::genBorrowedArgument(const Node &a, const sema::FuncSig &sig, size_t i) {
  Type t = sig.params[i].type;
  auto rt = mlir::cast<RecordType>(t);
  Arrow arrow = arrowOf(*types_.borrowedArrow(t));
  std::string what = cat("'", sig.params[i].name, "' of '", sig.source(), "'");
  if (a.kind == NodeKind::Name && a.flags.empty())
    if (BindingPtr b = lookup(a.text)) {
      if (b->type == t)
        return genExpr(a, t);
      if (mlir::isa<mlir::FunctionType>(b->type) && b->arrowType)
        return genStoredAsBorrowed(a, b->value, b->name, *b->arrowType, rt,
                                   arrow, what);
      // `let h : mutable op = op succ`: a distinct arrow type's record.
      if (std::optional<std::string> field = arrowField(b->type)) {
        auto br = mlir::cast<RecordType>(b->type);
        Value v =
            create<FieldOp>(loc(a), br.getFieldTypes()[0], b->value, *field)
                .getResult();
        return genStoredAsBorrowed(
            a, v, cat(br.getName().str(), ".", *field),
            *types_.fieldArrow(br.getName().str(), *field), rt, arrow, what);
      }
      // A lambda in a local, or one a function parameter was given.
      if (const sema::FuncSig *ap =
              b->refs.empty() ? applyFor(b->type, arrow.domains.size())
                              : nullptr) {
        std::optional<std::string> adapter =
            borrowedAdapter(ap->name, b->type, false, arrow, rt, a.loc);
        if (!adapter)
          return std::nullopt;
        R v = genExpr(a, b->type);
        if (!v)
          return v;
        Value c = create<mlir::func::ConstantOp>(
            loc(a), mlir::cast<mlir::FunctionType>(rt.getFieldTypes()[0]),
            mlir::FlatSymbolRefAttr::get(&ctx_, *adapter));
        Value env = create<ClosureEnvOp>(loc(a), rt.getFieldTypes()[1],
                                         mlir::ValueRange{v->value});
        return TV{
            create<RecordOp>(loc(a), t, mlir::ValueRange{c, env}).getResult(),
            t};
      }
      return fail(a, cat(what, " is a borrowed function reference: pass a "
                               "function's name, a lambda, a function "
                               "reference, or a borrowed reference of the "
                               "same arrow (ADR 0071)"));
    }
  const Node *fn = &a;
  // `op succ`, of the distinct arrow type, names the function too; it
  // was expanded to `{ raw#op = succ }`.
  if (a.kind == NodeKind::RecordLit && a.kids.size() == 1 &&
      a.kids[0]->kind == NodeKind::FieldInit &&
      llvm::StringRef(a.kids[0]->text).starts_with("raw#") &&
      a.kids[0]->kids.size() == 1)
    fn = a.kids[0]->kids[0].get();
  std::optional<std::string> target;
  Type closureType;
  const Node *closureValue = nullptr;
  std::vector<std::pair<std::string, BindingPtr>> refs;
  if (fn->kind == NodeKind::Lambda) {
    std::optional<Captures> caps = capturesOf(*fn);
    if (!caps)
      return std::nullopt;
    if (caps->empty()) {
      target = liftLambda(*fn, &arrow, {}, what);
    } else {
      std::optional<Closure> c = closureOf(*fn, &arrow, {}, what, *caps);
      if (!c)
        return std::nullopt;
      target = c->apply;
      closureType = c->type;
      closureValue = c->value;
      refs = c->refs;
      closureWritten_[fn] = c->written;
    }
  } else if (namesFunction(*fn)) {
    target = functionArgument(*fn, arrow, what);
  } else {
    return fail(a, cat(what, " is a borrowed function reference: pass a "
                             "function's name or a lambda (ADR 0071)"));
  }
  if (!target)
    return std::nullopt;
  if (!overloads_.count(*target))
    addOverload(*target, *target);
  syntax::SourceLoc at = a.loc;
  std::optional<std::string> adapter =
      borrowedAdapter(*target, closureType, !refs.empty(), arrow, rt, at);
  if (!adapter)
    return std::nullopt;
  std::optional<std::string> unpack;
  if (closureType) {
    unpack = closureUnpack(closureType, at);
    if (!unpack)
      return std::nullopt;
  }
  Location l = loc(a);
  auto code = mlir::cast<mlir::FunctionType>(rt.getFieldTypes()[0]);
  Type usize = rt.getFieldTypes()[1];
  Value c = create<mlir::func::ConstantOp>(
      l, code, mlir::FlatSymbolRefAttr::get(&ctx_, *adapter));
  Value env;
  if (closureValue) {
    R v = genExpr(*closureValue, closureType);
    if (!v)
      return v;
    // No slice that this function may only read is the lambda's to write.
    if (!refs.empty() && !mayWriteLent(*fn, v->value, closureType))
      return std::nullopt;
    env = create<ClosureEnvOp>(l, usize, mlir::ValueRange{v->value});
    borrowedWrites_.push_back(
        {env, closureType, *unpack, refs, i, closureValue, v->value});
  } else {
    env = create<ConstantOp>(
        l, usize,
        b_.getIntegerAttr(b_.getIntegerType(kWidth), llvm::APInt(kWidth, 0)));
  }
  return TV{create<RecordOp>(l, t, mlir::ValueRange{c, env}).getResult(), t};
}

// A stored function reference passed for a borrowed one: its address
// is the borrowed reference's second word, and its code an adapter with
// the borrowed arrow's contract that calls through the stored reference,
// whose own arrow's contract the adapter is checked against.
R Gen::genStoredAsBorrowed(const Node &a, Value ref, const std::string &name,
                           const Node &arrowNode, RecordType rt,
                           const Arrow &arrow, const std::string &what) {
  if (contract_ || ghost_)
    return fail(a, "a function reference is code, not part of a contract");
  auto ft = mlir::cast<mlir::FunctionType>(ref.getType());
  auto code = mlir::cast<mlir::FunctionType>(rt.getFieldTypes()[0]);
  auto spell = [&](llvm::ArrayRef<Type> in, llvm::ArrayRef<Type> out) {
    std::string s;
    for (Type t : in)
      s += cat(typeName(t), " -> ");
    return s + (out.empty() ? "unit" : typeName(out[0]));
  };
  if (code.getInputs().drop_front() != ft.getInputs() ||
      code.getResults() != ft.getResults())
    return fail(a, cat("'", a.text, "' is a function reference of type '",
                       spell(ft.getInputs(), ft.getResults()), "', but ", what,
                       " takes '",
                       spell(code.getInputs().drop_front(), code.getResults()),
                       "'"));
  std::optional<std::string> proxy =
      referenceProxy(name, arrowOf(arrowNode), ft, arrowNode);
  if (!proxy)
    return std::nullopt;
  syntax::SourceLoc at = a.loc;
  std::string symbol = cat(*proxy, "$", rt.getName().str());
  if (!sigs_.count(symbol)) {
    // The body is made by genEnvReferenceCall; the arguments' names go
    // nowhere.
    auto body = syntax::makeNode(NodeKind::Unit, at);
    auto names = syntax::makeNode(NodeKind::Apply, at);
    std::optional<std::string> adapter =
        arrowFunction(symbol, arrow, std::move(body), "", Type(), true, at,
                      false, names.get());
    if (!adapter)
      return std::nullopt;
    envReferences_[symbol] = {*proxy, ft};
  }
  Location l = loc(a);
  Value c = create<mlir::func::ConstantOp>(
      l, code, mlir::FlatSymbolRefAttr::get(&ctx_, symbol));
  Value env = create<ReferenceEnvOp>(l, rt.getFieldTypes()[1], ref);
  return TV{create<RecordOp>(l, rt, mlir::ValueRange{c, env}).getResult(), rt};
}

// The body of that adapter: the call through the stored reference.
R Gen::genEnvReferenceCall(const Node &body, const sema::FuncSig &sig,
                           Block *entry) {
  auto &[proxy, ft] = envReferences_.at(sig.name);
  Location l = loc(body);
  Value ref = create<EnvReferenceOp>(l, ft, entry->getArgument(0));
  syntax::SourceLoc at = body.loc;
  auto call = syntax::makeNode(NodeKind::Apply, at);
  call->add(syntax::makeNode(NodeKind::Name, at, proxy));
  Node *self = call->add(syntax::makeNode(NodeKind::Name, at, "pia$reference"));
  referenceSelf_.insert(self);
  std::vector<const Node *> all{self};
  for (size_t i = 1; i < sig.params.size(); ++i)
    all.push_back(
        call->add(syntax::makeNode(NodeKind::Name, at, sig.params[i].name)));
  std::vector<std::optional<TV>> early(all.size());
  early[0] = TV{ref, ft};
  const Node &n = *keep(std::move(call));
  return genCall(n, sigs_.at(proxy), all, &early);
}

// The function that reads a closure of `closureType` at an address,
// `pia.closure_unpack`: a proxy, so the verifier takes its result as
// any closure of the type.
std::optional<std::string> Gen::closureUnpack(Type closureType,
                                              syntax::SourceLoc at) {
  auto rt = mlir::cast<RecordType>(closureType);
  std::string symbol = cat("unpack[", rt.getName().str(), "]");
  if (sigs_.count(symbol))
    return symbol;
  auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
  Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
  Node *p = params->add(syntax::makeNode(NodeKind::Param, at, "pia$env"));
  p->add(annotOf(*syntax::makeNode(NodeKind::TypeName, at, "usize"), at));
  item->add(retAnnotNode(
      annotOf(*syntax::makeNode(NodeKind::TypeName, at, rt.getName().str()),
              at),
      at));
  item->add(syntax::makeNode(NodeKind::Contracts, at));
  item->add(syntax::makeNode(NodeKind::Name, at, "pia$env"));
  sema::FuncSig sig;
  sig.name = symbol;
  sig.item = item.get();
  synthesized_.push_back(std::move(item));
  if (!sema::resolveSignature(sig, types_, diags_))
    return std::nullopt;
  sigs_.emplace(symbol, std::move(sig));
  addOverload(symbol, symbol);
  pendingInstances_.push_back(symbol);
  proxies_.insert(symbol);
  closureUnpacks_.insert(symbol);
  return symbol;
}

R Gen::genClosureUnpack(const Node &body, const sema::FuncSig &sig,
                        Block *entry) {
  auto op = create<ClosureUnpackOp>(loc(body), mlir::TypeRange{sig.result},
                                    entry->getArgument(0));
  return TV{op->getResult(0), sig.result};
}

// The function that stores a closure of `closureType` back at its
// address, `pia.closure_store`: a proxy too, after a lambda that writes
// what it captures.
std::optional<std::string> Gen::closureStore(Type closureType,
                                             syntax::SourceLoc at) {
  auto rt = mlir::cast<RecordType>(closureType);
  std::string symbol = cat("store[", rt.getName().str(), "]");
  if (sigs_.count(symbol))
    return symbol;
  auto item = syntax::makeNode(NodeKind::LetItem, at, symbol);
  Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
  Node *p = params->add(syntax::makeNode(NodeKind::Param, at, "pia$env"));
  p->add(annotOf(*syntax::makeNode(NodeKind::TypeName, at, "usize"), at));
  Node *c = params->add(syntax::makeNode(NodeKind::Param, at, "pia$closure"));
  c->add(annotOf(*syntax::makeNode(NodeKind::TypeName, at, rt.getName().str()),
                 at));
  item->add(retAnnotNode(
      annotOf(*syntax::makeNode(NodeKind::TypeName, at, "unit"), at), at));
  item->add(syntax::makeNode(NodeKind::Contracts, at));
  item->add(syntax::makeNode(NodeKind::Unit, at));
  sema::FuncSig sig;
  sig.name = symbol;
  sig.item = item.get();
  synthesized_.push_back(std::move(item));
  if (!sema::resolveSignature(sig, types_, diags_))
    return std::nullopt;
  sigs_.emplace(symbol, std::move(sig));
  addOverload(symbol, symbol);
  pendingInstances_.push_back(symbol);
  proxies_.insert(symbol);
  closureStores_.insert(symbol);
  return symbol;
}

R Gen::genClosureStore(const Node &body, Block *entry) {
  create<ClosureStoreOp>(loc(body), entry->getArgument(0),
                         mlir::ValueRange{entry->getArgument(1)});
  return TV{Value(), unitType()};
}

// `h x` through a mutable function reference: a call of its proxy, or,
// in the proxy itself, the indirect call.
R Gen::genReferenceCall(const Node &n, const BindingPtr &h, Type expected) {
  std::vector<const Node *> args;
  for (size_t i = 1; i < n.kids.size() && !passesNothing(n); ++i)
    args.push_back(n.kids[i].get());
  auto ft = mlir::cast<mlir::FunctionType>(h->type);
  if (!h->arrowType && !(h->isParam && h->name == "pia$reference"))
    return fail(n, cat("'", h->name,
                       "' is a copy of a mutable function "
                       "reference; call the reference itself, as copies come "
                       "later (ADR 0071)"));
  if (!h->arrowType) {
    // The proxy's own parameter.
    if (args.size() != ft.getNumInputs())
      return fail(n, cat("the reference takes ",
                         plural(ft.getNumInputs(), "argument")));
    llvm::SmallVector<Value> operands;
    for (size_t i = 0; i < args.size(); ++i) {
      R a = genExpr(*args[i], ft.getInput(i));
      R c = a ? coerce(*a, ft.getInput(i), *args[i]) : std::nullopt;
      if (!c)
        return std::nullopt;
      operands.push_back(c->value);
    }
    noteReenters();
    auto call = create<mlir::func::CallIndirectOp>(loc(n), h->value, operands);
    if (ft.getNumResults() == 0)
      return unit();
    return TV{call.getResult(0), ft.getResult(0)};
  }
  if (contract_ || ghost_)
    return fail(n, "a call through a mutable function reference is code, "
                   "not part of a contract");
  Arrow arrow = arrowOf(*h->arrowType);
  std::optional<std::string> proxy =
      referenceProxy(h->name, arrow, ft, *h->arrowType);
  if (!proxy)
    return std::nullopt;
  auto self = syntax::makeNode(NodeKind::Name, n.kids[0]->loc, h->name);
  std::vector<const Node *> all{keep(std::move(self))};
  referenceSelf_.insert(all[0]);
  all.insert(all.end(), args.begin(), args.end());
  std::vector<std::optional<TV>> early(all.size());
  early[0] = TV{h->value, ft};
  R r = genCall(n, sigs_.at(*proxy), all, &early);
  (void)expected;
  return r;
}

// A copy of `body` where each use of the local `name` is `()`.
NodePtr Gen::withUnit(const Node &body, const std::string &name) {
  if (body.kind == NodeKind::Name && body.text == name)
    return syntax::makeNode(NodeKind::Unit, body.loc);
  NodePtr copy = syntax::clone(body);
  syntax::preorder(*copy, [&](Node &n) {
    llvm::erase_if(n.kids, [&](const NodePtr &k) {
      return k->kind == NodeKind::Capture && k->text == name;
    });
    for (NodePtr &k : n.kids)
      if (k->kind == NodeKind::Name && k->text == name)
        k = syntax::makeNode(NodeKind::Unit, k->loc);
    return true;
  });
  return copy;
}

} // namespace pia::irgen
