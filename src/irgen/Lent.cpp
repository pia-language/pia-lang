// `unsafe lent at n` (ADR 0148): a contract that says the n bytes from the
// address `at` are lent to the function, as a writable slice of them would be.
#include "irgen/Gen.h"

namespace pia::irgen {

namespace {

bool isAnd(const Node &n) {
  return (n.kind == NodeKind::Binary && n.text == "&&") ||
         (n.kind == NodeKind::Apply && n.kids.size() == 3 &&
          n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == "and" &&
          n.kids[0]->flags.find("prelude") != std::string::npos);
}

// The parser flags the name where the file has a foreign function `lent`.
bool isLent(const Node &n) {
  return n.kind == NodeKind::Apply && n.kids.size() >= 2 &&
         n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == "unsafe" &&
         n.kids[1]->kind == NodeKind::Name && n.kids[1]->text == "lent" &&
         n.kids[1]->flags.empty();
}

// The `unsafe lent` that `n` says on their own, or as one side of `&&`.
void lentIn(const Node &n, std::vector<const Node *> &out) {
  if (isAnd(n)) {
    lentIn(*n.kids[n.kids.size() - 2], out);
    lentIn(*n.kids.back(), out);
  } else if (isLent(n)) {
    out.push_back(&n);
  }
}

} // namespace

std::vector<const Node *> Gen::lentClauses(const Node *item) {
  std::vector<const Node *> out;
  if (!item || item->kids.size() < 3 || !item->kids[2])
    return out;
  for (const syntax::NodePtr &c : item->kids[2]->kids)
    if (c->kind == NodeKind::Requires)
      lentIn(*c->kids[0], out);
  return out;
}

// Holds every `unsafe lent` of an item to where it means something: a
// `requires` of a function that runs to its end where it is called, about one
// of its parameters, or an `assume`.
bool Gen::checkLentForms(const Node &item, const sema::FuncSig &sig,
                         bool noCode) {
  std::vector<const Node *> asked = lentClauses(&item);
  std::set<const Node *> said(asked.begin(), asked.end());
  std::set<std::string> params, seen;
  for (const sema::Param &p : sig.params)
    params.insert(p.name);
  std::function<const Node *(const Node &)> other =
      [&](const Node &n) -> const Node * {
    if (n.kind == NodeKind::Name && !hasFlag(n, "prelude") &&
        !params.contains(n.text))
      return &n;
    for (const syntax::NodePtr &k : n.kids)
      if (k)
        if (const Node *o = other(*k))
          return o;
    return nullptr;
  };
  for (const Node *c : asked) {
    if (noCode)
      return fail(*c, "'unsafe lent' is for a function that runs, not for a "
                      "concept, a spec function or a lemma")
          .has_value();
    if (hasFlag(item, kSuspends) || (sig.result && isFrame(sig.result)))
      return fail(*c, "'unsafe lent' is for a function that runs to its end "
                      "where it is called: the bytes are back with the caller "
                      "after the call")
          .has_value();
    if (c->kids.size() != 4)
      return fail(*c, "'unsafe lent' takes an address and how many bytes, as "
                      "in 'unsafe lent at 8'")
          .has_value();
    if (c->kids[2]->kind != NodeKind::Name ||
        !params.contains(c->kids[2]->text))
      return fail(*c->kids[2], "'unsafe lent' in a contract is about a "
                               "parameter, which holds the address")
          .has_value();
    if (!seen.insert(c->kids[2]->text).second)
      return fail(*c, cat("'", c->kids[2]->text, "' is lent twice"))
          .has_value();
    if (const Node *o = other(*c->kids[3]))
      return fail(*o, cat("how many bytes are lent is said with the "
                          "parameters and numbers, and '",
                          o->text, "' is neither"))
          .has_value();
  }
  std::function<bool(const Node &)> walk = [&](const Node &n) {
    if (n.kind == NodeKind::Assume) {
      std::vector<const Node *> assumed;
      lentIn(*n.kids[0], assumed);
      said.insert(assumed.begin(), assumed.end());
    }
    if (isLent(n) && !said.contains(&n))
      return fail(n, "'unsafe lent' stands on its own or as one side of '&&' "
                     "in a 'requires' or an 'assume'")
          .has_value();
    return llvm::all_of(
        n.kids, [&](const syntax::NodePtr &k) { return !k || walk(*k); });
  };
  return walk(item);
}

// In a contract, `unsafe lent at n` is true: a call and the body each see to
// what it means (lendBytes, takeLent).
R Gen::genLent(const Node &n) {
  if (!contract_)
    return fail(n, "'unsafe lent' is for contracts and 'assume'");
  return TV{boolConst(loc(n), true), boolType()};
}

// The `n` bytes at the address `at` as a buffer of their own, whose views
// checked as those of any buffer (viewWithin). `over` is what the program knew
// the address to be part of, if anything.
bool Gen::takeLent(const Node &clause, Value at,
                   const std::optional<Place> &over) {
  auto len = genIndexValue(*clause.kids[3]);
  if (!len)
    return false;
  Location l = loc(clause);
  auto view =
      create<ViewOp>(l, SliceType::get(&ctx_, types_.builtin("u8")), at, *len);
  view->setAttr("pia.lent", b_.getUnitAttr());
  Value start = startOf(l, view);
  derivedAssume(l, cmp(l, CmpPredicate::eq, start, at));
  // A view of the bytes may not outlive the call: they are the caller's again.
  auto lender = std::make_shared<Binding>();
  lender->name =
      clause.kids[2]->kind == NodeKind::Name ? clause.kids[2]->text : "at";
  lender->temporary = lender->atAddress = true;
  addresses_[at] = {
      view, {lender}, over ? std::make_shared<Place>(*over) : nullptr};
  return true;
}

// The body's side: what its `requires` lend it.
bool Gen::takeLentParams(const Node &item) {
  for (const Node *c : lentClauses(&item)) {
    BindingPtr b = lookup(c->kids[2]->text);
    R at = b ? genExpr(*c->kids[2], types_.usize()) : R();
    if (at)
      at = coerce(*at, types_.usize(), *c->kids[2]);
    if (!at || !takeLent(*c, at->value, std::nullopt))
      return false;
  }
  return true;
}

// `assume unsafe lent at n`: vouched for, and in the trust report as any
// `assume` is.
bool Gen::assumeLent(const Node &predicate) {
  std::vector<const Node *> clauses;
  lentIn(predicate, clauses);
  for (const Node *c : clauses) {
    if (contract_ || ghost_)
      return fail(*c, "'assume unsafe lent' is for code").has_value();
    if (c->kids.size() != 4)
      return fail(*c, "'unsafe lent' takes an address and how many bytes, as "
                      "in 'unsafe lent at 8'")
          .has_value();
    R at = genExpr(*c->kids[2], types_.usize());
    if (at)
      at = coerce(*at, types_.usize(), *c->kids[2]);
    if (!at || !takeLent(*c, at->value, placeOf(at->value)))
      return false;
  }
  return true;
}

// The caller's side: the bytes that each `unsafe lent` of the callee asks for,
// as a part of the buffer that the address is known to be in.
bool Gen::lendBytes(const Node &n, const sema::FuncSig &sig,
                    const std::vector<const Node *> &args,
                    llvm::ArrayRef<Value> operands, std::vector<Lent> &out) {
  if (contract_ || ghost_)
    return true;
  for (const Node *c : lentClauses(sig.item)) {
    size_t i = 0;
    while (i < sig.params.size() && sig.params[i].name != c->kids[2]->text)
      ++i;
    if (i >= args.size() || i >= operands.size())
      return fail(n, "internal error: no argument for 'unsafe lent'")
          .has_value();
    const std::string need =
        cat("'", sig.source(), "' has to be lent the bytes at '",
            sig.params[i].name, "'");
    if (spread_)
      return fail(*args[i], cat(need, ", and in a 'spread' the other "
                                      "iterations may reach them too"))
          .has_value();
    std::optional<Place> at = placeOf(operands[i]);
    if (!at)
      return fail(*args[i],
                  cat(need, ", and nothing here says what this address is in: "
                            "pass one made with 'unsafe pointer' in this "
                            "function, or say 'assume unsafe lent' of it"))
          .has_value();
    // The callee may leave any bytes there.
    if (Type held = elementType(at->buffer.getType()); !anyPattern(held))
      return fail(*args[i],
                  cat(need,
                      ", and may leave any bytes there, which need not "
                      "be a value of '",
                      typeName(held),
                      "'; say 'assume unsafe lent' of the address if what it "
                      "leaves is never read as one"))
          .has_value();
    pushScope();
    for (size_t k = 0; k < sig.params.size() && k < operands.size(); ++k)
      bind(sig.params[k].name, operands[k], sig.params[k].type, false);
    std::optional<Value> count = genIndexValue(*c->kids[3]);
    popScope();
    if (!count)
      return false;
    Location l = loc(*args[i]);
    Type usize = types_.usize(), byte = types_.builtin("u8");
    auto mode = OverflowModeAttr::get(&ctx_, OverflowMode::proof);
    Value lo = counterConst(l, 0);
    for (auto [less, by] : at->steps)
      lo = less ? create<SubOp>(l, usize, lo, by, mode).getResult()
                : create<AddOp>(l, usize, lo, by, mode).getResult();
    Value hi = create<AddOp>(
        l, usize, lo, create<FromIndexOp>(l, usize, *count).getResult(), mode);
    Lent lent;
    lent.param = i;
    lent.part = create<SliceOp>(l, SliceType::get(&ctx_, byte), bytesOf(l, *at),
                                toIndex(l, lo), toIndex(l, hi));
    lent.elements = lent.part;
    // Of a buffer of wider numbers, each one that has a byte of them.
    Type held = elementType(at->buffer.getType());
    if (uint64_t size = elementBytes(held);
        size > 1 && !elementsAreFields(held)) {
      auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
      Value k = counterConst(l, size);
      Value last = create<DivOp>(
          l, usize,
          create<AddOp>(l, usize, hi, counterConst(l, size - 1), wrap), k,
          wrap);
      lent.elements = create<SliceOp>(
          l, SliceType::get(&ctx_, held), at->buffer,
          toIndex(l, create<DivOp>(l, usize, lo, k, wrap)), toIndex(l, last));
    }
    lent.lenders = at->lenders;
    lent.over = at->over;
    out.push_back(std::move(lent));
  }
  return true;
}

// After the call, the bytes are the caller's again, and what it knew of them is
// not known any more.
bool Gen::takeBack(const std::vector<const Node *> &args,
                   llvm::ArrayRef<Lent> lents) {
  auto forget = [&](const Node &at, Value buffer, bool range,
                    const std::vector<BindingPtr> &lenders) {
    Location l = loc(at);
    auto h = create<contract::HavocOthersOp>(l, buffer, buffer, Value(),
                                             Value(), Value(), Value());
    h->setAttr("pia.lent", b_.getUnitAttr());
    if (range)
      h->setAttr("pia.range", b_.getUnitAttr());
    auto rb = std::make_shared<Binding>();
    rb->name = "the memory at this address";
    rb->lenders = lenders;
    // An `assume` vouches that the bytes may be written.
    if (!wroteThrough(at, rb,
                      llvm::ArrayRef<Value>(fieldSource(bufferOf(buffer))),
                      Type(), range ? buffer : Value(), /*named=*/false,
                      /*mayWrite=*/!range))
      return false;
    for (const BindingPtr &x : lenders)
      if (!x->region && !x->arena && !x->selfLent && !x->kept)
        forgetBorrowers(l, x, Type(), {}, nullptr, /*castsOnly=*/false,
                        range ? buffer : Value());
    return true;
  };
  for (const Lent &x : lents) {
    if (!forget(*args[x.param], x.elements, /*range=*/true, x.lenders))
      return false;
    if (!x.over)
      continue;
    if (!forget(*args[x.param], x.over->buffer, /*range=*/false,
                x.over->lenders))
      return false;
  }
  return true;
}

} // namespace pia::irgen
