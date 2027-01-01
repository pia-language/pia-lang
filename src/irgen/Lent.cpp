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

// `unsafe lent at n = false`: the bytes are not the caller's again. Null for
// anything else.
const Node *givenAway(const Node &n) {
  const bool eq =
      (n.kind == NodeKind::Binary && n.text == "=") ||
      (n.kind == NodeKind::Apply && n.kids.size() == 3 &&
       n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == "eq" &&
       n.kids[0]->flags.find("prelude") != std::string::npos);
  if (!eq || n.kids.size() < 2)
    return nullptr;
  const Node &what = *n.kids[n.kids.size() - 2], &no = *n.kids.back();
  return isLent(what) && no.kind == NodeKind::BoolLit && no.text == "false"
             ? &what
             : nullptr;
}

void givenIn(const Node &n, std::vector<const Node *> &out) {
  if (isAnd(n)) {
    givenIn(*n.kids[n.kids.size() - 2], out);
    givenIn(*n.kids.back(), out);
  } else if (const Node *what = givenAway(n)) {
    out.push_back(what);
  }
}

bool sameText(const Node &a, const Node &b) {
  return a.kind == b.kind && a.text == b.text &&
         llvm::equal(a.kids, b.kids,
                     [](const syntax::NodePtr &x, const syntax::NodePtr &y) {
                       return (!x && !y) || (x && y && sameText(*x, *y));
                     });
}

} // namespace

// The `unsafe lent at n = false` of its `ensures`.
std::vector<const Node *> Gen::givenClauses(const Node *item) {
  std::vector<const Node *> out;
  if (!item || item->kids.size() < 3 || !item->kids[2])
    return out;
  for (const syntax::NodePtr &c : item->kids[2]->kids)
    if (c->kind == NodeKind::Ensures)
      givenIn(*c->kids[0], out);
  return out;
}

bool Gen::givesAway(const Node *item, llvm::StringRef param) {
  return llvm::any_of(givenClauses(item), [&](const Node *c) {
    return c->kids.size() > 2 && c->kids[2]->text == param;
  });
}

bool Gen::saysGivenAway(const Node &n) { return givenAway(n) != nullptr; }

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
    if (n.kind == NodeKind::Apply && n.kids.size() == 2 &&
        n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == "size_of")
      return nullptr;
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
                          "parameters, 'size_of' and numbers, and '",
                          o->text, "' is neither"))
          .has_value();
  }
  for (const Node *c : givenClauses(&item)) {
    if (llvm::none_of(asked, [&](const Node *a) { return sameText(*a, *c); }))
      return fail(*c, "bytes that are not lent after the call were lent to it: "
                      "say the same 'unsafe lent' in a 'requires'")
          .has_value();
    said.insert(c);
  }
  std::function<bool(const Node &)> walk = [&](const Node &n) {
    if (n.kind == NodeKind::Assume) {
      std::vector<const Node *> assumed;
      lentIn(*n.kids[0], assumed);
      said.insert(assumed.begin(), assumed.end());
    }
    if (isLent(n) && !said.contains(&n))
      return fail(n, "'unsafe lent' stands on its own or as one side of '&&' "
                     "in a 'requires' or an 'assume', or in an 'ensures' with "
                     "'= false' after it, where the bytes are not the "
                     "caller's again")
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
                   const std::optional<Place> &over, bool mayGive, bool asked) {
  Location l = loc(clause);
  R count = genContractExpr(*clause.kids[3], types_.usize());
  if (!count)
    return false;
  // That many bytes are in the address space, so a sum such as `32 + size_of t`
  // is one of its numbers: the call that lent them has shown that
  // (lendBytes), or the program vouches for it. A product is a goal here.
  Type usize = types_.usize();
  auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
  std::function<void(Value)> fits = [&](Value v) {
    auto add = v.getDefiningOp<AddOp>();
    if (!add || add->hasAttr("pia.exact"))
      return;
    Value a = add.getLhs(), b = add.getRhs();
    fits(a);
    fits(b);
    add.setOverflowAttr(wrap);
    exactWrap(add);
    Value top = counterConst(l, std::numeric_limits<uint64_t>::max());
    derivedAssume(l, cmp(l, CmpPredicate::le, a,
                         exactWrap(create<SubOp>(l, usize, top, b, wrap))));
  };
  Value len;
  if (mlir::isa<IntType>(count->value.getType())) {
    fits(count->value);
    len = toIndex(l, count->value);
  } else {
    // Of a narrower number, such as `i * 8 + 8`, which counts as in code.
    auto index = genIndexValue(*clause.kids[3]);
    if (!index)
      return false;
    len = *index;
  }
  auto view =
      create<ViewOp>(l, SliceType::get(&ctx_, types_.builtin("u8")), at, len);
  view->setAttr("pia.lent", b_.getUnitAttr());
  // For the core file: what a contract says, not an `assume` (Pia.Check.Lends).
  if (asked)
    view->setAttr("pia.asked", b_.getUnitAttr());
  Value start = startOf(l, view);
  derivedAssume(l, cmp(l, CmpPredicate::eq, start, at));
  // A view of the bytes may not outlive the call: they are the caller's again.
  auto lender = std::make_shared<Binding>();
  lender->name =
      clause.kids[2]->kind == NodeKind::Name ? clause.kids[2]->text : "at";
  lender->temporary = lender->atAddress = true;
  // What was vouched for may be given away; what a caller lent, where the
  // contract says so.
  lender->mayGive = mayGive;
  lender->loopDepth = loopDepth_;
  addresses_[sameNumber(at)] = {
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
    if (!at || !takeLent(*c, at->value, std::nullopt,
                         givesAway(&item, c->kids[2]->text), /*asked=*/true))
      return false;
  }
  return true;
}

// What an imported function's `requires` asks to be lent. There is no body to
// use it: a call is held to it, and the core file says so.
bool Gen::sayLentParams(const Node &item) {
  for (const Node *c : lentClauses(&item)) {
    BindingPtr b = lookup(c->kids[2]->text);
    R at = b ? genExpr(*c->kids[2], types_.usize()) : R();
    if (at)
      at = coerce(*at, types_.usize(), *c->kids[2]);
    std::optional<Value> count = at ? genIndexValue(*c->kids[3]) : std::nullopt;
    if (!count)
      return false;
    auto view =
        create<ViewOp>(loc(*c), SliceType::get(&ctx_, types_.builtin("u8")),
                       at->value, *count);
    view->setAttr("pia.lent", b_.getUnitAttr());
    view->setAttr("pia.asked", b_.getUnitAttr());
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
    if (!at)
      return false;
    std::optional<Place> in = placeOf(at->value);
    if (in && !stillLent(*c, *in))
      return false;
    if (!takeLent(*c, at->value, in, /*mayGive=*/true))
      return false;
  }
  return true;
}

// Whether the bytes at an address are still the function's: a call may have
// given them away, or what they are part of was moved.
bool Gen::stillLent(const Node &n, const Place &at) {
  for (const BindingPtr &x : at.lenders)
    if (auto m = moved_.find(x); m != moved_.end() && !m->second.unset)
      return fail(n,
                  cat("the bytes at this address are not this function's "
                      "any more: '",
                      x->name, m->second.maybe ? "' may have been " : "' was ",
                      m->second.what, " at line ", m->second.at.line))
          .has_value();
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
    if (!stillLent(*args[i], *at))
      return false;
    Lent lent;
    if (givesAway(sig.item, sig.params[i].name)) {
      if (at->lenders.size() != 1 || !at->lenders[0]->mayGive)
        return fail(
                   *args[i],
                   cat("'", sig.source(), "' does not give back the bytes at '",
                       sig.params[i].name, "', and ",
                       at->lenders.size() == 1 && at->lenders[0]->atAddress
                           ? cat("the caller of this function gets them back; "
                                 "say 'ensures unsafe lent ",
                                 at->lenders[0]->name, " ... = false' here too")
                           : std::string("this address is in a buffer that is "
                                         "still there after the call")))
            .has_value();
      // What they were known to be part of would still reach them.
      if (at->over) {
        const std::vector<BindingPtr> &from = at->over->lenders;
        auto given = [&](const BindingPtr &x) {
          auto m = moved_.find(x);
          return m != moved_.end() && !m->second.maybe;
        };
        // A region, and what a parameter holds of its caller's, have no name
        // here: these bytes of theirs were reached through what was given up.
        const bool any = llvm::any_of(from, given);
        auto kept = llvm::find_if(from, [&](const BindingPtr &x) {
          return !given(x) && !(any && (x->region || x->selfLent));
        });
        if (kept != from.end())
          return fail(*args[i],
                      cat("'", sig.source(),
                          "' does not give back the bytes at '",
                          sig.params[i].name, "', which are part of '",
                          (*kept)->name, "'; give up '", (*kept)->name,
                          "' before the call, as a 'match' that takes it "
                          "apart does"))
              .has_value();
      }
      lent.gone = at->lenders[0];
    }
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
    // `size_of t` is of the callee's t.
    std::vector<std::map<std::string, Type>> outer =
        types_.replaceTypeScopes({});
    pushTypesOf(sig);
    std::optional<Value> count = genIndexValue(*c->kids[3]);
    types_.replaceTypeScopes(std::move(outer));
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
    lent.param = i;
    lent.part = create<SliceOp>(l, SliceType::get(&ctx_, byte), bytesOf(l, *at),
                                toIndex(l, lo), toIndex(l, hi));
    // For the core file: these are the bytes that the call lends.
    lent.part.getDefiningOp()->setAttr("pia.lends", b_.getUnitAttr());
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
                   llvm::ArrayRef<Lent> lents, const sema::FuncSig &sig) {
  llvm::StringRef callee = sig.source();
  // A call that reaches module state reads it again after it. The bytes are
  // forgotten before that, so that nothing is read in between (pia-check,
  // Pia.Check.Lends).
  mlir::Operation *call = nullptr;
  if (mlir::Block *block = b_.getInsertionBlock())
    for (auto it = b_.getInsertionPoint(); !call && it != block->begin();)
      if (auto c = mlir::dyn_cast<mlir::func::CallOp>(&*--it);
          c && c.getCallee() == sig.name)
        call = c;
  auto forget = [&](const Node &at, Value buffer, bool range,
                    const std::vector<BindingPtr> &lenders, bool gone = false) {
    Location l = loc(at);
    auto here = b_.saveInsertionPoint();
    if (range && call)
      b_.setInsertionPointAfter(call);
    auto h = create<contract::HavocOthersOp>(l, buffer, buffer, Value(),
                                             Value(), Value(), Value());
    b_.restoreInsertionPoint(here);
    h->setAttr("pia.lent", b_.getUnitAttr());
    if (range)
      h->setAttr("pia.range", b_.getUnitAttr());
    // For the core file: the call keeps the bytes (pia-check, Pia.Check.Gone).
    if (gone)
      h->setAttr("pia.gone", b_.getUnitAttr());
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
    if (x.gone)
      moved_[x.gone] = Move{args[x.param]->loc,
                            cat("given away to '", callee, "'"),
                            false,
                            args[x.param],
                            false,
                            loopDepth_};
    if (!forget(*args[x.param], x.elements, /*range=*/true, x.lenders,
                /*gone=*/x.gone != nullptr))
      return false;
    if (!x.over || x.gone)
      continue;
    if (!forget(*args[x.param], x.over->buffer, /*range=*/false,
                x.over->lenders))
      return false;
  }
  return true;
}

} // namespace pia::irgen
