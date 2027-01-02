// Gen's methods for calls and what their arguments may share.
#include "irgen/Gen.h"
#include "syntax/NamedStates.h"

#include <format>

namespace pia::irgen {

// The record type of a call's first argument, `x` or `old x`, read from
// its binding without generating it. Null for any other argument.
RecordType Gen::firstRecord(const Node &call) {
  if (call.kids.size() < 2)
    return {};
  const Node *a = call.kids[1].get();
  if (a->kind == NodeKind::Apply && a->kids.size() == 2 &&
      a->kids[0]->kind == NodeKind::Name && a->kids[0]->flags.empty() &&
      a->kids[0]->text == "old")
    a = a->kids[1].get();
  if (a->kind != NodeKind::Name || !a->flags.empty())
    return {};
  BindingPtr b = lookup(a->text);
  return b ? mlir::dyn_cast_or_null<RecordType>(b->type) : RecordType();
}

// Whether some function of `set` may take a `t` first. One whose first
// parameter is another record or a number cannot; any other, a generic
// one whose parameter `t` fits, or one this cannot tell, may.
bool Gen::mayTakeFirst(llvm::ArrayRef<sema::FuncSig *> set, RecordType t) {
  for (sema::FuncSig *f : set) {
    if (!f->isGeneric()) {
      if (f->params.empty())
        continue;
      Type p = f->params[0].type;
      if (p == t || !mlir::isa_and_nonnull<RecordType, IntType>(p))
        return true;
      continue;
    }
    if (!f->item)
      return true;
    std::vector<const Node *> ps = valueParamsOf(*f);
    if (ps.empty())
      continue;
    if (ps[0]->kids.empty() || ps[0]->kids[0]->kind != NodeKind::Annot ||
        ps[0]->kids[0]->kids.size() < 2)
      return true;
    // unify lets a record of another name through, for coercion to
    // check, so the written type's name is compared here.
    const Node &w = *ps[0]->kids[0]->kids[1];
    const Node *head =
        w.kind == NodeKind::TypeApp && !w.kids.empty() ? w.kids[0].get() : &w;
    if (head->kind != NodeKind::TypeName && head->kind != NodeKind::Name)
      return true;
    const sema::Generic *g = types_.generic(head->text);
    if (llvm::is_contained(f->typeParams, head->text) ||
        (g && g->value->flags == "alias") ||
        shortName(head->text) == shortName(t.getName()))
      return true;
  }
  return false;
}

// `btree_map` for `Pia.Mem.BtreeMap.btree_map<u16, u8>`.
llvm::StringRef Gen::shortName(llvm::StringRef name) {
  name = name.take_until([](char c) { return c == '<'; });
  return name.substr(name.rfind('.') + 1);
}

// The function an unqualified call `f x ...` falls back to when no `f`
// in scope may take `x`: `M.f`, where M is the module that defines the
// record type of `x`, if its interface exports `f`. Walks, `m.[k]`,
// `drop`, `~>` and `splice` find their functions the same way. A local
// or imported `f` that takes `x` wins, so the fallback gives meaning only
// to calls that were errors. Empty when there is none.
std::string Gen::containerCallee(const Node &n) {
  const Node &f = *n.kids[0];
  if (f.kind != NodeKind::Name || !f.flags.empty() ||
      f.text.find('.') != std::string::npos || lookup(f.text))
    return "";
  RecordType rt = firstRecord(n);
  std::string from = rt ? moduleOf(rt) : "";
  if (from.empty())
    return "";
  // A function entered from outside is renamed behind its wrapper, with
  // the calls of its name; the other module's keeps its own.
  llvm::StringRef written = sema::behindWrapper(f.text);
  std::string q = cat(from, ".", written.str());
  bool object = n.flags == kAppliesObject;
  if (overloadSet(q).empty() && (object || findHof(q) == hofs_.end()))
    return "";
  std::vector<sema::FuncSig *> here = overloadSet(f.text);
  if (auto h = findHof(f.text); !object && h != hofs_.end())
    for (sema::FuncSig &sig : h->second)
      here.push_back(&sig);
  if (mayTakeFirst(here, rt))
    return "";
  return q;
}

// The function a qualified call `M.f x ...` from another module's
// generic code means when no `M.f` may take `x`: `R.f`, or `f` here,
// where R is the module that defines x's record type and meets the
// concept requirement `f` names. An import qualifies a generic's call of
// a requirement by its own module when that module also defines an `f`,
// as Pia.Range's `rest_len` for each adaptor; the instance's own is in
// the instance type's module (ADR 0105, views as boxes). Empty when
// there is none.
std::string Gen::requirementCallee(const Node &n) {
  const Node &f = *n.kids[0];
  if (f.kind != NodeKind::Name || !f.flags.empty() || lookup(f.text))
    return "";
  size_t dot = f.text.rfind('.');
  if (dot == std::string::npos)
    return "";
  // The first argument's record type: of a name, `old` of one, or a
  // field of one, `x.inner`, read without generating it.
  std::function<RecordType(const Node &)> recordOf =
      [&](const Node &a) -> RecordType {
    if (a.kind == NodeKind::Apply && a.kids.size() == 2 &&
        a.kids[0]->kind == NodeKind::Name && a.kids[0]->flags.empty() &&
        a.kids[0]->text == "old")
      return recordOf(*a.kids[1]);
    if (a.kind == NodeKind::Name && a.flags.empty()) {
      BindingPtr b = lookup(a.text);
      return b ? mlir::dyn_cast_or_null<RecordType>(b->type) : RecordType();
    }
    if (a.kind == NodeKind::Field && a.kids.size() == 1)
      if (RecordType base = recordOf(*a.kids[0]))
        for (auto [name, t] :
             llvm::zip(base.getFieldNames(), base.getFieldTypes()))
          if (name == a.text)
            return mlir::dyn_cast<RecordType>(t);
    return {};
  };
  if (n.kids.size() < 2)
    return "";
  RecordType rt = recordOf(*n.kids[1]);
  if (!rt)
    return "";
  std::string from = moduleOf(rt);
  if (from == f.text.substr(0, dot))
    return "";
  std::string q = from.empty() ? f.text.substr(dot + 1)
                               : cat(from, ".", f.text.substr(dot + 1));
  if (mayTakeFirst(overloadSet(f.text), rt))
    return "";
  std::vector<sema::FuncSig *> there = overloadSet(q);
  if (there.empty() || !mayTakeFirst(there, rt))
    return "";
  return q;
}

// `f x ...` as `q x ...`, for containerCallee.
R Gen::genQualifiedCall(const Node &n, const std::string &q, Type expected) {
  syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, n.loc);
  c->add(syntax::makeNode(NodeKind::Name, n.kids[0]->loc, q));
  for (size_t i = 1; i < n.kids.size(); ++i)
    c->add(syntax::clone(*n.kids[i]));
  return genInstead(n, std::move(c), expected);
}

R Gen::genApply(const Node &n, Type expected) {
  if (n.flags == "drop")
    return genDrop(n);
  if (n.flags == "slots")
    return genSlotsEnd(n);
  if (const sema::FuncSig *f = literalFunction(n)) {
    std::optional<std::string> t = needLiteral(
        n, cat("'", f->source(), "' makes a string literal from others"));
    return t ? textValue(n, *t) : std::nullopt;
  }
  // `drop x` in an instance at a type with no drop, which its concept's
  // `drop` allows.
  if (const Node &f = *n.kids[0];
      inInstance_ && n.kids.size() == 2 && f.kind == NodeKind::Name &&
      (f.text == "drop" || f.text == cat(sema::kStatefulPrefix, "drop")) &&
      n.kids[1]->kind == NodeKind::Name)
    if (BindingPtr b = lookup(n.kids[1]->text); b && dropsNothing(b->type))
      return unit();
  if (n.flags == "region")
    return genRegion(n, expected);
  if (std::optional<R> b = genTypeBound(n, expected))
    return *b;
  if (std::optional<R> b = genFloatBound(n))
    return *b;
  // `extend s (a | b) ?` builds a set operation with no view: it calls
  // `extend s a b 2` (ADR 0105, section 4).
  if (const Node &f = *n.kids[0];
      n.kids.size() == 3 && f.kind == NodeKind::Name && f.flags.empty() &&
      (f.text == "extend" || llvm::StringRef(f.text).ends_with(".extend")))
    if (int op = setOpOf(*n.kids[2]); op >= 0) {
      const Node &ab = *n.kids[2];
      syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, n.loc);
      c->add(syntax::clone(f));
      c->add(syntax::clone(*n.kids[1]));
      c->add(syntax::clone(*ab.kids[1]));
      c->add(syntax::clone(*ab.kids[2]));
      c->add(syntax::makeNode(NodeKind::IntLit, ab.loc, std::to_string(op)));
      return genInstead(n, std::move(c), expected);
    }
  // `m.[lo .. hi] |> filter p |> count`, and `every q` or `any q` in
  // place of `count`, consume a pipeline over a key range where it is
  // written (ADR 0105, section 5, amended 2026-12-11): the stages fold
  // into one predicate on the range's entries, and the call is the
  // container module's `count_where m lo hi p`, `every m lo hi p` or
  // `any m lo hi p`, each proved once in the library. `extend s v ?`
  // over filters calls `extend_where s m lo hi p`.
  if (std::optional<R> r = genRangeConsumer(n, expected))
    return *r;
  // A pipeline used as a value is a view record (ADR 0105, section 5).
  if (!contract_ && !ghost_ && escapingView(n))
    return genView(n);
  // `splice m.[lo .. hi] d ?` and `m.[lo .. hi] ~> d`, which the prelude
  // spells `move m.[lo .. hi] d`, move a key range of m into d: they
  // call `splice m lo hi d` and `move m lo hi d` (ADR 0105, section 3).
  // Only the two-argument form is rewritten, so `move m x d` of one key
  // is left alone. The prelude's quote marks its `move`, so the name's
  // flags are not checked.
  if (const Node &f = *n.kids[0];
      n.kids.size() == 3 && f.kind == NodeKind::Name && isRangeMove(f.text) &&
      n.kids[1]->kind == NodeKind::Index && n.kids[1]->kids.size() == 2 &&
      n.kids[1]->kids[1]->kind == NodeKind::Range) {
    const Node &range = *n.kids[1]->kids[1];
    if (range.kids.size() != 2 || range.kids[0]->kind == NodeKind::None ||
        range.kids[1]->kind == NodeKind::None)
      return fail(range, "moving a key range takes both bounds, "
                         "'m.[lo .. hi]', for now");
    syntax::NodePtr c = syntax::makeNode(NodeKind::Apply, n.loc);
    // An unqualified name, as `~>` writes it, is the function of the
    // map's own module, as a walk's functions are.
    syntax::NodePtr callee = syntax::clone(f);
    if (const Node &m = *n.kids[1]->kids[0];
        f.text.find('.') == std::string::npos && m.kind == NodeKind::Name)
      if (BindingPtr mb = lookup(m.text))
        if (auto rt = mlir::dyn_cast<RecordType>(mb->type))
          if (std::string from = moduleOf(rt); !from.empty()) {
            std::string q = cat(from, ".", f.text);
            if (!overloadSet(q).empty())
              callee->text = q;
          }
    c->add(std::move(callee));
    c->add(syntax::clone(*n.kids[1]->kids[0]));
    c->add(syntax::clone(*range.kids[0]));
    c->add(syntax::clone(*range.kids[1]));
    c->add(syntax::clone(*n.kids[2]));
    return genInstead(n, std::move(c), expected);
  }
  if (const Node &f = *n.kids[0]; f.kind == NodeKind::Name && f.flags.empty() &&
                                  !lookup(f.text) &&
                                  overloadSet(f.text).empty()) {
    if (f.text == "unsafe")
      return genUnsafe(n, expected);
    if (f.text == "with_arena")
      return fail(n, "'with_arena' takes the arena's size in bytes, an "
                     "integer literal, and a function of the arena, as "
                     "in 'with_arena 256 (let (a) => use a)'");
    if (f.text == "extern")
      return fail(n, "'extern \"symbol\"' is only a function's whole body, "
                     "as in 'let f (x : i32) : i32 ensures true = extern "
                     "\"f\"'");
  }
  // `f<u8> x` names the type arguments; the rest are deduced.
  const Node *targs = nullptr;
  const Node *callee = n.kids[0].get();
  if (callee->kind == NodeKind::Instantiate) {
    targs = callee;
    callee = callee->kids[0].get();
  }
  const Node &fn = *callee;
  // `lanes_theory<t, k>.lane v 0` (ADR 0088) or `r.op x` through a
  // function reference field (ADR 0071).
  if (fn.kind == NodeKind::Field && !targs)
    return genFieldReferenceCall(n, expected);
  if (fn.kind != NodeKind::Name)
    return fail(fn, "only named functions can be called for now");
  size_t argc = n.kids.size() - 1;
  Location l = loc(n);
  // A name a quote made resolves where the metaprogram was defined, never
  // to a local at the expansion site (docs/meta.md, "Hygiene").
  bool local = fn.flags.empty() && lookup(fn.text);
  // `h x` through a mutable function reference (ADR 0071).
  if (local && !targs)
    if (BindingPtr h = lookup(fn.text); mlir::isa<mlir::FunctionType>(h->type))
      return genReferenceCall(n, h, expected);
  // `f x` through a borrowed reference, which may hold a closure (ADR
  // 0071, section 4).
  if (local && !targs)
    if (BindingPtr h = lookup(fn.text); types_.borrowedArrow(h->type))
      return genBorrowedCall(n, h);
  // `f x` for `f` of a distinct arrow type calls through its one field.
  if (local && !targs)
    if (BindingPtr f = lookup(fn.text); arrowField(f->type)) {
      auto field =
          syntax::makeNode(NodeKind::Field, fn.loc, *arrowField(f->type));
      field->add(syntax::clone(fn));
      auto call = syntax::makeNode(NodeKind::Apply, n.loc);
      call->add(std::move(field));
      for (size_t i = 1; i < n.kids.size(); ++i)
        call->add(syntax::clone(*n.kids[i]));
      return genFieldReferenceCall(*keep(std::move(call)));
    }
  // `g x` for a function object `g` is `apply g x` (ADR 0044, section 4).
  if (local && !targs)
    if (BindingPtr g = lookup(fn.text);
        mlir::isa<RecordType>(g->type) && !overloadSet("apply").empty()) {
      auto call = syntax::makeNode(NodeKind::Apply, n.loc);
      call->flags = kAppliesObject;
      call->add(syntax::makeNode(NodeKind::Name, fn.loc, "apply"));
      for (const NodePtr &k : n.kids)
        call->add(syntax::clone(*k));
      if (passesNothing(n))
        call->kids.pop_back();
      return genInstead(n, std::move(call), expected);
    }
  // `f x` where no `f` here takes `x`, but the module of `x`'s record
  // type exports one, calls that module's `f`.
  if (!local && !targs && fn.flags.empty() &&
      (!overloadSet(fn.text).empty() || findHof(fn.text) != hofs_.end()))
    if (std::string q = containerCallee(n); !q.empty())
      return genQualifiedCall(n, q, expected);
  if (!local && !targs && fn.flags.empty() && !overloadSet(fn.text).empty())
    if (std::string q = requirementCallee(n); !q.empty())
      return genQualifiedCall(n, q, expected);
  // A call of a `@collective` function in a spread body (ADR 0086).
  if (!local && fn.flags != "prelude" && &n != inCollective_ &&
      collectiveSig(fn.text))
    return genCollectiveApply(n, fn.text, expected);
  if (!local && fn.flags != "prelude")
    // In code from another module, its higher-order functions by their
    // own names, as its other functions are found (ADR 0039, section 6;
    // #257).
    if (auto h = findHof(fn.text);
        h != hofs_.end() && n.flags != kAppliesObject) {
      std::vector<const Node *> args;
      for (size_t i = 1; i < n.kids.size(); ++i)
        args.push_back(n.kids[i].get());
      return genMixedCall(n, fn.text, h->second, targs, args, expected);
    }
  if (!local && !targs && fn.flags != "prelude" && argc == 1)
    if (std::optional<R> d = genDistinctMake(n, fn.text, expected))
      return *d;
  if (!local && fn.flags != "prelude") {
    auto set = overloadSet(fn.text);
    if (set.empty() && checking_ && !types_.isCtorName(fn.text))
      if (std::string hint = notPromised(fn.text, {}); !hint.empty())
        return fail(fn, hint);
    if (!set.empty()) {
      std::vector<const Node *> args;
      for (size_t i = 1; i < n.kids.size(); ++i)
        args.push_back(n.kids[i].get());
      // `f ()` calls an `f` that takes nothing, as `f` alone does.
      if (passesNothing(n) && llvm::any_of(set, [&](sema::FuncSig *s) {
            ensureStaticParams(*s);
            return !s->isGeneric() && writtenParams(*s) == 0;
          }))
        args.clear();
      // In a generic body, a call with an argument of a type parameter's
      // type must find what it calls among what the constraints promise.
      if (set.size() > 1 || (checking_ && !set[0]->isGeneric()))
        return genOverloadedCall(n, fn.text, set, targs, args, expected);
      sema::FuncSig &sig = *set[0];
      if (sig.isGeneric())
        return genGenericCall(n, sig, targs, args, expected);
      if (targs)
        return fail(*targs, cat("'", fn.text,
                                "' is not generic, so it takes "
                                "no type arguments"));
      // `add 1`, with arguments left, is a function of the rest. The
      // buffers of statics' instances a callee takes are passed for it,
      // not left (#1271).
      ensureStaticParams(sig);
      if (args.size() < writtenParams(sig) && !args.empty() && !contract_ &&
          !ghost_)
        if (const Node *lam = partialLambda(n, sig))
          return genExpr(*lam, expected);
      return genCall(n, sig, args);
    }
  }
  if (targs)
    return fail(*targs, "only a generic function takes type arguments here; "
                        "a constructor takes them from its type, as in "
                        "'let r : option u8 = Some x'");
  if (!local && fn.flags != "prelude" && types_.isCtorName(fn.text)) {
    if (argc != 1)
      return fail(n, cat("'", fn.text, "' takes one payload"));
    const Node &arg = *n.kids[1];
    // A generic constructor with no expected instance takes its type
    // arguments from the payload: `Some x` with x : u8 is option<u8>.
    std::optional<TV> early;
    const sema::Ctor *c = nullptr;
    if (!types_.ctor(fn.text) && !instanceFor(fn.text, expected)) {
      if (arg.kind != NodeKind::Unit) {
        early = genExpr(arg, Type());
        if (!early)
          return std::nullopt;
      }
      c = ctorFor(fn, fn.text, expected, early ? early->type : Type());
    } else {
      c = ctorFor(fn, fn.text, expected, std::nullopt);
    }
    if (!c)
      return std::nullopt;
    // `Ok ()` is `Ok` when the payload type is unit.
    if (!c->payload) {
      if (arg.kind == NodeKind::Unit)
        return genCtor(n, *c, std::nullopt);
      // `Ok (f x)` in a generic's instance where what `f x` gives is unit.
      if (types_.standsForUnit()) {
        R v = early ? early : genExpr(arg, Type());
        if (!v)
          return v;
        if (isUnit(v->type))
          return genCtor(n, *c, std::nullopt);
      }
      return fail(n, cat("'", fn.text, "' takes no payload"));
    }
    R v = early ? early : genExpr(arg, c->payload);
    if (!v)
      return v;
    R cv = coerce(*v, c->payload, arg);
    if (!cv)
      return cv;
    return genCtor(n, *c, *cv);
  }
  if (fn.flags == "prelude" && (fn.text == "#is" || fn.text == "#payload"))
    return genMatchBuiltin(n);
  if (fn.flags == "prelude" && fn.text == "#status" && argc == 1)
    return genMainStatus(n);
  if (fn.flags == "prelude" && fn.text == "#overflow" && argc == 2)
    return genModeExpr(n, expected);
  if (fn.flags == "prelude" && fn.text == "#ordered" && argc == 1)
    return genOrderedExpr(n, expected);
  if (fn.flags == "prelude" && fn.text == "#moved" && argc == 1)
    return genMovedExpr(n);
  if (!local && isAtomicBuiltin(fn.text))
    return genAtomic(n, fn.text, expected,
                     statedNode_ == &n ? statedMode_ : std::nullopt);
  if (!local) {
    if (fn.text == "abort") {
      if (argc != 1 || n.kids[1]->kind != NodeKind::Unit)
        return fail(n, "'abort' takes '()'");
      return genAbort(n, expected);
    }
    if (fn.text == syntax::kNamesAt || fn.text == syntax::kNamesPut ||
        fn.text == syntax::kNamesFill || fn.text == syntax::kNamesFresh)
      return genNames(n, expected);
    if (fn.text == "bnot") {
      if (argc != 1)
        return fail(n, "'bnot' takes one argument");
      return genBNot(n, *n.kids[1], expected);
    }
    if (fn.text == "clz" || fn.text == "ctz" || fn.text == "popcount" ||
        fn.text == "bswap" || fn.text == "rotl" || fn.text == "rotr")
      return genBitBuiltin(n, fn.text);
    if (const char *op = builtinOperator(fn.text)) {
      if (argc != 2)
        return fail(n, cat("'", fn.text, "' takes two arguments"));
      return genBinary(n, op, *n.kids[1], *n.kids[2], expected);
    }
    if (fn.text == "int" || fn.text == "real") {
      if (argc != 1)
        return fail(n, cat("'", fn.text, "' takes one argument"));
      return genExactConversion(n, fn.text, *n.kids[1]);
    }
    // Conversions to and from floats (M11), a type applied to a value
    // as ADR 0064 writes conversions.
    if (fn.text == "f32" || fn.text == "f64") {
      if (argc != 1)
        return fail(n, cat("'", fn.text, "' takes one argument"));
      return genToFloat(n, fn.text, *n.kids[1]);
    }
    if (mlir::isa_and_nonnull<IntType>(types_.builtin(fn.text))) {
      if (argc != 1)
        return fail(n, cat("'", fn.text, "' takes one argument"));
      return genFromFloat(n, fn.text, *n.kids[1]);
    }
    if ((fn.text == "finite" || fn.text == "to_real") &&
        overloadSet(fn.text).empty()) {
      if (argc != 1)
        return fail(n, cat("'", fn.text, "' takes one argument"));
      return fn.text == "finite" ? genFinite(n, *n.kids[1])
                                 : genToReal(n, *n.kids[1]);
    }
    if (fn.text == "to_bits" || fn.text == "from_bits") {
      if (argc != 1)
        return fail(n, cat("'", fn.text, "' takes one argument"));
      return genFloatBits(n, fn.text, *n.kids[1], expected);
    }
    if (!options_.checked.empty() && fn.text == "pia_test_holds" && argc == 1) {
      R p = genPredicate(*n.kids[1]);
      if (!p)
        return p;
      return TV{create<contract::HoldsOp>(loc(n), b_.getI1Type(), p->value)
                    .getResult(),
                boolType()};
    }
    // What a walk asks of a value of a theory's sort (ADR 0101, section
    // 5): p in the module that is proved, over the value a spec-only field
    // holds, and q in the one that is run, over the reference model's.
    if (!options_.checked.empty() && fn.text == "pia_test_as" && argc == 2)
      return genExpr(*n.kids[options_.runsModels ? 2 : 1], expected);
    // A row written out: its array literals may stand for slices, since
    // nothing it makes leaves the harness's function.
    if (!options_.checked.empty() && fn.text == "pia_test_value" && argc == 1) {
      llvm::SaveAndRestore<bool> row(rowValue_, true);
      return genExpr(*n.kids[1], expected);
    }
    if (!options_.checked.empty() && fn.text == "pia_test_show" && argc == 2 &&
        n.kids[1]->kind == NodeKind::Name) {
      R v = genExpr(*n.kids[2], Type());
      if (!v)
        return v;
      llvm::SmallVector<mlir::NamedAttribute> variants;
      std::set<std::string> seen;
      shownVariants(v->value.getType(), seen, variants);
      create<contract::ShowOp>(
          loc(n), v->value, n.kids[1]->text, v->value.getType(),
          variants.empty() ? mlir::DictionaryAttr()
                           : b_.getDictionaryAttr(variants));
      return unit();
    }
    if (fn.text == "size_of" && overloadSet("size_of").empty()) {
      if (argc != 1)
        return fail(n, "'size_of' takes one argument, a type");
      return genSizeOf(n, expected);
    }
    if (fn.text == "cast" && overloadSet("cast").empty()) {
      if (argc != 1)
        return fail(n, "'cast' takes one argument, the bytes, as in 'let "
                       "w : [u32] = cast b'");
      return genCast(n, expected);
    }
    if ((fn.text == "writable" || fn.text == "readable") && !lookup(fn.text) &&
        overloadSet(fn.text).empty())
      return genWritable(n, fn.text == "readable");
    if (fn.text == "len") {
      if (argc != 1)
        return fail(n, "'len' takes one argument");
      R buf = genExpr(*n.kids[1], Type());
      if (!buf)
        return buf;
      unconsume(*n.kids[1]);
      if (!mlir::isa<ArrayType, SliceType>(buf->type))
        return fail(*n.kids[1], cat("'len' needs an array or slice, found ",
                                    typeName(buf->type)));
      Value i = create<LenOp>(l, b_.getIndexType(), buf->value);
      Type usize = types_.usize();
      return TV{create<FromIndexOp>(l, usize, i), usize};
    }
    // `depth t` and `size t` of a recursive value (ADR 0047, section
    // 3): spec-only `int`s, for `decreases` and other contracts.
    if (fn.text == "depth" || fn.text == "size") {
      if (argc != 1)
        return fail(n, cat("'", fn.text, "' takes one argument"));
      R v = genExpr(*n.kids[1], Type());
      if (!v)
        return v;
      unconsume(*n.kids[1]);
      auto rec = mlir::dyn_cast<RecType>(v->type);
      if (!rec)
        return fail(*n.kids[1], cat("'", fn.text,
                                    "' needs a value of a "
                                    "recursive type, found ",
                                    typeName(v->type)));
      if (!contract_ && !ghost_)
        return fail(n, cat("'", fn.text,
                           "' is spec-only: use it in "
                           "contracts, such as 'decreases ",
                           fn.text, " t'"));
      Type t = UnboundedIntType::get(&ctx_);
      return TV{create<RecMeasureOp>(l, t, b_.getStringAttr(fn.text), v->value),
                t};
    }
    if (fn.text == "cost of") {
      if (costCounter_.empty())
        return fail(n, "'cost of g' names g's bound on the counter of the "
                       "cost clause it is in, so it goes in a 'costs' "
                       "clause (ADR 0128)");
      const Node &target = *n.kids[1];
      if (target.kind != NodeKind::Apply)
        return fail(n, "'cost of' takes a call, as in 'cost of g x'");
      const Node *savedTarget = std::exchange(costOfTarget_, &target);
      bool savedMade = std::exchange(costOfMade_, false);
      R v = genExpr(target, Type());
      bool made = costOfMade_;
      costOfTarget_ = savedTarget;
      costOfMade_ = savedMade;
      if (!v)
        return v;
      if (!made)
        return fail(n, "'cost of' takes a call of a named function, as in "
                       "'cost of g x'");
      return v;
    }
    // `frame f`, in a stack bound or in a lemma about one (ADR 0119).
    if (fn.text == "frame" && argc == 1 && (contract_ || ghost_))
      return genFrame(n);
    // `stack f`, in code: the stack a call of it uses.
    if (fn.text == "stack" && (argc == 1 || argc == 2) && !contract_ &&
        !ghost_ && !lookup("stack") && overloadSet("stack").empty())
      return genStackOf(n);
    if (fn.text == "old") {
      // A lemma's arguments are spec too: `occurrences_swapped (old xs)
      // xs i j` relates the state on entry to this one.
      if (!contract_ && !ghost_)
        return fail(n, "'old' is only allowed in contracts and in a "
                       "lemma's arguments");
      if (argc != 1)
        return fail(n, "'old' takes one argument");
      // `old` reads the parameters as they were on entry. A buffer is
      // the same value throughout; the verifier reads its entry memory.
      std::vector<std::pair<BindingPtr, Value>> saved;
      for (auto &scope : scopes_)
        for (auto &[name, b] : scope)
          if (b->isParam && b->entry && b->value != b->entry &&
              !mlir::isa<ArrayType, SliceType>(b->type)) {
            saved.emplace_back(b, b->value);
            b->value = b->entry;
          }
      // A callee's amortised bound at a call (boundAt): its parameters'
      // entry values are the call's operands already, and what it reads
      // of a buffer is read before the call, so the value is the state
      // the call began in. `old` there would read the caller's own entry
      // state instead, which a buffer argument makes differ.
      bool atCall = calleeBound_ && boundCall_ && within(*calleeBound_, &n);
      std::optional<mlir::OpBuilder::InsertionGuard> guard;
      mlir::Operation *first = nullptr;
      if (atCall) {
        guard.emplace(b_);
        first = boundCall_->getPrevNode();
        b_.setInsertionPoint(boundCall_);
      }
      R v;
      {
        llvm::SaveAndRestore<bool> old(inOld_, true);
        v = genExpr(*n.kids[1], Type());
      }
      for (auto &[b, value] : saved)
        b->value = value;
      if (!v)
        return v;
      if (atCall && holdsBuffer(v->type))
        return fail(n, "this cost bound names a parameter's final value, "
                       "so a caller reads it after the call, when a "
                       "buffer holds its new elements; read what the "
                       "bound needs of the buffer inside 'old', as in "
                       "'old (len xs)'");
      if (atCall) {
        if (!madeBeforeCall(first, boundCall_))
          return fail(n, "this 'old' in a callee's cost bound reads a "
                         "value the bound makes outside it; the caller "
                         "reads 'old' before the call, so name only the "
                         "parameters inside 'old'");
        return v;
      }
      // Read before the call whole, the bound's `old` is its value.
      if (calleeBound_ && within(*calleeBound_, &n))
        return v;
      return TV{create<contract::OldOp>(l, v->type, v->value), v->type};
    }
    // `spent iterations`: what the function has spent so far on a
    // counter its cost clause bounds (ADR 0062).
    if (fn.text == "spent" && argc == 1 && n.kids[1]->kind == NodeKind::Name &&
        isCounter(n.kids[1]->text)) {
      const std::string &c = n.kids[1]->text;
      if (isStackCounter(c))
        return fail(n, "the stack is given back at each return, so a stack "
                       "bound is on the deepest point and there is no "
                       "'spent stack' (ADR 0119)");
      if (!spentOk_)
        return fail(n, cat("'spent ", c,
                           "' can be used only in loop "
                           "invariants, 'assert's and lemma calls"));
      for (const Counter &k : costs_)
        if (k.name == c)
          return TV{k.spent->value, k.spent->type};
      return fail(n, cat("'spent ", c, "' needs a cost clause on ", c,
                         ", as in 'costs ", c, " <= ...'"));
    }
  }
  // `greeting ()`, of the constant `let greeting () = "Hello"`.
  if (!local && !targs && argc == 1 && n.kids[1]->kind == NodeKind::Unit &&
      (texts_.contains(fn.text) || consts_.contains(fn.text)))
    return genExpr(fn, expected);
  if (!local && !targs && fn.flags.empty())
    if (std::string q = containerCallee(n); !q.empty())
      return genQualifiedCall(n, q, expected);
  if (RecordType rt = firstRecord(n);
      rt && !local && fn.text.find('.') == std::string::npos)
    if (std::string from = moduleOf(rt); !from.empty())
      return fail(fn, cat("'", fn.text, "' is not a function, and ", from,
                          ", which defines the type of its first "
                          "argument, does not export one"));
  // What a first program meets (#2238).
  if (fn.text == "print")
    return fail(fn, "'print' is not a function here; it is in the library: "
                    "'import Pia.Io.Console.Console { print }'");
  return fail(fn, cat("'", fn.text, "' is not a function"));
}

// Lists in `pia.apart` each buffer parameter of `fn` that every call
// proves apart from the buffers the callee may write
// (checkDisjointArguments), so codegen may say `noalias`. Only where every
// call goes through that check and nothing else reaches the buffers during
// the call: no parameter is a function or a box, which could write a
// buffer, no record holds two buffers, which could be two views of one,
// the function is never called through a reference, and its signature
// relates no two parameters. A record's index is its own;
// ScalarizeRecords moves the list to its leaves.
void Gen::markApart(mlir::func::FuncOp fn, const sema::FuncSig &sig) {
  if (references_.count(sig.name) || fn.getNumArguments() != sig.params.size())
    return;
  // Codegen erases spec parameters, which would move the indices. A
  // range parameter makes a collective, whose gathered buffers every
  // iteration shares.
  for (const sema::Param &p : sig.params)
    if (p.spec || p.type == types_.rangeType())
      return;
  // A record's buffer must be one the overlap check looks at.
  for (const sema::Param &p : sig.params)
    if (!p.type ||
        (!mlir::isa<ArrayType, SliceType>(p.type) && !isScalar(p.type) &&
         (buffersOfPlainRecord(p.type) > 1 ||
          (buffersOfPlainRecord(p.type) == 1 && !holdsBuffer(p.type)))))
      return;
  // The number of parameters first, so that codegen can tell the
  // indices still mean what they meant here.
  llvm::SmallVector<int64_t> marked{int64_t(sig.params.size())};
  for (size_t i = 0; i < sig.params.size(); ++i) {
    // A buffer of scalars: one of slices holds addresses of storage
    // that its own `noalias` would not cover (ADR 0048). Or a record
    // holding one, which the overlap check sees as one buffer.
    Type t = sig.params[i].type, e = elementType(t);
    bool buffer = mlir::isa<SliceType, ArrayType>(t) && e && isScalar(e);
    if (!buffer && buffersOfPlainRecord(t) != 1)
      continue;
    bool alone = true;
    for (size_t j = 0; j < sig.params.size(); ++j)
      alone &= j == i || !(lent(sig.params[i], sig.params[j]) ||
                           shareRegion(sig.params[i], sig.params[j]));
    if (alone)
      marked.push_back(int64_t(i));
  }
  if (marked.size() > 1) {
    fn->setAttr("pia.apart", b_.getDenseI64ArrayAttr(marked));
    // The name the overlap goals at its calls give it (pia.apart_of).
    fn->setAttr("pia.apart_name", b_.getStringAttr(sig.name));
  }
}

// How many buffers a record of scalars and slices of scalars holds, or
// 2 for anything else: a spec field, which codegen erases, would move
// the indices of the leaves after it, and an array field or a buffer of
// records lowers to buffers the overlap check does not tell apart.
unsigned Gen::buffersOfPlainRecord(Type t) {
  auto r = mlir::dyn_cast<RecordType>(t);
  if (!r)
    return 2;
  unsigned n = 0;
  for (auto [i, f] : llvm::enumerate(r.getFieldTypes())) {
    if (r.isSpecField(i))
      return 2;
    if (isScalar(f))
      continue;
    if (mlir::isa<RecordType>(f))
      n += buffersOfPlainRecord(f);
    else if (Type e = elementType(f);
             mlir::isa<SliceType>(f) && e && isScalar(e))
      ++n;
    else
      return 2;
  }
  return std::min(n, 2u);
}

// Whether a value of type `t` is, or holds, a buffer that a call
// passes by reference.
// A spec field is not one: codegen erases it, so a ghost `[u16]` in a
// record holds no storage a call could write (#1238).
bool Gen::holdsBuffer(Type t) {
  return t && (mlir::isa<ArrayType, SliceType>(t) ||
               (!onlyReferences(t) && mayBorrow(t, 0, /*inCode=*/true)));
}

// Whether all that a `t` can borrow is code: function references share no
// storage that a call could write.
bool Gen::onlyReferences(Type t, unsigned depth) {
  if (mlir::isa<mlir::FunctionType>(t))
    return true;
  auto rt = mlir::dyn_cast<RecordType>(t);
  return rt && depth <= 8 && rt.getLentFields().empty() &&
         !holdsRegionField(rt) && llvm::all_of(rt.getFieldTypes(), [&](Type f) {
           return copied(f) || onlyReferences(f, depth + 1);
         });
}

// The local or parameter an argument names, through fields and
// indexing; null for anything else.
BindingPtr Gen::rootOf(const Node &a) {
  const Node *r = &a;
  while ((r->kind == NodeKind::Field || r->kind == NodeKind::Index) &&
         !r->kids.empty())
    r = r->kids[0].get();
  if (r->kind == NodeKind::Name && r->flags.empty())
    return lookup(r->text);
  return nullptr;
}

// The locals and parameters whose storage a value holds without
// borrowing it: the name it reads, and what that local holds, or what
// a record it builds holds (#677).
std::vector<BindingPtr> Gen::heldBy(const Node &a) {
  if (auto it = held_.find(&a); it != held_.end())
    return it->second;
  std::vector<BindingPtr> out;
  // A field of a record a match took apart holds storage of its own.
  if (a.kind == NodeKind::Field && a.kids[0]->kind == NodeKind::Name &&
      a.kids[0]->flags.empty())
    if (BindingPtr b = lookup(a.kids[0]->text); b && b->taken)
      return out;
  if (BindingPtr b = rootOf(a)) {
    addLenders(out, {b});
    addLenders(out, b->holds);
  }
  return out;
}

// The locals and parameters an argument's storage may belong to: its
// root name, through fields and indexing, what any part of it borrows
// from, and what it holds. Empty for a fresh value.
std::vector<BindingPtr> Gen::storageOf(const Node &a) {
  std::vector<BindingPtr> out = lendersOf(a);
  addLenders(out, heldBy(a));
  const Node *r = &a;
  while ((r->kind == NodeKind::Field || r->kind == NodeKind::Index) &&
         !r->kids.empty()) {
    r = r->kids[0].get();
    addLenders(out, lendersOf(*r));
  }
  if (r->kind == NodeKind::Name && r->flags.empty())
    if (BindingPtr b = lookup(r->text)) {
      addLenders(out, {b});
      addLenders(out, b->lenders);
    }
  return out;
}

// The buffer a buffer value is a view of, through any number of
// slices; null for a value that is not a buffer.
Value Gen::bufferOf(Value v) {
  if (!mlir::isa<ArrayType, SliceType>(v.getType()))
    return {};
  while (auto s = v.getDefiningOp<SliceOp>())
    v = s.getBuffer();
  return v;
}

// The slice a `cast` view was made from (genCast marks it `pia.within`:
// it covers its source's bytes and no others); null for any other value.
Value Gen::castSource(Value v) {
  auto view = v ? v.getDefiningOp<ViewOp>() : ViewOp();
  if (!view || !view->hasAttr("pia.within"))
    return {};
  auto from = view.getAddress().getDefiningOp<FromIndexOp>();
  auto at = from ? from.getInput().getDefiningOp<AddressOp>() : AddressOp();
  return at ? at.getSlice() : Value();
}

// The buffer whose storage a buffer value lies in, through slices and
// casts. Only the overlap checks use it: a cast view holds elements of
// another type, so a write through it is not a write of its source's
// elements as such (forgetBuffers looks at bufferOf).
Value Gen::storageBuffer(Value v) {
  Value b = bufferOf(v);
  while (b)
    if (Value src = castSource(b))
      b = bufferOf(src);
    else
      break;
  return b;
}

// The cast view that two buffer values both lie in, or null: the first
// one found from `a`, through slices and casts. Their spans are then
// counted in its elements, whatever its own source holds (#1908).
Value Gen::commonView(Value a, Value b) {
  for (Value x = bufferOf(a); castSource(x); x = bufferOf(castSource(x)))
    for (Value y = bufferOf(b); y; y = bufferOf(castSource(y))) {
      if (x == y)
        return x;
      if (!castSource(y))
        break;
    }
  return {};
}

// How many elements of `from` make one of `to`, or, with `true`, how many
// of `to` one of `from` makes; 0 when a size is not known, as a stand-in's
// is not. genCast lets neither size be anything but a multiple of the
// other.
std::pair<uint64_t, bool> Gen::castRatio(Type from, Type to) {
  if (checking_ &&
      llvm::any_of(std::initializer_list<Type>{from, to}, [&](Type t) {
        return standIns_.contains(t) || mentionsStandIn(t);
      }))
    return {0, false};
  uint64_t f = elementBytes(from), t = elementBytes(to);
  if (f == 0 || t == 0)
    return {0, false};
  if (t % f == 0)
    return {t / f, false};
  if (f % t == 0)
    return {f / t, true};
  return {0, false};
}

// The span of `base`, a view `v` lies in, that a buffer value covers, or
// of storageBuffer when `base` is null. A cast view covers its source's
// span. A slice of one covers no more, and is given the whole view's
// span, unless `scaled` is there: then its bounds are counted in the
// source's elements, and `scaled` is set.
Gen::Span Gen::spanOf(Location l, Value v, Value base, bool *scaled) {
  auto usize = [&](Value i) {
    return create<FromIndexOp>(l, types_.usize(), i).getResult();
  };
  if (Value src = v == base ? Value() : castSource(v))
    return spanOf(l, src, base, scaled);
  auto s = v == base ? SliceOp() : v.getDefiningOp<SliceOp>();
  if (!s) {
    Value len = create<LenOp>(l, b_.getIndexType(), v);
    Value zero = create<mlir::arith::ConstantIndexOp>(l, 0);
    return Span{v, usize(zero), usize(len)};
  }
  // The slice's bounds goals make these sums and products exact.
  auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
  auto plus = [&](Value a, Value b) {
    return exactWrap(create<AddOp>(l, types_.usize(), a, b, wrap));
  };
  Value view = bufferOf(s.getBuffer());
  if (Value src = view == base ? Value() : castSource(view)) {
    auto [k, down] = scaled ? castRatio(elementType(src.getType()),
                                        elementType(view.getType()))
                            : std::pair<uint64_t, bool>{0, false};
    if (k == 0)
      return spanOf(l, src, base, scaled);
    *scaled = true;
    Span in = spanOf(l, v, view, scaled);
    Span outer = spanOf(l, src, base, scaled);
    auto [lo, hi] = std::pair(in.lo, in.hi);
    if (k > 1) {
      Value by = counterConst(l, k);
      // An element of the source that the slice holds a part of counts.
      if (down) {
        hi = plus(hi, counterConst(l, k - 1));
        lo = exactWrap(create<DivOp>(l, types_.usize(), lo, by, wrap));
        hi = exactWrap(create<DivOp>(l, types_.usize(), hi, by, wrap));
      } else {
        lo = exactWrap(create<MulOp>(l, types_.usize(), lo, by, wrap));
        hi = exactWrap(create<MulOp>(l, types_.usize(), hi, by, wrap));
      }
    }
    return Span{outer.buffer, plus(outer.lo, lo), plus(outer.lo, hi)};
  }
  Span outer = spanOf(l, s.getBuffer(), base, scaled);
  Value lo = plus(outer.lo, usize(s.getLo()));
  Value hi = plus(outer.lo, usize(s.getHi()));
  return Span{outer.buffer, lo, hi};
}

// Whether two buffer values are one: the same value, or the same field
// of one record, as two reads of `a.mem` are.
bool Gen::sameStorage(Value a, Value b) {
  if (a == b)
    return true;
  auto fa = a.getDefiningOp<FieldOp>(), fb = b.getDefiningOp<FieldOp>();
  return fa && fb && fa.getField() == fb.getField() &&
         sameStorage(fa->getOperand(0), fb->getOperand(0));
}

Gen::StorageKey Gen::storageKey(Value v) {
  if (auto s = v.getDefiningOp<SliceOp>())
    return storageKey(s.getBuffer());
  auto f = v.getDefiningOp<FieldOp>();
  if (!f)
    return {v, {}};
  StorageKey base = storageKey(f->getOperand(0));
  if (base.second.empty())
    if (auto rec = base.first.getDefiningOp<RecordOp>()) {
      auto rt = mlir::cast<RecordType>(rec.getType());
      if (std::optional<unsigned> i = rt.fieldIndex(f.getField()))
        return storageKey(rec->getOperand(*i));
    }
  base.second.push_back(f.getField());
  return base;
}

// Every place the storage of a buffer, or of a record of buffers, may
// be: its storageKey, also through casts, with one for each branch of an
// `if` on the way. `path` is the fields read from `v`, outermost first.
// Says whether there was an `if`.
bool Gen::storageKeys(Value v, std::vector<llvm::StringRef> path,
                      std::vector<StorageKey> &out) {
  for (;;) {
    if (auto s = v.getDefiningOp<SliceOp>()) {
      v = s.getBuffer();
    } else if (Value from = castSource(v)) {
      v = from;
    } else if (auto f = v.getDefiningOp<FieldOp>()) {
      path.insert(path.begin(), f.getField());
      v = f->getOperand(0);
    } else if (auto rec = v.getDefiningOp<RecordOp>(); rec && !path.empty()) {
      std::optional<unsigned> i =
          mlir::cast<RecordType>(rec.getType()).fieldIndex(path.front());
      if (!i)
        break;
      path.erase(path.begin());
      v = rec->getOperand(*i);
    } else if (auto branch = v.getDefiningOp<mlir::scf::IfOp>()) {
      unsigned i = mlir::cast<mlir::OpResult>(v).getResultNumber();
      storageKeys(branch.thenYield().getOperand(i), path, out);
      storageKeys(branch.elseYield().getOperand(i), path, out);
      return true;
    } else {
      break;
    }
  }
  out.emplace_back(v, std::move(path));
  return false;
}

// Whether an `if` chose one of two buffers and may have chosen the other:
// `if c then a else b` beside `a` (#1798).
bool Gen::mayBeChosen(Value a, Value b) {
  std::vector<StorageKey> as, bs;
  bool chosen = storageKeys(a, {}, as);
  chosen |= storageKeys(b, {}, bs);
  return chosen && llvm::any_of(as, [&](const StorageKey &x) {
           return llvm::any_of(bs, [&](const StorageKey &y) {
             size_t n = std::min(x.second.size(), y.second.size());
             return x.first == y.first &&
                    std::equal(x.second.begin(), x.second.begin() + n,
                               y.second.begin());
           });
         });
}

// A field read through records rebuilt from their fields, as `p.r <- v`
// rebuilds `p`: the value the field was built from, or the read itself.
Value Gen::fieldSource(Value v) {
  while (auto f = v.getDefiningOp<FieldOp>()) {
    auto rec = f->getOperand(0).getDefiningOp<RecordOp>();
    if (!rec)
      break;
    auto rt = mlir::cast<RecordType>(rec.getType());
    std::optional<unsigned> i = rt.fieldIndex(f.getField());
    if (!i)
      break;
    v = rec->getOperand(*i);
  }
  return v;
}

// Whether the field at `p` of `x` is the value at `q` of `y`, seen through
// records taken apart and built again: `g.a` stays what it was when only
// `g.b` is written (withField).
bool Gen::sameField(Value x, std::vector<std::string> p, Value y,
                    std::vector<std::string> q) {
  // `v` and the path `p` into it, with the path's outermost field last.
  auto settle = [](Value &v, std::vector<std::string> &p) {
    std::reverse(p.begin(), p.end());
    while (true) {
      if (auto f = v.getDefiningOp<FieldOp>()) {
        p.push_back(f.getField().str());
        v = f->getOperand(0);
        continue;
      }
      auto rec = v.getDefiningOp<RecordOp>();
      if (!rec || p.empty())
        return;
      std::optional<unsigned> i =
          mlir::cast<RecordType>(rec.getType()).fieldIndex(p.back());
      if (!i)
        return;
      p.pop_back();
      v = rec->getOperand(*i);
    }
  };
  settle(x, p);
  settle(y, q);
  return x == y && p == q;
}

// Keep the value a call's argument `a` was read from, if it names a local
// or a field of one: a write by another argument after it shows as a
// change (#1753).
void Gen::notePlaceRead(const Node &a) {
  const Node *root = &a;
  while (root->kind == NodeKind::Field && !root->kids.empty())
    root = root->kids[0].get();
  BindingPtr b = root->kind == NodeKind::Name && root->flags.empty()
                     ? lookup(root->text)
                     : nullptr;
  if (b && b->isMutable)
    placeRead_[&a] = b->value;
  else
    placeRead_.erase(&a);
}

// `g.a.b`, as the source names a field of a local.
std::string Gen::placeName(const BindingPtr &b,
                           const std::vector<std::string> &path) {
  std::string out = b->name;
  for (const std::string &f : path)
    out.append(".").append(f);
  return out;
}

// Whether two buffers are different borrowed buffer fields of one
// record. Those are apart: a record literal, and an assignment to one of
// its fields, prove each borrowed buffer it holds apart from the others
// (checkApartFields), so a hash table may pass its keys, values and tags
// to one kernel.
bool Gen::distinctFields(Value a, Value b) {
  auto fa = a.getDefiningOp<FieldOp>();
  auto fb = b.getDefiningOp<FieldOp>();
  return fa && fb && fa.getField() != fb.getField() &&
         mlir::isa<SliceType>(fa.getType()) &&
         mlir::isa<SliceType>(fb.getType()) &&
         sameStorage(fieldSource(fa->getOperand(0)),
                     fieldSource(fb->getOperand(0)));
}

// Whether two buffers are different fixed array fields of one record, or
// of the records it holds, as `s.key` and `s.id` or `m.a.key` and `m.id`
// are. A record holds its arrays inline, each its own (ownArrays), so
// the two are apart (#1758). What a loan field reads is not the record's.
bool Gen::distinctArrays(Value a, Value b) {
  if (!mlir::isa<ArrayType>(a.getType()) || !mlir::isa<ArrayType>(b.getType()))
    return false;
  auto path = [](Value v, std::vector<llvm::StringRef> &out) -> Value {
    while (auto f = v.getDefiningOp<FieldOp>()) {
      Value rec = f->getOperand(0);
      auto rt = mlir::dyn_cast<RecordType>(rec.getType());
      std::optional<unsigned> i =
          rt ? rt.fieldIndex(f.getField()) : std::nullopt;
      if (!i || rt.isLentField(*i))
        return Value();
      out.push_back(f.getField());
      v = rec;
    }
    std::reverse(out.begin(), out.end());
    return v;
  };
  std::vector<llvm::StringRef> pa, pb;
  Value ra = path(a, pa), rb = path(b, pb);
  return ra && ra == rb && pa != pb;
}

// Whether two buffers, or records holding buffers, are read through
// paths of fields from one value that part at fields owning their
// slices, as `m.kp.seps.slot` and `m.up.kids.slot` part at `kp` and
// `up`, or `m.t.keys.slot` and the slab `m.t.sb.sp` at `keys` and `sb`.
// Each owner holds its slices alone, as a lease does its block, so the
// two are apart.
bool Gen::apartOwned(Value a, Value b) {
  auto path = [](Value v, std::vector<FieldOp> &out) {
    while (auto f = v.getDefiningOp<FieldOp>()) {
      out.push_back(f);
      v = f->getOperand(0);
    }
    std::reverse(out.begin(), out.end());
    return v;
  };
  std::vector<FieldOp> pa, pb;
  if (path(a, pa) != path(b, pb))
    return false;
  for (size_t i = 0; i < pa.size() && i < pb.size(); ++i) {
    if (pa[i].getField() == pb[i].getField())
      continue;
    return ownsSlicesWithin(pa[i].getType()) &&
           ownsSlicesWithin(pb[i].getType());
  }
  return false;
}

// A record's borrowed buffer fields must share no storage, so that a
// call may pass two of them, one to be written (distinctFields): each
// pair of `fields` (the field's name, the node of its value, and the
// value), when one is new. Two lent by one region are apart, as two
// arguments are (checkDisjointArguments); two views of one buffer, or a
// buffer and a field of the record, are an error.
bool Gen::checkApartFields(
    const RecordType &rt,
    const std::vector<std::tuple<std::string, const Node *, Value>> &fields,
    size_t firstNew) {
  for (size_t i = 0; i < fields.size(); ++i)
    for (size_t j = std::max(i + 1, firstNew); j < fields.size(); ++j) {
      auto &[ni, ai, vi] = fields[i];
      auto &[nj, aj, vj] = fields[j];
      if (!mlir::isa<SliceType>(vi.getType()) ||
          !mlir::isa<SliceType>(vj.getType()))
        continue;
      Value bx = bufferOf(vi), by = bufferOf(vj);
      if (bx && by && distinctArrays(bx, by))
        continue;
      Value sx = storageBuffer(vi), sy = storageBuffer(vj);
      // Two views of one buffer, as a heap carved from one mapping holds
      // (#1018): apart when their spans do not overlap. One buffer
      // given whole to both stays an error.
      bool whole = sx && sy && sameStorage(fieldSource(vi), fieldSource(sx)) &&
                   sameStorage(fieldSource(vj), fieldSource(sy));
      if (!whole && sx && sy && sameStorage(fieldSource(sx), fieldSource(sy)) &&
          !(bx && by && distinctFields(bx, by))) {
        const Node *at = aj ? aj : ai;
        Location l = at ? loc(*at) : vj.getLoc();
        apartGoal(l, vi, vj,
                  cat("the fields '", ni, "' and '", nj, "' of ", typeName(rt),
                      " do not overlap"),
                  "");
        continue;
      }
      bool shared = bx && by && sameStorage(fieldSource(bx), fieldSource(by)) &&
                    !distinctFields(bx, by);
      shared |= mayBeChosen(vi, vj);
      if (!shared && ai && aj) {
        std::vector<BindingPtr> a = storageOf(*ai), b = storageOf(*aj);
        shared = llvm::any_of(a, [&](const BindingPtr &x) {
          return !x->region && llvm::is_contained(b, x);
        });
      }
      if (shared) {
        fail(aj ? *aj : *ai,
             cat("the fields '", ni, "' and '", nj, "' of ", typeName(rt),
                 " may share storage: a record's borrowed buffers must be "
                 "apart, so that a call may write one while it reads "
                 "another"));
        return false;
      }
    }
  return true;
}

// Whether two parameters' types name a region in common (ADR 0042). That
// is an allocator in common: an allocator and what it lent share
// storage, which the callee's types allow for, but two buffers it lent
// are apart, and two views of one buffer still need the goal (#677).
bool Gen::shareRegion(const sema::Param &p, const sema::Param &q) {
  return llvm::any_of(p.regions, [&](const std::string &r) {
    return llvm::is_contained(q.regions, r);
  });
}

std::vector<Gen::Passed> Gen::passedBy(const sema::FuncSig &sig,
                                       const std::vector<const Node *> &args,
                                       llvm::ArrayRef<Value> operands,
                                       llvm::ArrayRef<BorrowedWrite> lambdas) {
  std::vector<Passed> out;
  for (size_t i = 0; i < args.size(); ++i) {
    const sema::Param &p = sig.params[i];
    auto w = llvm::find_if(lambdas,
                           [&](const BorrowedWrite &w) { return w.arg == i; });
    if (w == lambdas.end()) {
      out.push_back(
          {i, &p, args[i], operands[i], p.type, mayWriteThrough(p), ""});
      continue;
    }
    auto rt = mlir::cast<RecordType>(w->closureType);
    auto made = w->closure.getDefiningOp<RecordOp>();
    for (const NodePtr &f : w->literal->kids)
      if (std::optional<unsigned> k = rt.fieldIndex(f->text))
        out.push_back(
            {i, &p, f->kids[0].get(),
             made ? made->getOperand(*k)
                  : create<FieldOp>(loc(*f), rt.getFieldTypes()[*k], w->closure,
                                    f->text)
                        .getResult(),
             rt.getFieldTypes()[*k],
             llvm::any_of(w->refs,
                          [&](const auto &r) { return r.first == f->text; }),
             f->text});
  }
  return out;
}

// `the arguments for 'xs' and 'ys' of 'poke'`, or, for a lambda's
// capture, which variable it is.
std::string Gen::argumentsFor(const Passed &x, const Passed &y,
                              const sema::FuncSig &sig) {
  if (x.capture.empty() && y.capture.empty())
    return cat("the arguments for '", x.param->name, "' and '", y.param->name,
               "' of '", sig.name, "'");
  const Passed &held = x.capture.empty() ? y : x;
  const Passed &given = x.capture.empty() ? x : y;
  return cat("the argument for '", given.param->name, "' of '", sig.name,
             "' and '", held.capture, "', which the lambda for '",
             held.param->name, "' captures,");
}

// `'xs' may be written`, or, for a lambda's capture, that it writes it.
std::string Gen::mayBeWritten(const Passed &x) {
  if (x.capture.empty())
    return cat("'", x.param->name, "' may be written");
  return cat("the lambda writes '", x.capture, "'");
}

// The callee is proved with each parameter its own buffer, and code
// passes buffers by reference, so an argument it may write must share
// no storage with any other buffer argument: otherwise a write through
// one changes what the other reads, and the proof says nothing about
// the result. Arguments whose storage belongs to different locals and
// parameters are apart; two views of one buffer get a goal that they
// overlap in no element. This is also what lets codegen tell LLVM that
// the parameters do not alias.
bool Gen::checkDisjointArguments(const Node &n, const sema::FuncSig &sig,
                                 const std::vector<const Node *> &args,
                                 llvm::ArrayRef<Value> operands,
                                 llvm::ArrayRef<BorrowedWrite> lambdas,
                                 llvm::ArrayRef<Lent> lents) {
  if (args.size() != sig.params.size() || operands.size() != args.size())
    return true;
  std::vector<Passed> passed = passedBy(sig, args, operands, lambdas);
  // A callee may move out of the slots of an array it may write (#1986).
  for (const Passed &p : passed)
    if (p.written)
      slotTaken(*p.node, *p.node, true);
  if (!contract_ && !ghost_ && !checkViewsApart(sig, args, passed))
    return false;
  for (const Lent &x : lents)
    passed.push_back({x.param, &sig.params[x.param], args[x.param], x.part,
                      x.part.getType(), true, "", x.lenders});
  std::vector<std::optional<std::vector<BindingPtr>>> storage(passed.size());
  auto storageAt = [&](size_t i) -> const std::vector<BindingPtr> & {
    if (!storage[i])
      storage[i] =
          passed[i].lenders ? *passed[i].lenders : storageOf(*passed[i].node);
    return *storage[i];
  };
  for (size_t i = 0; i < passed.size(); ++i) {
    const Passed &x = passed[i];
    const sema::Param &p = *x.param;
    if (!x.written || !holdsBuffer(x.value.getType()))
      continue;
    for (size_t j = 0; j < passed.size(); ++j) {
      const Passed &y = passed[j];
      const sema::Param &q = *y.param;
      // The callee's proof takes nothing from what two lambdas capture,
      // and one lambda's captures are the fields of one record
      // (checkApartFields).
      if (x.arg == y.arg || (!x.capture.empty() && !y.capture.empty()) ||
          !holdsBuffer(y.value.getType()) || lent(p, q))
        continue;
      // Codegen erases a spec parameter and its argument (ADR 0058), so
      // spec state shares no storage with a buffer code passes; a spec
      // snapshot of a buffer is a value, not a view of it (#976).
      if (p.spec != q.spec)
        continue;
      // Each pair once, when both may be written.
      if (j < i && y.written)
        continue;
      if (noElements(x.value) || noElements(y.value))
        continue;
      std::string what = argumentsFor(x, y, sig);
      Value bx = bufferOf(x.value), by = bufferOf(y.value);
      if (bx && by &&
          (distinctFields(bx, by) || distinctArrays(bx, by) ||
           apartOwned(bx, by)))
        continue;
      // A record of buffers, such as a slab, kept in one owner, and a
      // buffer kept in another.
      if (apartOwned(x.value, y.value))
        continue;
      bool one = bx && by && sameStorage(bx, by);
      if (!one) {
        // Two cast views of one buffer, or one and a slice of it.
        Value sx = storageBuffer(x.value), sy = storageBuffer(y.value);
        one = sx && sy && sameStorage(sx, sy);
      }
      auto mayShare = [&] {
        fail(*args[y.arg],
             cat(what, " may share storage, and ", mayBeWritten(x),
                 ": pass views of one buffer "
                 "that do not overlap, as in 'xs.[0 .. k]' and "
                 "'xs.[k .. n]'"));
        return false;
      };
      if (!one && mayBeChosen(x.value, y.value))
        return mayShare();
      if (!one) {
        const std::vector<BindingPtr> &a = storageAt(i), &b = storageAt(j);
        // A region in common is an allocator in common, not storage:
        // two buffers from one arena are apart. What a call returned from
        // what it was given may be the same storage (#1957).
        // A read-only parameter's loan (#1456) is not storage of its own.
        if (llvm::none_of(a, [&](const BindingPtr &s) {
              return (!s->region || (s->shared && !s->fresh)) && !s->selfLent &&
                     llvm::is_contained(b, s);
            }))
          continue;
        // One lives in the storage of the other, as a vector does in its
        // allocator's, which the callee's types allow for; but not one
        // object passed twice, nor two that borrow one buffer.
        if (shareRegion(p, q)) {
          BindingPtr rx = rootOf(*x.node), ry = rootOf(*y.node);
          if (rx && ry && rx != ry &&
              (llvm::is_contained(b, rx) || llvm::is_contained(a, ry)))
            continue;
        }
        return mayShare();
      }
      Location l = loc(*args[y.arg]);
      // The callee's `noalias` rests on this goal (ADR 0098).
      apartGoal(l, x.value, y.value, cat(what, " do not overlap"), sig.name);
    }
  }
  return true;
}

// storageKeys, with one for each way through a loop too, whose results hold
// what came in or what an iteration left. `chosen` says that there was an
// `if` or a loop, so that no one key says where the buffer starts.
void Gen::sourceKeys(Value v, std::vector<llvm::StringRef> path,
                     std::vector<StorageKey> &out, bool &chosen,
                     std::set<std::pair<void *, size_t>> &seen) {
  std::vector<StorageKey> keys;
  chosen |= storageKeys(v, std::move(path), keys);
  for (StorageKey &k : keys) {
    llvm::SmallVector<Value> from;
    auto arg = mlir::dyn_cast<mlir::BlockArgument>(k.first);
    auto res = mlir::dyn_cast<mlir::OpResult>(k.first);
    unsigned i = arg ? arg.getArgNumber() : res.getResultNumber();
    mlir::Operation *op = arg ? arg.getOwner()->getParentOp() : res.getOwner();
    if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(op)) {
      // The first argument of the body is the loop's variable.
      if (!arg || i > 0) {
        i -= arg ? 1 : 0;
        from = {loop.getInitArgs()[i], loop.getYieldedValues()[i]};
      }
    } else if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(op)) {
      if (arg && arg.getOwner() == loop.getBeforeBody())
        from = {loop.getInits()[i], loop.getYieldOp().getOperand(i)};
      else
        from = {loop.getConditionOp().getArgs()[i]};
    }
    if (from.empty()) {
      out.push_back(std::move(k));
      continue;
    }
    chosen = true;
    if (!seen.insert({k.first.getAsOpaquePointer(), k.second.size()}).second)
      continue;
    for (Value x : from)
      sourceKeys(x, k.second, out, chosen, seen);
  }
}

// Whether callers take what `sig` returns from its regions to be memory that
// nothing else holds: an `out` result, and a value with one owner made by a
// call that may write the allocator, as a box is (shareStorage).
bool Gen::lendsFresh(const sema::FuncSig &sig) {
  if (sig.resultRegions.empty())
    return false;
  return sema::hasModifier(sig.lentModifiers, "out") ||
         (sig.result && !sharesSlices(sig.result, /*sealedOnly=*/false) &&
          llvm::any_of(sig.params, [&](const sema::Param &p) {
            return writes(p) && llvm::any_of(p.regions, [&](const auto &r) {
                     return llvm::is_contained(sig.resultRegions, r);
                   });
          }));
}

// Whether `v` is a slice such as `m.mem.[0 .. 0]`, which holds no element, so
// it shares none.
bool Gen::noElements(Value v) {
  while (Value from = castSource(v))
    v = from;
  auto s = v.getDefiningOp<SliceOp>();
  if (!s)
    return false;
  auto constant = [](Value i) {
    if (auto x = i.getDefiningOp<ToIndexOp>())
      i = x->getOperand(0);
    return i.getDefiningOp<ConstantOp>();
  };
  ConstantOp lo = constant(s.getLo()), hi = constant(s.getHi());
  return lo && hi && lo.getValue() == hi.getValue() &&
         !lo->hasAttr("pia.cost_of") && !hi->hasAttr("pia.cost_of");
}

// What a function returns as `borrowed(r) out` is memory that nothing else
// holds: callers take two such results to be apart, and apart from what the
// allocator lends next (#1967). So at each place the body returns, a slice it
// returns is one that another call lent it `out`, or was a parameter's, and
// shares no element with what the parameters hold by then. A parameter then
// holds only what it has not lent. The slice of a sealed value with one owner,
// such as a lease, is its module's to answer for: a pool keeps the memory of
// its leases, and its proofs say which blocks are lent.
bool Gen::checkFreshResult(const Node &n, const TV &result) {
  ++freshChecked_;
  const sema::FuncSig &sig = *freshResult_;
  Location l = loc(n);
  llvm::SmallVector<mlir::Operation *> made;
  auto entry = [](Value v) {
    auto arg = mlir::dyn_cast<mlir::BlockArgument>(v);
    return arg && mlir::isa<mlir::func::FuncOp>(arg.getOwner()->getParentOp());
  };
  // Whether `v`, which has one owner, was moved here whole, and so with all
  // that it holds: out of a slot, a parameter, or a call that made it.
  auto movedWhole = [&](Value v) {
    std::vector<StorageKey> keys;
    storageKeys(v, {}, keys);
    return llvm::all_of(keys, [&](const StorageKey &k) {
      return entry(k.first) || lentOut_.contains(k.first) ||
             k.first.getDefiningOp<LoadOp>();
    });
  };
  std::function<void(Value, Type, llvm::SmallVectorImpl<Value> &, bool)>
      leaves =
          [&](Value v, Type t, llvm::SmallVectorImpl<Value> &out, bool all) {
            if (mlir::isa<SliceType>(t)) {
              out.push_back(fieldSource(v));
              return;
            }
            auto rt = mlir::dyn_cast<RecordType>(t);
            if (!rt || !holdsSlice(rt) ||
                (!all && (!sharesSlices(t, /*sealedOnly=*/true) ||
                          (hasOneOwner(t) && movedWhole(v)))))
              return;
            for (auto [i, name] : llvm::enumerate(rt.getFieldNames())) {
              Type ft = rt.getFieldTypes()[i];
              if (rt.isSpecField(i) || !holdsSlice(ft))
                continue;
              auto f = create<FieldOp>(l, ft, v, name);
              made.push_back(f);
              leaves(f.getResult(), ft, out, all);
            }
          };
  std::string name = itemNameOf(sig);
  auto refuse = [&](const std::string &why) {
    eraseDeadFields(made);
    fail(n, cat("'", name, "' returns ",
                sema::hasModifier(sig.lentModifiers, "out")
                    ? cat("'borrowed(", sig.resultRegions[0], ") out', memory")
                    : cat("a value with one owner, whose slices are memory"),
                " that nothing else holds, and what this returns may ", why));
    return false;
  };
  // Where the buffers at `keys` came from: what a call left in an `inout`
  // argument may be any buffer that the argument held, wherever it held it,
  // and what it returned any that it was given.
  auto beforeCalls = [&](const std::vector<StorageKey> &keys) {
    std::vector<StorageKey> out, todo = keys;
    std::set<void *> calls;
    while (!todo.empty()) {
      StorageKey k = std::move(todo.back());
      todo.pop_back();
      auto it = givenBack_.find(k.first);
      if (it == givenBack_.end() || it->second.empty()) {
        out.push_back(std::move(k));
        continue;
      }
      if (!calls.insert(k.first.getAsOpaquePointer()).second)
        continue;
      for (Value was : it->second) {
        std::function<void(Type, std::vector<llvm::StringRef>)> each =
            [&](Type t, std::vector<llvm::StringRef> path) {
              if (mlir::isa<SliceType>(t)) {
                bool chosen = false;
                std::set<std::pair<void *, size_t>> seen;
                sourceKeys(was, path, todo, chosen, seen);
              } else if (auto rt = mlir::dyn_cast<RecordType>(t);
                         rt && holdsSlice(rt)) {
                for (auto [i, f] : llvm::enumerate(rt.getFieldNames()))
                  if (!rt.isSpecField(i)) {
                    path.push_back(f);
                    each(rt.getFieldTypes()[i], path);
                    path.pop_back();
                  }
              }
            };
        each(was.getType(), {});
      }
    }
    llvm::erase_if(out, [](const StorageKey &k) {
      return k.first.getDefiningOp<EmptyOp>() != nullptr;
    });
    return out;
  };
  auto keysOf = [&](Value v, bool &chosen) {
    std::vector<StorageKey> keys;
    std::set<std::pair<void *, size_t>> seen;
    sourceKeys(v, {}, keys, chosen, seen);
    // An `Err` holds nothing where its `Ok` would hold a slice.
    llvm::erase_if(keys, [](const StorageKey &k) {
      return k.first.getDefiningOp<EmptyOp>() != nullptr;
    });
    return keys;
  };
  llvm::SmallVector<Value> lent;
  leaves(result.value, result.type, lent, /*all=*/false);
  llvm::erase_if(lent, noElements);
  for (Value v : lent) {
    bool chosen = false;
    std::vector<StorageKey> keys = keysOf(v, chosen);
    std::vector<StorageKey> origins = beforeCalls(keys);
    if (!llvm::all_of(origins, [&](const StorageKey &k) {
          return lentOut_.contains(k.first) || entry(k.first) ||
                 givenBack_.count(k.first);
        }))
      return refuse("be held elsewhere; return a slice that a parameter gives "
                    "up, or one that another call lent 'out'");
    std::vector<BindingPtr> from = storageOf(n);
    for (const sema::Param &p : sig.params) {
      BindingPtr b = lookup(p.name);
      if (p.spec || !b || !b->value || !b->type ||
          sema::hasModifier(p.modifiers, "moved") ||
          !mayView(v.getType(), b->type))
        continue;
      std::string held =
          cat("share storage with what '", p.name, "' still holds");
      llvm::SmallVector<Value> holds;
      leaves(b->value, b->type, holds, /*all=*/true);
      bool same = false;
      for (Value h : holds) {
        bool either = chosen;
        std::vector<StorageKey> others = keysOf(h, either);
        // One place in storage, however the records it was read through were
        // rebuilt since, as `m.used <- n` rebuilds `m`.
        if (!either && !keys.empty() && keys == others) {
          same = true;
          apartGoal(l, v, h,
                    cat("what '", name, "' lends is apart from what '", p.name,
                        "' still holds"),
                    "");
          continue;
        }
        // What was read from a parameter before a call that was given it may
        // be in it still.
        for (const StorageKey &y : beforeCalls(others))
          for (const StorageKey &x : origins) {
            size_t m = std::min(x.second.size(), y.second.size());
            if (x.first == y.first &&
                std::equal(x.second.begin(), x.second.begin() + m,
                           y.second.begin()))
              return refuse(held);
          }
      }
      // Another way to the same storage: a view that a call returned, or one
      // that a call stored in the parameter.
      if (!same && llvm::any_of(b->lenders, [&](const BindingPtr &x) {
            return x != b && (!x->region || (x->shared && !x->fresh)) &&
                   !x->selfLent && llvm::is_contained(from, x);
          }))
        return refuse(held);
    }
  }
  eraseDeadFields(made);
  return true;
}

// The callee's proof also takes what it may write to be apart from what
// the slices in the arguments' elements view (#1715).
bool Gen::checkViewsApart(const sema::FuncSig &sig,
                          const std::vector<const Node *> &args,
                          llvm::ArrayRef<Passed> passed) {
  for (const Passed &p : passed) {
    BindingPtr x =
        p.type && !p.param->spec && p.written ? rootOf(*p.node) : nullptr;
    if (!x)
      continue;
    if (x->viewsSelf && mlir::isa<RecordType>(p.type) &&
        holdsViews(p.type, /*shared=*/true)) {
      fail(*p.node, cat("'", p.param->name, "' of '", sig.name,
                        "' may be written, and a slice kept in an element "
                        "of '",
                        x->name,
                        "' may view one of its own buffers, which the "
                        "callee takes to be apart"));
      return false;
    }
    for (const Passed &q : passed) {
      // What one lambda captures was checked when its closure was made
      // (capturesApart), and the callee's proof takes nothing from what
      // two capture.
      if (p.arg == q.arg || (!p.capture.empty() && !q.capture.empty()))
        continue;
      BindingPtr y = q.type && !q.param->spec ? rootOf(*q.node) : nullptr;
      if (!y || lent(*p.param, *q.param) ||
          !(x == y ? x->viewsSelf
                   : !shareRegion(*p.param, *q.param) &&
                         viewsWritten(x, p.type, y, q.type)))
        continue;
      fail(*args[q.arg],
           cat(argumentsFor(p, q, sig), " may share storage, and ",
               mayBeWritten(p), ": a slice kept in an element of '", y->name,
               "' may view '", x->name, "'"));
      return false;
    }
  }
  return true;
}

// Whether a write through `x`, taken as a `to`, may write what a slice in
// an element of `y`, taken as a `from`, views.
bool Gen::viewsWritten(const BindingPtr &x, Type to, const BindingPtr &y,
                       Type from) {
  if (y->cells.empty() || !(holdsViews(from) || y->fromCells))
    return false;
  llvm::SmallVector<Type> elems;
  writtenElements(to, elems);
  // Elements that are slices are written as slices: only an element that
  // is a buffer of those would see it.
  if (llvm::all_of(elems, [&](Type e) {
        return viewsStorage(e) && !holdsElements(elementType(from), e);
      }))
    return false;
  return meet(storageReached(y->cells, /*cells=*/true),
              storageReached({x}, /*cells=*/false));
}

// Whether two spans of one buffer share no element: they are apart, or
// one is empty.
Value Gen::spansApart(Location l, const Span &x, const Span &y) {
  Value apart =
      create<mlir::arith::OrIOp>(l, cmp(l, CmpPredicate::le, x.hi, y.lo),
                                 cmp(l, CmpPredicate::le, y.hi, x.lo));
  Value empty =
      create<mlir::arith::OrIOp>(l, cmp(l, CmpPredicate::eq, x.lo, x.hi),
                                 cmp(l, CmpPredicate::eq, y.lo, y.hi));
  return create<mlir::arith::OrIOp>(l, apart, empty);
}

// A goal that two views of one buffer share no element. `of` names the
// callee whose `noalias` rests on it, if any. Slices of two cast views
// are apart when the views are, which is the easier to prove, or when the
// elements of the source they cover are. With `index`, `b` is that one element
// of the buffer, which is no cast view.
void Gen::apartGoal(Location l, Value a, Value b, const std::string &claim,
                    const std::string &of, Value index) {
  Value base = commonView(a, b);
  bool scaled = false;
  Span x = spanOf(l, a, base, &scaled), y = spanOf(l, b, base, &scaled);
  if (index) {
    // Its bounds goal makes these sums exact.
    auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
    Value at = create<FromIndexOp>(l, types_.usize(), index);
    y.lo = exactWrap(create<AddOp>(l, types_.usize(), y.lo, at, wrap));
    y.hi = exactWrap(
        create<AddOp>(l, types_.usize(), y.lo, counterConst(l, 1), wrap));
  }
  Value apart = spansApart(l, x, y);
  if (scaled)
    apart = create<mlir::arith::OrIOp>(
        l, spansApart(l, spanOf(l, a, base), spanOf(l, b, base)), apart);
  auto o = create<contract::ObligationOp>(
      l, contract::ObligationKind::requires_, apart);
  o->setAttr("pia.claim", b_.getStringAttr(claim));
  if (!of.empty())
    o->setAttr("pia.apart_of", b_.getStringAttr(of));
}

// A lemma called on contract lambdas outside a cost clause reads them
// on the counter they were read on before, as `total_scan 8 f (top xs
// n g)` after a call whose bound is `total 8 f`: one lambda read on a
// single counter decides it for the whole call, and lambdas read on
// several, as `top_at xs n (let [x] (e : k) : usize => cost of less e
// x)` where calls and iterations both read it, get a call for each,
// unless the call passes `spent` of one counter. The call is erased, so
// each counter's lambdas get the lemma's facts. The counters to call it
// on, or none when the call needs no such care.
std::set<std::string>
Gen::lemmaCounters(const sema::FuncSig &sig,
                   const std::vector<const Node *> &args) {
  if (!sig.item || !hasFlag(*sig.item, "lemma") || !costCounter_.empty() ||
      (costs_.size() == 1 && !costs_[0].param))
    return {};
  // A call that passes `spent c` of one counter is about that counter.
  std::set<std::string> spent;
  for (const Node *a : args)
    if (a)
      spentCounters(*a, spent);
  if (spent.size() == 1)
    return spent;
  std::set<std::string> single, several;
  std::function<void(const Node &)> scan = [&](const Node &a) {
    if (a.kind == NodeKind::Lambda) {
      auto it = lambdaCounters_.find(lambdaText(a));
      if (it != lambdaCounters_.end())
        (it->second.size() == 1 ? single : several)
            .insert(it->second.begin(), it->second.end());
      return;
    }
    for (const NodePtr &k : a.kids)
      if (k)
        scan(*k);
  };
  for (const Node *a : args)
    if (a)
      scan(*a);
  return single.size() == 1 ? single : (single.empty() ? several : single);
}

R Gen::genCall(const Node &n, const sema::FuncSig &sig,
               const std::vector<const Node *> &written,
               const std::vector<std::optional<TV>> *early) {
  size_t before = borrowedTemps_.size();
  R out = genCallTo(n, sig, written, early);
  if (out && freshResult_ && lendsFresh(sig))
    lentOut_.insert(out->value);
  while (borrowedTemps_.size() > before) {
    BorrowedTemp t = borrowedTemps_.back();
    borrowedTemps_.pop_back();
    if (!out)
      continue;
    if (sig.resultLender == t.param)
      return fail(*t.arg, cat("the result of '", sig.name,
                              "' borrows from this value, which nothing "
                              "names, so it would be dropped while it is "
                              "lent; bind it with 'let' first"));
    if (!dropTemporary(t.value, t.arg->loc))
      out = std::nullopt;
  }
  return out;
}

R Gen::genCallTo(const Node &n, const sema::FuncSig &sig,
                 const std::vector<const Node *> &written,
                 const std::vector<std::optional<TV>> *early) {
  if (!early)
    if (std::set<std::string> counters = lemmaCounters(sig, written);
        !counters.empty()) {
      R last = std::nullopt;
      for (const std::string &c : counters) {
        std::string saved = std::exchange(costCounter_, c);
        last = genCall(n, sig, written);
        costCounter_ = saved;
        if (!last)
          return std::nullopt;
      }
      return last;
    }
  // A callee that reaches statics' instances takes their buffers after
  // its written parameters; the caller passes its own, by the same names
  // (ADR 0120, section 2).
  ensureStaticParams(sig);
  std::vector<const Node *> withStatics;
  if (written.size() < sig.params.size() &&
      sig.params[written.size()].isStatic) {
    withStatics = written;
    if (options_.collect && !bindReached(n, sig, written.size()))
      return std::nullopt;
    for (size_t i = written.size(); i < sig.params.size(); ++i)
      withStatics.push_back(staticArgument(n, sig.params[i].name));
  }
  const std::vector<const Node *> &args =
      withStatics.empty() ? written : withStatics;
  // A requirement a box over a concept cannot forward (ADR 0046).
  if (sig.item)
    if (std::string why = boxUncallable(*sig.item); !why.empty())
      return fail(n, why);
  if (args.size() == sig.params.size() &&
      !(sig.item && hasFlag(*sig.item, "lemma")) &&
      !checkFootprintCall(n, sig, args))
    return std::nullopt;
  if (args.size() != sig.params.size())
    return fail(
        n, std::format("'{}' takes {}, given {}; partial application is not "
                       "supported yet",
                       sig.name, plural(sig.params.size(), "argument"),
                       args.size()));
  // `: u8 -> u8`: the closure the body makes, inferred first; and so
  // `: borrowed(m) view`, the view the body builds.
  if (!sig.result && sig.item && (sig.arrowResult || sig.viewResult))
    if (auto it = sigs_.find(sig.name);
        it != sigs_.end() && &it->second == &sig) {
      if (sig.viewResult && !hasBody(*sig.item))
        return fail(n, viewResultUnseen(sig.source()));
      if (inferResult(it->second, *sig.item) &&
          !settleViewResult(it->second, *sig.item->kids[3]))
        return std::nullopt;
    }
  if (!sig.result)
    return fail(n, cat("'", sig.name,
                       "' is used before its return type is "
                       "known; annotate it, as in 'let ",
                       sig.name, " ... : T = ...'"));
  if (sig.item && hasFlag(*sig.item, "spec") && !contract_ && !ghost_ &&
      !isTargetValue(sig))
    return fail(n, cat("'", sig.name,
                       "' is a spec function, so it can be "
                       "used only in contracts, spec functions and lemmas"));
  if (effectful_.count(sig.name) && (contract_ || ghost_))
    return fail(n, "this lambda writes a captured variable, so it cannot "
                   "be called in a contract (ADR 0044, section 6)");
  if (sig.item && hasFlag(*sig.item, "lemma") && contract_)
    return fail(n, cat("'", sig.name,
                       "' is a lemma: call it as a statement, "
                       "and its postcondition holds after the call"));
  {
    std::string symbol;
    bool foreign = sig.item && sig.item->kids.size() > 3 &&
                   externSymbol(*sig.item->kids[3], symbol);
    bool contracted = false;
    if (foreign)
      for (const syntax::NodePtr &c : sig.item->kids[2]->kids)
        contracted |=
            c->kind == NodeKind::Requires || c->kind == NodeKind::Ensures;
    bool isUnsafe = unsafeAt_ == &n;
    if (foreign && !contracted && !isUnsafe)
      return fail(n, cat("'", sig.name,
                         "' is a foreign function without a "
                         "contract, so only 'unsafe ",
                         sig.name,
                         " ...' can "
                         "call it; or give its declaration a 'requires' or "
                         "'ensures', even 'ensures true'"));
    if (isUnsafe && !(foreign && !contracted))
      return fail(n, cat("'unsafe' marks a call of a foreign function without "
                         "a contract, and '",
                         sig.name,
                         "' is not one; "
                         "call it without 'unsafe'"));
  }
  // A lemma's call is erased from code, so its arguments are
  // specification, which may use spec functions, `int` and `real`.
  bool savedGhost = ghost_;
  if (sig.item && hasFlag(*sig.item, "lemma"))
    ghost_ = true;
  struct Restore {
    bool &flag, value;
    ~Restore() { flag = value; }
  } restoreGhost{ghost_, savedGhost}, restoreSpent{spentOk_, spentOk_};
  if (sig.item && hasFlag(*sig.item, "lemma"))
    spentOk_ = true;
  llvm::SmallVector<Value> operands;
  size_t writesBefore = borrowedWrites_.size();
  Operands made(*this);
  for (size_t i = 0; i < args.size(); ++i) {
    // A spec parameter's argument is specification (ADR 0058). One the
    // callee may write must be spec state itself, since codegen erases
    // the write: a code buffer would not change at run time.
    bool specArg = sig.params[i].spec && !contract_ && !ghost_;
    if (specArg && writes(sig.params[i])) {
      BindingPtr sb = args[i]->kind == NodeKind::Name && args[i]->flags.empty()
                          ? lookup(args[i]->text)
                          : nullptr;
      if (!sb || !sb->spec)
        return fail(*args[i], cat("'", sig.params[i].name, "' of '", sig.name,
                                  "' is a spec parameter that "
                                  "it may write, so pass a spec local or "
                                  "spec parameter by name (ADR 0058)"));
    }
    if (specArg)
      contract_ = true;
    // A static's buffer, after the written arguments, was not made
    // early: `early` has one entry per written argument.
    R a = early && i < early->size() && (*early)[i] ? (*early)[i]
          : types_.borrowedArrow(sig.params[i].type)
              ? genBorrowedArgument(*args[i], sig, i)
          : mlir::isa<AtomicType>(sig.params[i].type) &&
                  !sema::hasModifier(sig.params[i].modifiers, "moved")
              ? genPlace(*args[i])
              : genArgument(*args[i], sig.params[i], sig.params[i].type);
    if (specArg)
      contract_ = false;
    if (!a)
      return a;
    if (!early || i >= early->size() || !(*early)[i])
      notePlaceRead(*args[i]);
    R c = coerce(*a, sig.params[i].type, *args[i]);
    if (!c)
      return c;
    if (writes(sig.params[i]) && isConstantData(c->value))
      return fail(*args[i],
                  cat("constant data cannot be passed to '", sig.params[i].name,
                      "', which is 'out' or "
                      "'inout'"));
    if (!(early && i < early->size() && (*early)[i]) && i + 1 < args.size() &&
        !sig.params[i].spec)
      made.add(*args[i], *c);
    if (!sema::hasModifier(sig.params[i].modifiers, "moved")) {
      unconsume(*args[i]);
      // The call only borrows a temporary, so the caller drops it once
      // the call returns.
      if (!specArg && temporary(*args[i]) && droppable(a->type))
        borrowedTemps_.push_back({*a, args[i], sig.params[i].name});
    } else if (!moveArgument(*args[i], c->type, sig, sig.params[i]))
      return std::nullopt;
    // A loan a record field holds is read-only (ADR 0105).
    if ((writes(sig.params[i]) ||
         sema::hasModifier(sig.params[i].modifiers, "mutable")) &&
        !sema::hasModifier(sig.params[i].modifiers, "moved") &&
        !sig.params[i].spec &&
        !notThroughLoan(*args[i],
                        cat("it cannot be passed to '", sig.params[i].name,
                            "' of '", sig.name, "', which may write it")))
      return std::nullopt;
    bool changes = writes(sig.params[i]) ||
                   sema::hasModifier(sig.params[i].modifiers, "mutable");
    if ((changes || sema::hasModifier(sig.params[i].modifiers, "moved")) &&
        !sig.params[i].spec && holdsSlice(c->type))
      writesOwnRecords(*args[i], c->value, /*moved=*/!changes);
    if (!emptyBox(*args[i], c->type, sig, sig.params[i]) ||
        !fullForGeneric(*args[i], *c, sig, i))
      return std::nullopt;
    // A write ends the lender's loans (ADR 0103): `out` makes it anew,
    // and `inout` may replace the buffers its loans view, unless the
    // parameter is `@keeps`, which the callee proves it does not.
    const sema::Param &param = sig.params[i];
    // The callee takes the word of a parameter in the region `program`,
    // and may keep what it is given in module state (#1941).
    if (llvm::is_contained(param.regions, "program") && !param.spec &&
        !contract_ && !ghost_ && !instanceOnly())
      if (BindingPtr x = endsEarly(lendersOf(*args[i])))
        return fail(*args[i],
                    cat("'", param.name, "' of '", sig.name,
                        "' borrows only from 'program', which outlives "
                        "every call, and this is borrowed from ",
                        spellLender(x),
                        ", which may end before the program does",
                        sayProgram(x)));
    if (llvm::is_contained(param.regions, "program") && !param.spec &&
        !contract_ && !ghost_)
      mayKeep(*args[i], c->value, sig, i);
    bool isOut = sema::hasModifier(param.modifiers, "out");
    bool isInout = !isOut && sema::hasModifier(param.modifiers, "inout");
    if ((isOut || (isInout && !param.keeps)) && !param.spec &&
        args[i]->kind == NodeKind::Name && args[i]->flags.empty())
      if (BindingPtr b = lookup(args[i]->text))
        if (!notRead(b, *args[i],
                     cat("passed to '", sig.name, "', which may write it,")) ||
            !notLent(
                b, *args[i],
                isOut
                    ? cat("passed to '", param.name, "', which makes it anew,")
                    : cat("passed to '", sig.name, "', whose '", param.name,
                          "' is not '@keeps' and so "
                          "may move what it lent,")))
          return std::nullopt;
    if ((isOut || (isInout && !param.keeps)) && !param.spec &&
        !keepsStorage(*args[i], c->type,
                      cat("it cannot be passed to '", sig.name, "', whose '",
                          param.name, "' is not '@keeps'")))
      return std::nullopt;
    operands.push_back(argument(*c, *args[i]));
  }
  std::vector<BindingPtr> states;
  if (!contract_ && !ghost_) {
    std::vector<BindingPtr> records;
    for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i)
      if (BindingPtr b = args[i] && writes(sig.params[i]) && !sig.params[i].spec
                             ? rootOf(*args[i])
                             : nullptr;
          b && !b->region && b->type)
        if (b->state || mayFill(sig.params[i].type))
          (b->state ? states : records).push_back(b);
    mixStates(states);
    for (const BindingPtr &b : records)
      for (const BindingPtr &s : states)
        shareTaken(s, b->type, b, b->lenders);
  }
  Lenders lenders;
  // A result that mentions a region borrows what the arguments for that
  // region's parameters borrow, not the arguments themselves: so `alloc
  // v.alloc n` does not lend `v` to the buffer it stores in `v`.
  if (!sig.resultRegions.empty() && !contract_ && !ghost_) {
    if (sig.lentType) {
      lentTypes_.insert(sig.lentType.getAsOpaquePointer());
      markReferencesLent(sig.lentType);
    }
    addLenders(lenders, regionLenders(sig, sig.resultRegions, args));
    shareStorage(sig, args, lenders);
    if (sig.result && !lendsFresh(sig))
      for (const BindingPtr &s : states)
        shareTaken(s, sig.result, nullptr, lenders);
  }
  // A result that says no loan of its own holds what its arguments with
  // slices lend, as the callee may return them or views of them (#1465,
  // #1763): a view passed through borrows what it borrowed, a slice of a
  // fixed array borrows the array, and a slice of a value that owns its
  // slices borrows that value, unless the value is moved. A result whose
  // slices are all owned, such as a box taken out of the value, views none
  // of the value's: a function that lends some says so.
  // A result with function references borrows too, once some are lent, as
  // those a session exports are (ADR 0139), and so does one with a field
  // that holds a loan, as the handle of a task that borrows does (#1972).
  // That one views no array of an argument, which its callee would say: an
  // array behind such a field is its lender's.
  bool views = sig.result && viewsSlices(sig.result);
  bool viewsArrays = sig.result && (holdsSlices(sig.result) ||
                                    holdsLentReferences(sig.result));
  // One whose type hides a loan holds any its arguments show: a callee that
  // returns it may leave out `borrowed`, as for slices (#2129).
  bool hides = hidesLoans(sig.result);
  if (sig.resultLender.empty() && sig.resultRegions.empty() && !contract_ &&
      !ghost_ &&
      (viewsArrays || hides || (sig.result && holdsLoans(sig.result))))
    for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i) {
      const sema::Param &p = sig.params[i];
      bool arrays = viewsArrays && p.type && holdsArrays(p.type);
      if (p.spec || p.isStatic || !p.regions.empty() ||
          (!arrays && !holdsSlices(p.type) && !holdsLoans(p.type)))
        continue;
      if (arrays)
        if (BindingPtr b = arrayLender(*args[i], operands[i]))
          addLenders(lenders, {b});
      addLenders(lenders, lendersOf(*args[i]));
      if (views && ownsSlices(p.type) &&
          !sema::hasModifier(p.modifiers, "moved") &&
          args[i]->kind == NodeKind::Name && args[i]->flags.empty())
        if (BindingPtr b = lookup(args[i]->text))
          addLenders(lenders, {b});
      if (!lenders.empty()) {
        markSlicesLent(sig.result);
        if (hides)
          keepsType(sig.result);
      }
      if (viewsArrays || !hides)
        passedOn_.insert(&n);
    }
  if (!sig.resultLender.empty() && !contract_ && !ghost_) {
    if (sig.lentType) {
      lentTypes_.insert(sig.lentType.getAsOpaquePointer());
      markReferencesLent(sig.lentType);
    }
    std::vector<std::string> from = {sig.resultLender};
    llvm::append_range(from, sig.moreLenders);
    if (sig.lenderMoved) {
      size_t i = 0;
      while (sig.params[i].name != sig.resultLender)
        ++i;
      lenders = lendersOf(*args[i]);
      if (!keptOutOfSight(sig, i, *args[i], "its result", lenders))
        return std::nullopt;
      if (!lenders.empty())
        keepsType(sig.result);
      from.erase(from.begin());
    }
    bool writes = sema::hasModifier(sig.lentModifiers, "out") ||
                  sema::hasModifier(sig.lentModifiers, "inout") ||
                  sema::hasModifier(sig.lentModifiers, "mutable");
    for (const std::string &lender : from) {
      size_t i = 0;
      while (sig.params[i].name != lender)
        ++i;
      const Node &a = *args[i];
      Lenders its = lendersOf(a);
      BindingPtr b = a.kind == NodeKind::Name && a.flags.empty()
                         ? lookup(a.text)
                         : nullptr;
      // A field or element of a named value that lends nothing else, read
      // only, borrows that value: `view t.leaves.buf.slot.[k]` lends `t`
      // (#1141). A string is a variant, which a `borrowed` binder cannot
      // take yet, so this is the only way to lend from one held in a
      // buffer. A view keeps the lenders it has.
      if (!b && onlyOwnLoans(its) && !writes &&
          (a.kind == NodeKind::Field || a.kind == NodeKind::Index))
        b = rootOf(a);
      // The callee may return any view from its lender's region, which
      // other arguments lend into as well (#1763).
      addLenders(its, regionLenders(sig, sig.params[i].regions, args));
      if (b && !loanApart(b, a, sig.name, writes))
        return std::nullopt;
      if (b)
        addLenders(its, {b});
      else if (onlyOwnLoans(its))
        return fail(a, cat("the result of '", sig.name, "' is borrowed from '",
                           sig.params[i].name,
                           "', so this argument must "
                           "be a named value, whose scope the borrow can "
                           "end in; bind it with 'let' first"));
      addLenders(lenders, its);
    }
  }
  Lenders hidden = hiddenLoans(sig, args);
  // Each `out` or `inout` argument gets the callee's new value: a mutable
  // variable, or a field of one, as in `take g.small`, which rebuilds `g`
  // with that field replaced.
  struct Rebind {
    BindingPtr b;
    std::vector<std::string> path; // fields from `b`, outermost first
  };
  std::vector<Rebind> rebind;
  for (size_t i : threaded(sig)) {
    const Node &a = *args[i];
    std::vector<std::string> path;
    const Node *root = &a;
    while (root->kind == NodeKind::Field && !root->kids.empty()) {
      path.insert(path.begin(), root->text);
      root = root->kids[0].get();
    }
    BindingPtr b = root->kind == NodeKind::Name && root->flags.empty()
                       ? lookup(root->text)
                       : nullptr;
    if (contract_ || ghost_) {
      rebind.push_back({nullptr, {}});
      continue;
    }
    if (b && b->isMutable && !path.empty() &&
        !notLent(b, *root, "given a new field"))
      return std::nullopt;
    if (b && !notRead(b, *root,
                      cat("passed to '", sig.name, "', which may write it,")))
      return std::nullopt;
    if (!b || !b->isMutable)
      return fail(
          a, cat("'", sig.params[i].name, "' of '", sig.name, "' is '",
                 (sema::hasModifier(sig.params[i].modifiers, "out") ? "out"
                                                                    : "inout"),
                 "', so the call gives it a new value: pass a "
                 "mutable variable, as in 'let x : mutable ",
                 typeName(sig.params[i].type), " = ...'"));
    // The call's new value replaces this place, so nothing else in the
    // call may write it: neither another argument, whose write came after
    // this one was read, nor the callee through a second parameter
    // (#1753).
    if (auto read = placeRead_.find(&a);
        read != placeRead_.end() &&
        !sameField(read->second, path, b->value, path))
      return fail(a, cat("another argument of '", sig.name, "' writes '",
                         placeName(b, path), "', which is lent to '",
                         sig.params[i].name,
                         "' for the call, so that write would be lost; "
                         "bind that argument with 'let' first"));
    for (size_t k = writesBefore; k < borrowedWrites_.size(); ++k)
      for (const auto &[name, written] : borrowedWrites_[k].refs)
        if (written == b)
          return fail(a, cat("the lambda for '",
                             sig.params[borrowedWrites_[k].arg].name, "' of '",
                             sig.name, "' writes '", b->name,
                             "', which is lent to '", sig.params[i].name,
                             "' for the call, so one write would be lost"));
    for (const Rebind &o : rebind) {
      size_t shared = std::min(o.path.size(), path.size());
      if (o.b == b &&
          std::equal(path.begin(), path.begin() + shared, o.path.begin()))
        return fail(a, cat("'", placeName(b, path), "' and '",
                           placeName(b, o.path), "' are both written by '",
                           sig.name,
                           "', and one write would be lost; pass places "
                           "that do not overlap"));
    }
    rebind.push_back({b, std::move(path)});
  }
  // Nor may the call write what a value that is used later keeps a loan of.
  if (!contract_ && !ghost_)
    for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i)
      if (!sig.params[i].spec &&
          (sema::hasModifier(sig.params[i].modifiers, "out") ||
           sema::hasModifier(sig.params[i].modifiers, "inout")) &&
          !notKept(rootOf(*args[i]), *args[i]))
        return std::nullopt;
  // An `out` or `inout` buffer is written in place, not rebound, so its
  // argument must be a buffer the caller may write itself: the same rule
  // as `a.[i] <- v` (#1166). Otherwise a read-only parameter, or a 'cast'
  // view, could be written through the callee.
  if (!contract_ && !ghost_)
    for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i) {
      const sema::Param &p = sig.params[i];
      bool out = sema::hasModifier(p.modifiers, "out");
      if (!(out || sema::hasModifier(p.modifiers, "inout")) || !p.type ||
          !mlir::isa<ArrayType, SliceType>(p.type))
        continue;
      const Node &a = *args[i];
      if (writableArgument(a))
        continue;
      return fail(a, cat("'", p.name, "' of '", sig.name, "' is '",
                         (out ? "out" : "inout"),
                         "', so the call writes its elements: pass a "
                         "buffer you may write, an 'out' or 'inout' "
                         "parameter or a 'mutable' local"));
    }
  std::vector<Lent> lents;
  if (!lendBytes(n, sig, args, operands, lents))
    return std::nullopt;
  if (!contract_ && !ghost_ &&
      !(sig.item &&
        (hasFlag(*sig.item, "spec") || hasFlag(*sig.item, "lemma"))) &&
      !checkDisjointArguments(n, sig, args, operands,
                              llvm::ArrayRef<BorrowedWrite>(borrowedWrites_)
                                  .drop_front(writesBefore),
                              lents))
    return std::nullopt;
  // In a definition check, a requirement's precondition is a goal at
  // each call, which its uninterpreted function cannot raise itself
  // (ADR 0044: an arrow with `requires` proved once). One that writes or
  // returns a record is called on its contract, which raises it (#770).
  if (checking_ && !contract_ && !ghost_ && sig.item &&
      sig.item->kind == NodeKind::SigVal && sig.result && !effectful(sig) &&
      std::any_of(promisedSigs_.begin(), promisedSigs_.end(),
                  [&](const sema::FuncSig &r) { return &r == &sig; })) {
    pushScope();
    for (size_t i = 0; i < sig.params.size() && i < operands.size(); ++i)
      bind(sig.params[i].name, operands[i], sig.params[i].type, false);
    // The calls that state the precondition are marked, so that an
    // instance, whose concrete callee checks its own precondition, is
    // still matched call for call against this proof.
    mlir::Block *at = b_.getInsertionBlock();
    mlir::Operation *before = at->empty() ? nullptr : &at->back();
    for (const syntax::NodePtr &c : sig.item->kids[2]->kids) {
      if (c->kind != NodeKind::Requires)
        continue;
      R p = genPredicate(*c->kids[0]);
      if (!p) {
        popScope();
        return std::nullopt;
      }
      create<contract::AssertOp>(loc(n), p->value);
    }
    for (auto it = before ? std::next(before->getIterator()) : at->begin();
         it != at->end(); ++it)
      it->walk([&](mlir::func::CallOp c) {
        c->setAttr("pia.requirement_pre", b_.getUnitAttr());
      });
    popScope();
  }
  if (!writeOverArguments(sig, args))
    return std::nullopt;
  R out = emitCall(n, sig, operands);
  // What a call returns views what it was given, unless it is fresh.
  if (out && freshResult_ && !lendsFresh(sig) &&
      !llvm::is_contained(sig.resultRegions, "program"))
    givenBack_[out->value] = {operands.begin(), operands.end()};
  if (out && !contract_ && !ghost_)
    noteBorrowed(sig, operands, out->value, threadedResults_);
  if (out)
    for (size_t k = 0; k < rebind.size(); ++k) {
      BindingPtr b = rebind[k].b;
      if (!b)
        continue;
      b->value =
          withField(loc(n), b->value, rebind[k].path, 0, threadedResults_[k]);
      if (freshResult_) {
        size_t i = threaded(sig)[k];
        std::vector<Value> &was = givenBack_[threadedResults_[k]];
        if (!sema::hasModifier(sig.params[i].modifiers, "out"))
          was = {operands[i]};
      }
      // A closure's referenced captures see what the call wrote.
      if (rebind[k].path.empty() && !b->refs.empty() &&
          !capturesWritten(n, b->refs, b->value))
        return std::nullopt;
    }
  // An `out` or `inout` argument that borrows its buffers wrote its
  // lenders' storage through the call, as `bump c` does when `c` holds a
  // slice lent from `x` (#1209): each lender's buffers take unknown
  // elements, all but those the argument is itself, which the call's
  // write already reached. A step of a generator writes only its frame,
  // never what that is lent from, since its body may only compute.
  if (out && !contract_ && !ghost_)
    for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i) {
      const sema::Param &p = sig.params[i];
      // A record's arrays are in one place in every iteration of a loop, so
      // what the last one took a view of is written (#1965).
      if (!p.spec && p.type && writes(p) && mlir::isa<RecordType>(p.type) &&
          holdsArrays(p.type))
        if (BindingPtr rb = rootOf(*args[i]))
          for (const BindingPtr &x : Lenders(rb->lenders))
            if (x->shared && !x->fresh)
              forgetBorrowers(loc(n), x, Type(), {}, rb.get());
      if (p.spec || !p.type || isFrame(p.type) || !holdsOwnSlice(p.type))
        continue;
      // What owns its slices may write those of a region once it is moved in,
      // whatever the parameter says, as a vector's buffer is; it writes the
      // others only as `mutable` (genFunction's loan of the parameter).
      bool moved = sema::hasModifier(p.modifiers, "moved");
      if ((writes(p) || (moved && (sema::hasModifier(p.modifiers, "mutable") ||
                                   (ownsSlicesWithin(p.type) &&
                                    !holdsPlainSlice(p.type))))) &&
          !mlir::isa<SliceType>(p.type) &&
          !mayWriteLent(*args[i], operands[i], p.type))
        return std::nullopt;
      if (!writes(p))
        continue;
      const Node *root = args[i];
      while (root->kind == NodeKind::Field && !root->kids.empty())
        root = root->kids[0].get();
      BindingPtr rb = root->kind == NodeKind::Name && root->flags.empty()
                          ? lookup(root->text)
                          : bufferNamed(*args[i]);
      // An argument with no name, such as `cast b` or `if c then a else b`,
      // is lent from what its parts are (#2393).
      bool unnamed =
          !rb && root->kind != NodeKind::Name && root->kind != NodeKind::Index;
      if (unnamed) {
        rb = std::make_shared<Binding>();
        rb->name = "the argument";
        rb->lenders = storageOf(*args[i]);
      }
      if (!rb || !lendsStorage(rb))
        continue;
      // The call may write only elements of the argument's slices'
      // types, as `a.[i] <- v` writes only `v`'s.
      llvm::SmallVector<Value> self;
      llvm::SmallVector<mlir::Operation *> fieldReads;
      sliceLeaves(loc(n), operands[i], p.type, self, fieldReads);
      llvm::SmallVector<Type> elems;
      for (Value v : self)
        if (Type e = elementType(v.getType()); !llvm::is_contained(elems, e))
          elems.push_back(e);
      bool ok = llvm::all_of(elems, [&](Type elem) {
        return wroteThrough(
            *args[i], rb, self, elem, self.size() == 1 ? self[0] : Value(),
            bufferNamed(*args[i]) == rb, !mlir::isa<SliceType>(p.type));
      });
      // The field reads sliceLeaves made only to name the argument's
      // buffers are not code: left in, they would keep the record alive
      // in the proof.
      eraseDeadFields(fieldReads);
      if (!ok)
        return std::nullopt;
      // Nor is it known which of a lender's plain loans it is.
      if (unnamed)
        for (const BindingPtr &x : Lenders(rb->lenders))
          if (!x->region && !x->arena && !x->selfLent && !x->kept)
            forgetBorrowers(loc(n), x, Type());
    }
  if (out && !takeBack(args, lents, sig))
    return std::nullopt;
  // A call given atomic cells may store to them, however it borrows them.
  if (!contract_ && !ghost_)
    for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i)
      if (const sema::Param &p = sig.params[i];
          !p.spec && p.type && holdsCells(p.type))
        wroteCells(*args[i], operands[i]);
  // And slices kept in elements, or read from one, that view what the
  // call wrote are stale (#1715).
  if (out && !contract_ && !ghost_)
    for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i) {
      const sema::Param &p = sig.params[i];
      if (p.spec || !p.type || !mayWriteThrough(p) || isFrame(p.type))
        continue;
      BindingPtr rb = rootOf(*args[i]);
      if (!rb)
        continue;
      llvm::SmallVector<Type> elems;
      writtenElements(p.type, elems);
      for (Type e : elems)
        forgetViews(loc(n), {rb}, e, Value(), rb.get());
    }
  // A `@keeps` call kept the storage its argument's loans view, but may
  // have written its elements: what those loans read is unknown now
  // (ADR 0103, step 2). So may a call given a buffer, or a view of one
  // that is lent under another name (#1810).
  if (out && !contract_ && !ghost_) {
    // A borrower the call itself rebinds, as `push m v x` rebinds `v`,
    // holds the callee's new value, which its postconditions describe.
    std::vector<size_t> through = threaded(sig);
    std::set<Binding *> rebound;
    for (const Rebind &r : rebind)
      if (r.b)
        rebound.insert(r.b.get());
    for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i) {
      const sema::Param &p = sig.params[i];
      if (p.spec || !p.type || !mlir::isa<ArrayType, SliceType>(p.type) ||
          !mayWriteThrough(p))
        continue;
      // What a state's own slices view is written too, not only the state.
      if (BindingPtr rb = rootOf(*args[i]))
        forgetCallLoans(loc(n), rb, rb->state ? Type() : elementType(p.type),
                        operands[i], rebound);
    }
    for (size_t k = 0; k < through.size() && k < rebind.size(); ++k)
      if (rebind[k].b && rebind[k].path.empty() && sig.params[through[k]].keeps)
        forgetCallLoans(loc(n), rebind[k].b, Type(), Value(), rebound);
  }
  // A lambda passed for a borrowed reference that writes what it
  // captures stored its closure back: the captured variables are read
  // from it, any value of their types as far as the verifier knows.
  if (out)
    for (size_t k = writesBefore; k < borrowedWrites_.size(); ++k) {
      const BorrowedWrite &w = borrowedWrites_[k];
      if (w.refs.empty())
        continue;
      R c = emitCall(n, sigs_.at(w.unpack), {w.env});
      if (!c)
        return c;
      if (!capturesWritten(n, w.refs, c->value))
        return std::nullopt;
    }
  borrowedWrites_.resize(writesBefore);
  // `(v : borrowed(m) inout mutable vec)`: the new value may hold a loan
  // from the argument passed as `m`, as `push m v x` stores a buffer from
  // `m` in `v`.
  if (out && !contract_ && !ghost_) {
    std::vector<size_t> through = threaded(sig);
    for (size_t k = 0; k < through.size(); ++k) {
      const sema::Param &p = sig.params[through[k]];
      // Not the record itself: its own field, written back into it, is
      // lent from it only through that field's regions (#972).
      if (!p.regions.empty() && rebind[k].b) {
        Lenders from = regionLenders(sig, p.regions, args);
        llvm::erase_if(from,
                       [&](const BindingPtr &x) { return x == rebind[k].b; });
        const Node &to = *args[through[k]];
        if (BindingPtr root; to.kind == NodeKind::Field)
          if (bool element = false; !keepsProgram(
                  to, placeType(*to.kids[0], root, element), to.text, from))
            return std::nullopt;
        lendInto(rebind[k].b, from);
        for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i)
          if (i != through[k] && shareRegion(p, sig.params[i])) {
            viewsOf(rebind[k].b, *args[i]);
            // It may hold a view of what a read-only argument holds, and
            // memory that one it may write, such as an allocator, lent.
            if (rootOf(*args[i]) != rebind[k].b)
              addLenders(rebind[k].b->lenders,
                         sharedWith(sig.params[i], *args[i], p.type,
                                    /*fresh=*/writes(sig.params[i])));
          }
      }
      if (p.lender.empty() || !rebind[k].b)
        continue;
      size_t i = 0;
      while (sig.params[i].name != p.lender)
        ++i;
      Lenders from = lendersOf(*args[i]);
      // One moved in ends there, so the new value holds what it borrows,
      // out of sight.
      if (sema::hasModifier(sig.params[i].modifiers, "moved")) {
        if (!keptOutOfSight(sig, i, *args[i], cat("'", p.name, "'"), from))
          return std::nullopt;
        if (!from.empty()) {
          keepsType(p.type);
          lendInto(rebind[k].b, from);
          markSlicesLent(p.type);
          viewsOf(rebind[k].b, *args[i]);
        }
        continue;
      }
      if (args[i]->kind == NodeKind::Name && args[i]->flags.empty())
        if (BindingPtr x = lookup(args[i]->text))
          addLenders(from, {x});
      if (onlyOwnLoans(from))
        return fail(*args[i], cat("'", p.name, "' of '", sig.name,
                                  "' may borrow from '", p.lender,
                                  "', so this argument must be a named "
                                  "value; bind it with 'let' first"));
      lendInto(rebind[k].b, from);
      markSlicesLent(p.type);
      viewsOf(rebind[k].b, *args[i]);
    }
    // A buffer of slices is not rebound, but its elements may hold the
    // loan all the same (#1716).
    for (size_t k = 0; k < sig.params.size() && k < args.size(); ++k) {
      const sema::Param &p = sig.params[k];
      if (!p.type || !mlir::isa<ArrayType, SliceType>(p.type) || !keepsLoans(p))
        continue;
      BindingPtr b = rootOf(*args[k]);
      if (!b)
        continue;
      Lenders from = regionLenders(sig, p.regions, args);
      for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i) {
        const sema::Param &q = sig.params[i];
        if (i == k || (q.name != p.lender && !shareRegion(p, q)))
          continue;
        viewsOf(b, *args[i]);
        if (q.name != p.lender)
          continue;
        Lenders own = lendersOf(*args[i]);
        // One moved in ends there: the buffer holds what it borrows.
        if (sema::hasModifier(q.modifiers, "moved")) {
          if (!keptOutOfSight(sig, i, *args[i], cat("'", p.name, "'"), own))
            return std::nullopt;
        } else if (BindingPtr x = rootOf(*args[i]))
          addLenders(own, {x});
        addLenders(from, own);
      }
      llvm::erase_if(from, [&](const BindingPtr &x) { return x == b; });
      lendInto(b, from);
      if (!from.empty())
        markSlicesLent(p.type);
    }
    // A callee may store a lent function reference in any argument that it
    // writes and that can hold one: its own parameter does not say that
    // the reference is lent.
    Lenders stored;
    for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i)
      if (const sema::Param &p = sig.params[i];
          !p.spec && holdsLentReferences(p.type))
        addLenders(stored, lendersOf(*args[i]));
    for (size_t i = 0;
         !stored.empty() && i < sig.params.size() && i < args.size(); ++i) {
      const sema::Param &p = sig.params[i];
      if (p.spec || !holdsLentReferences(p.type) ||
          !(sema::hasModifier(p.modifiers, "out") ||
            sema::hasModifier(p.modifiers, "inout")))
        continue;
      const Node *root = args[i];
      while ((root->kind == NodeKind::Field || root->kind == NodeKind::Index) &&
             !root->kids.empty())
        root = root->kids[0].get();
      if (BindingPtr b = root->kind == NodeKind::Name && root->flags.empty()
                             ? lookup(root->text)
                             : nullptr) {
        Lenders from = stored;
        llvm::erase_if(from, [&](const BindingPtr &x) { return x == b; });
        addLenders(b->lenders, from);
      }
    }
  }
  if (out)
    handOnHidden(sig, args, hidden, lenders);
  if (out && !checkTaskLoans(n, sig, args))
    return std::nullopt;
  // Recorded even when empty: a call's result borrows only what its
  // result type says.
  if (out)
    lent_[&n] = std::move(lenders);
  if (out && (!sig.resultLender.empty() || sig.lentFromRegion) &&
      (sema::hasModifier(sig.lentModifiers, "out") ||
       sema::hasModifier(sig.lentModifiers, "inout") ||
       sema::hasModifier(sig.lentModifiers, "mutable"))) {
    writable_.insert(&n);
    // A view of a parameter that the callee only reads is as writable as what
    // it was given, which noteBorrowed says (#2623).
    const bool readOnly = llvm::any_of(sig.params, [&](const sema::Param &p) {
      return (p.name == sig.resultLender ||
              llvm::is_contained(sig.moreLenders, p.name)) &&
             p.regions.empty() && !writes(p) &&
             !sema::hasModifier(p.modifiers, "mutable") &&
             !sema::hasModifier(p.modifiers, "moved");
    });
    if (!readOnly)
      lentToWrite_.insert(out->value);
  }
  return out;
}

// A call of a generic function: the type arguments come from `targs`
// (`f<u8, t = u16>`), then from the arguments whose written types mention
// a type parameter, then from the type the call is expected to have. The
// call goes to the instance for those arguments, `f<u8>`, which is made
// on first use and generated after the current function.
R Gen::genGenericCall(const Node &n, const sema::FuncSig &generic,
                      const Node *targs, const std::vector<const Node *> &args,
                      Type expected,
                      const std::map<std::string, Type> *preBound) {
  if (std::set<std::string> counters = lemmaCounters(generic, args);
      !counters.empty()) {
    R last = std::nullopt;
    for (const std::string &c : counters) {
      std::string saved = std::exchange(costCounter_, c);
      last = genGenericCall(n, generic, targs, args, expected, preBound);
      costCounter_ = saved;
      if (!last)
        return std::nullopt;
    }
    return last;
  }
  const std::vector<std::string> &params = generic.typeParams;
  std::map<std::string, Type> bound;
  std::map<std::string, std::string> named;
  // A lemma's arguments are spec, including those generated early to
  // deduce its type arguments.
  struct GhostScope {
    bool &flag, value;
    ~GhostScope() { flag = value; }
  } ghostScope{ghost_, ghost_};
  if (generic.item && hasFlag(*generic.item, "lemma"))
    ghost_ = true;
  if (!bindTypeArgs(generic, targs, bound, &named))
    return std::nullopt;
  // What a higher-order call deduced from its function arguments.
  if (preBound)
    for (auto &[t, type] : *preBound)
      bound.emplace(t, type);

  std::vector<const Node *> valueParams = valueParamsOf(generic);
  if (args.size() != valueParams.size())
    return fail(n,
                cat("'", generic.name, "' takes ",
                    plural(valueParams.size(), "argument"), ", given ",
                    args.size(), "; partial application is not supported yet"));

  // Arguments whose types mention a type parameter not yet known are
  // generated first, on their own, and their types bind the parameters.
  std::vector<std::optional<TV>> early(args.size());
  Operands made(*this);
  for (size_t i = 0; i < args.size(); ++i) {
    const Node &p = *valueParams[i];
    if (p.kids.empty() || p.kids[0]->kind != NodeKind::Annot)
      return fail(
          p, cat("parameter '", p.text, "' needs a type annotation for now"));
    const Node &annot = *p.kids[0];
    if (sema::isLiteral(annot, types_)) {
      std::optional<std::string> t =
          needLiteral(*args[i], cat("'", p.text, "' of '", generic.source(),
                                    "' takes a string literal"));
      if (!t)
        return std::nullopt;
      bound.emplace(sema::literalParam(p.text), literalType(*t));
      early[i] = textValue(*args[i], *t);
      continue;
    }
    if (!mentionsUnbound(*annot.kids[1], params, bound))
      continue;
    // A spec parameter's argument is specification (ADR 0058), whether
    // it is made here to deduce a type argument or later by genCall.
    bool savedContract = contract_;
    if (p.flags == "spec")
      contract_ = true;
    sema::Param param;
    param.modifiers = annot.kids[0]->text;
    param.spec = p.flags == "spec";
    early[i] = genArgument(*args[i], param, Type());
    notePlaceRead(*args[i]);
    contract_ = savedContract;
    if (!early[i])
      return std::nullopt;
    if (p.flags != "spec")
      made.add(*args[i], *early[i]);
    if (!types_.unify(annot, early[i]->type, params, bound))
      return fail(*args[i], cat("'", p.text, "' cannot have type ",
                                typeName(early[i]->type), " here: ",
                                clashMessage(annot, early[i]->type, bound)));
  }
  if (const Node *retAnnot = retAnnotOf(generic))
    if (expected && !isUnit(expected))
      types_.unify(*retAnnot, expected, params, bound);
  deduceFromConstraints(generic, bound);
  for (const std::string &t : params)
    if (!bound.count(t))
      return fail(n, cat("cannot tell what '", t, "' is in this call of '",
                         generic.name, "'; give it, as in '", generic.name, "<",
                         t, " = u8>'"));
  // `widen`, which boxes a value as a concept (ADR 0046, section 3): the
  // box would hide a @linear value's obligation to be released, and
  // could outlive what a borrowing value lends from.
  if (generic.item && hasFlag(*generic.item, "box_widen"))
    if (auto t = bound.find("t"); t != bound.end()) {
      if (isLinear(t->second))
        return fail(n, cat("a value of the @linear type ", typeName(t->second),
                           " cannot be boxed as a concept: the box would "
                           "hide the obligation to release it (ADR 0046)"));
      if (holdsRegionField(t->second))
        return fail(n, cat("a value of ", typeName(t->second),
                           " borrows, "
                           "and cannot be boxed as a concept: the box "
                           "could outlive its lender (ADR 0046)"));
      if (options_.viewWidens)
        recordViewWiden(generic, t->second, n.loc);
      if (options_.droppedInBoxes &&
          (hasDrop(t->second) || dropsFields(t->second)))
        options_.droppedInBoxes->insert(sema::typeName(t->second));
    }
  // The first run's `widen` of a view that holds its container by loan
  // (ADR 0105, views as boxes): the second's is `borrowed(v)`, and so is
  // this one's box, so that both see the same loans.
  bool lentBox = false;
  if (options_.viewWidens && generic.item &&
      hasFlag(*generic.item, "box_widen") && args.size() == 1)
    if (auto t = bound.find("t"); t != bound.end())
      lentBox = holdsLentField(t->second);
  Choice choice;
  std::optional<std::string> why =
      constraintsUnmet(generic, bound, named, &choice);
  if (!why) {
    sema::FuncSig trialSig = generic;
    trialSig.typeArgs = bound;
    trialSig.result = Type();
    if (!substitute(trialSig, why) && !why)
      return std::nullopt;
  }
  if (options_.explanations && !checking_ &&
      n.loc.line == options_.explainLine) {
    options_.explanations->push_back(
        {n.loc, cat("the call of the generic '", generic.name,
                    "' has 1 "
                    "candidate")});
    options_.explanations->push_back(
        {n.loc, cat("  the generic '", generic.name, "': ",
                    (why ? cat("removed: ", *why) : "viable, and chosen"))});
  }
  if (why)
    return fail(n, *why);
  sema::FuncSig *inst = genericInstance(generic, bound, choice);
  if (!inst)
    return std::nullopt;
  R out = genCall(n, *inst, args, &early);
  if (out && lentBox && !contract_ && !ghost_) {
    const Node &a = *args[0];
    Lenders lenders = lendersOf(a);
    if (a.kind == NodeKind::Name && a.flags.empty())
      if (BindingPtr b = lookup(a.text))
        addLenders(lenders, {b});
    lent_[&n] = std::move(lenders);
  }
  return out;
}

} // namespace pia::irgen
