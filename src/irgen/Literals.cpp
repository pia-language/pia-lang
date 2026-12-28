// String literals as a type of their own (ADR 0145, section 3): what text
// the compiler knows in full, and what may be done with it.
//
// A literal is a `[u8]` whose op carries `pia.literal`, so that its type is
// never seen by anything that lays out or proves a value. `literalText` says
// what text an expression stands for, without generating any code: a joined
// or cut literal leaves nothing of its pieces behind.

#include "irgen/Gen.h"

#include "llvm/Support/SHA256.h"

namespace pia::irgen {

namespace {

constexpr llvm::StringLiteral kLiteral = "pia.literal";

} // namespace

// The text of a value made by `textValue`, or none.
std::optional<std::string> Gen::literalBytes(Value v) {
  mlir::Operation *op = v ? v.getDefiningOp() : nullptr;
  if (!op || !op->hasAttr(kLiteral))
    return std::nullopt;
  if (mlir::isa<EmptyOp>(op))
    return std::string();
  auto data = mlir::cast<SliceOp>(op).getBuffer().getDefiningOp<ConstArrayOp>();
  if (!data)
    return std::nullopt;
  std::string text;
  for (mlir::Attribute a : data.getValues())
    text += static_cast<char>(
        mlir::cast<mlir::IntegerAttr>(a).getValue().getZExtValue());
  return text;
}

// A `[u8]` of all of `text`. It is a literal to what follows unless `plain`,
// as where a `let` says its type is `[u8]`.
R Gen::textValue(const Node &n, llvm::StringRef text, bool plain,
                 mlir::StringAttr label) {
  Type u8 = types_.builtin("u8");
  auto slice = SliceType::get(&ctx_, u8);
  R v;
  if (text.empty()) {
    v = TV{create<EmptyOp>(loc(n), slice).getResult(), slice};
  } else {
    auto arr = ArrayType::get(&ctx_, text.size(), u8);
    Value data = create<ConstArrayOp>(loc(n), arr, byteValues(text), label);
    v = coerce(TV{data, arr}, slice, n);
  }
  if (v && !plain)
    v->value.getDefiningOp()->setAttr(kLiteral, b_.getUnitAttr());
  return v;
}

// The function an application names, when its result is a `literal`.
const sema::FuncSig *Gen::literalFunction(const Node &n) {
  if (n.kind != NodeKind::Apply || n.kids[0]->kind != NodeKind::Name ||
      lookup(n.kids[0]->text))
    return nullptr;
  std::vector<sema::FuncSig *> set = overloadSet(n.kids[0]->text);
  return set.size() == 1 && set[0]->literalResult ? set[0] : nullptr;
}

// The position `n` stands for while compiling, or none.
std::optional<uint64_t> Gen::literalIndex(const Node &n, const Texts *names,
                                          unsigned depth) {
  switch (n.kind) {
  case NodeKind::IntLit: {
    std::optional<sema::IntLiteral> v = sema::parseIntLiteral(n.text);
    if (!v || v->value.isNegative() || v->value.getActiveBits() > 32)
      return std::nullopt;
    return v->value.getZExtValue();
  }
  case NodeKind::Name: {
    BindingPtr b = n.flags.empty() ? lookup(n.text) : nullptr;
    if ((names && names->count(n.text)) || !b || b->isMutable)
      return std::nullopt;
    auto c = b->value.getDefiningOp<ConstantOp>();
    if (!c || !mlir::isa<IntType>(c.getType()))
      return std::nullopt;
    llvm::APInt v = c.getValue();
    if (v.isNegative() || v.getActiveBits() > 32)
      return std::nullopt;
    return v.getZExtValue();
  }
  case NodeKind::Apply: {
    const std::string &f = n.kids[0]->text;
    if (n.kids[0]->kind != NodeKind::Name)
      return std::nullopt;
    if (f == "len" && n.kids.size() == 2) {
      std::optional<std::string> s = literalText(*n.kids[1], names, depth);
      return s ? std::optional<uint64_t>(s->size()) : std::nullopt;
    }
    if ((f != "add" && f != "sub") || n.kids.size() != 3)
      return std::nullopt;
    std::optional<uint64_t> a = literalIndex(*n.kids[1], names, depth);
    std::optional<uint64_t> b = literalIndex(*n.kids[2], names, depth);
    if (!a || !b || (f == "sub" && *a < *b))
      return std::nullopt;
    return f == "add" ? *a + *b : *a - *b;
  }
  default:
    return std::nullopt;
  }
}

// The text `n` stands for when it is a literal: one as written, a name for
// one, two joined with `++`, a cut whose bounds are known, or what a function
// whose result is a `literal` makes of its arguments. `names` holds that
// function's parameters while its body is read, and nothing else of the
// caller's is in scope there.
std::optional<std::string> Gen::literalText(const Node &n, const Texts *names,
                                            unsigned depth) {
  if (depth > 64)
    return std::nullopt;
  switch (n.kind) {
  case NodeKind::StringLit:
    return syntax::stringValue(n.text);
  case NodeKind::Name: {
    if (names)
      if (auto t = names->find(n.text); t != names->end())
        return t->second;
    if (BindingPtr b = n.flags.empty() ? lookup(n.text) : nullptr)
      return b->isMutable ? std::nullopt : literalBytes(b->value);
    if (auto t = texts_.find(n.text); t != texts_.end())
      return t->second.plain ? std::nullopt
                             : std::optional<std::string>(t->second.text);
    return std::nullopt;
  }
  case NodeKind::Index: {
    const Node &range = *n.kids[1];
    if (range.kind != NodeKind::Range)
      return std::nullopt;
    std::optional<std::string> s = literalText(*n.kids[0], names, depth + 1);
    if (!s)
      return std::nullopt;
    auto end = [&](const Node &e, uint64_t missing) {
      return e.kind == NodeKind::None ? std::optional<uint64_t>(missing)
                                      : literalIndex(e, names, depth + 1);
    };
    std::optional<uint64_t> lo = end(*range.kids[0], 0);
    std::optional<uint64_t> hi = end(*range.kids[1], s->size());
    // One out of bounds is left to the verifier, which says so.
    if (!lo || !hi || *lo > *hi || *hi > s->size())
      return std::nullopt;
    return s->substr(*lo, *hi - *lo);
  }
  case NodeKind::Apply: {
    const Node &f = *n.kids[0];
    if (f.kind != NodeKind::Name)
      return std::nullopt;
    if (f.text == "join_literals" && n.kids.size() == 3) {
      std::optional<std::string> a = literalText(*n.kids[1], names, depth + 1);
      std::optional<std::string> b =
          a ? literalText(*n.kids[2], names, depth + 1) : std::nullopt;
      return b ? std::optional<std::string>(*a + *b) : std::nullopt;
    }
    const sema::FuncSig *fn = literalFunction(n);
    if (!fn || !hasBody(*fn->item))
      return std::nullopt;
    std::vector<const Node *> params = valueParamsOf(*fn);
    std::vector<const Node *> args;
    for (const NodePtr &k : llvm::drop_begin(n.kids))
      if (k->kind != NodeKind::Unit)
        args.push_back(k.get());
    if (params.size() != args.size())
      return std::nullopt;
    Texts inside;
    for (size_t i = 0; i < args.size(); ++i) {
      std::optional<std::string> t = literalText(*args[i], names, depth + 1);
      if (!t)
        return std::nullopt;
      inside[params[i]->text] = std::move(*t);
    }
    // The caller's names mean nothing in there.
    auto scopes = std::exchange(scopes_, {});
    pushScope();
    std::optional<std::string> out =
        literalText(*fn->item->kids[3], &inside, depth + 1);
    scopes_ = std::move(scopes);
    return out;
  }
  default:
    return std::nullopt;
  }
}

// The part of `n` that keeps it from being a literal, to report it at.
const Node &Gen::notLiteral(const Node &n) {
  if (n.kind == NodeKind::Apply && n.kids[0]->kind == NodeKind::Name) {
    if (n.kids[0]->text == "join_literals" || literalFunction(n)) {
      for (size_t i = 1; i < n.kids.size(); ++i)
        if (n.kids[i]->kind != NodeKind::Unit && !literalText(*n.kids[i]))
          return notLiteral(*n.kids[i]);
    }
  }
  return n;
}

// `n` as a literal, where only one will do: `what` says where.
std::optional<std::string> Gen::needLiteral(const Node &n,
                                            const std::string &what) {
  std::optional<std::string> t = literalText(n);
  if (t)
    return t;
  const Node &at = notLiteral(n);
  std::string why = "this text is known only when the program runs";
  if (const sema::FuncSig *f = literalFunction(at))
    why = cat("the body of '", f->source(), "' is not made of literals alone");
  else if (at.kind == NodeKind::Index && at.kids[1]->kind == NodeKind::Range)
    if (std::optional<std::string> whole = literalText(*at.kids[0]))
      why = cat("this is a cut of ", plural(whole->size(), "byte"),
                " whose bounds are not known here to be within them");
  fail(at, cat(what, ", but ", why));
  return t;
}

// What an instance is called for a literal argument: a readable part of it,
// and a hash that tells it from any other. The text itself may hold what a
// name may not.
std::string Gen::literalKey(llvm::StringRef text) {
  std::string key;
  for (char c : text.take_front(24))
    key += llvm::isAlnum(c) ? c : '_';
  std::array<uint8_t, 32> hash =
      llvm::SHA256::hash(llvm::arrayRefFromStringRef(text));
  return cat(key, "'",
             llvm::toHex(llvm::ArrayRef<uint8_t>(hash).take_front(6), true));
}

// A literal as the argument of a function's `literal` parameter: a tuple of
// each byte's one-value integer type, as a shape is of its extents.
Type Gen::literalType(llvm::StringRef text) {
  llvm::SmallVector<Type> bytes;
  for (unsigned char c : text.bytes()) {
    llvm::APInt v(kWidth, c);
    bytes.push_back(IntType::get(&ctx_, v, v));
  }
  return mlir::TupleType::get(&ctx_, bytes);
}

// Binds a `literal` parameter to its text, in the instance made for it.
bool Gen::bindLiteral(const sema::FuncSig &sig, const sema::Param &p) {
  auto t = sig.typeArgs.find(sema::literalParam(p.name));
  if (!p.literal || t == sig.typeArgs.end())
    return false;
  R text = textValue(*sig.item, textOf(t->second));
  bind(p.name, text->value, p.type, false);
  return true;
}

std::string Gen::textOf(Type literal) {
  std::string text;
  for (Type t : mlir::cast<mlir::TupleType>(literal).getTypes())
    text += static_cast<char>(
        mlir::cast<IntType>(t).getLo().getLoBits(8).getZExtValue());
  return text;
}

} // namespace pia::irgen
