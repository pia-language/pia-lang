// Gen's methods for layout and casts.
#include "irgen/Gen.h"

namespace pia::irgen {

// The bytes an element of a plain type takes, of which every bit
// pattern is a value: a whole integer type, `u32` or `i32` but not
// `int{0..9}`, or a float. 0 for any other type. A power of two, as
// codegen lays elements out.
uint64_t Gen::plainBytes(Type t) {
  unsigned bits = 0;
  if (auto it = mlir::dyn_cast_or_null<IntType>(t)) {
    unsigned w = it.getStorageWidth();
    llvm::APInt lo = it.getLo().sextOrTrunc(kWidth),
                hi = it.getHi().sextOrTrunc(kWidth);
    bool whole =
        (lo.isZero() && hi == llvm::APInt::getMaxValue(w).zext(kWidth)) ||
        (lo == llvm::APInt::getSignedMinValue(w).sext(kWidth) &&
         hi == llvm::APInt::getSignedMaxValue(w).sext(kWidth));
    if (whole)
      bits = w;
  } else if (auto ft = mlir::dyn_cast_or_null<mlir::FloatType>(t)) {
    bits = ft.getWidth();
  }
  if (bits == 0)
    return 0;
  return llvm::PowerOf2Ceil(std::max(1u, (bits + 7) / 8));
}

// The bytes an element of `t` takes in a buffer, for `cast` and
// `size_of t` in code: a plain type's, or a bool's or a ranged
// integer's, whose storage holds bit patterns that are not values, so a
// cast to them fills the view first. 0 for any other type, such as a
// type parameter's stand-in or a record.
uint64_t Gen::elementBytes(Type t) {
  if (uint64_t n = plainBytes(t))
    return n;
  if (uint64_t n = recordBytes(t))
    return n;
  if (auto rec = mlir::dyn_cast_or_null<RecType>(t))
    if (std::optional<RecLayout> l = recLayout(rec))
      return l->bytes;
  if (t && t == types_.boolType())
    return 1;
  // A cell is as big as what it holds. One that not every bit pattern is a
  // value of would have to be filled first, which is not an atomic write.
  if (auto cell = mlir::dyn_cast_or_null<AtomicType>(t))
    return plainBytes(cell.getElementType());
  if (auto it = mlir::dyn_cast_or_null<IntType>(t))
    return llvm::PowerOf2Ceil(std::max(1u, (it.getStorageWidth() + 7) / 8));
  return 0;
}

// The bytes an element of a record of slices and integers takes in a
// buffer, such as a lease (ADR 0116, step 1): codegen lays a buffer of
// records out as one buffer per field, and a buffer of slices as their
// addresses, then their lengths, so an element takes the sum of its
// fields' sizes, a slice 16 bytes. 0 for any other record. A cast lays
// the fields' buffers out largest first, so each stays aligned
// (ScalarizeRecords' view lowering), and fills every element: an empty
// slice and the integers' defaults, so a buffer of leases from the heap
// starts owning nothing.
//
// `raw` is for an `unsafe view`, which fills nothing: a record there may
// hold function references too, an address each, which a cast could only
// make from nothing.
uint64_t Gen::recordBytes(Type t, bool raw) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt || rt.getFieldTypes().empty())
    return 0;
  uint64_t total = 0;
  for (auto [i, f] : llvm::enumerate(rt.getFieldTypes())) {
    // A spec field (ADR 0058), or a spec-only one such as a lease's
    // owner, takes no bytes.
    if (rt.isSpecField(i) ||
        mlir::isa<UnboundedIntType, RealType, SortType, NamesType>(f))
      continue;
    if (auto s = mlir::dyn_cast<SliceType>(f)) {
      uint64_t b = sliceBytes(s.getElementType());
      if (b == 0)
        return 0;
      total += b;
      continue;
    }
    // A record in a record, such as a variant's payload (a variant that
    // is not recursive is a record of its tag and payloads): codegen
    // lays out its leaves as the outer record's (ScalarizeRecords). One of
    // no fields, such as a lambda that captures nothing, has none.
    if (auto inner = mlir::dyn_cast<RecordType>(f)) {
      if (transforms::holdsNoCode(inner))
        continue;
      uint64_t b = recordBytes(f, raw);
      if (b == 0)
        return 0;
      total += b;
      continue;
    }
    if (auto a = mlir::dyn_cast<ArrayType>(f)) {
      uint64_t b = rowBytes(a);
      if (b == 0)
        return 0;
      total += b;
      continue;
    }
    uint64_t b = raw && mlir::isa<mlir::FunctionType>(f) ? 8 : scalarBytes(f);
    if (b == 0)
      return 0;
    total += b;
  }
  return total;
}

// The bytes a fixed array takes as a field, such as a short string's (#1325):
// codegen keeps a buffer of them as one row per element, its length times its
// element's bytes. One of records is a row for each of their fields (#2631).
// 0 for one of what has no bytes of its own in a row, such as slices.
uint64_t Gen::rowBytes(ArrayType a) {
  Type e = a.getElementType();
  if (auto in = mlir::dyn_cast<ArrayType>(e))
    return a.getLength() * rowBytes(in);
  if (auto rec = mlir::dyn_cast<RecordType>(e))
    return inRows(rec) ? a.getLength() * recordBytes(rec) : 0;
  return a.getLength() * scalarBytes(e);
}

// Whether each field of `rec` that code keeps is a scalar, or an array or a
// record of them, so that an array of `rec` is rows.
bool Gen::inRows(RecordType rec) {
  return llvm::all_of(llvm::enumerate(rec.getFieldTypes()), [&](auto field) {
    Type f = field.value();
    if (rec.isSpecField(field.index()) ||
        mlir::isa<UnboundedIntType, RealType, SortType, NamesType>(f))
      return true;
    if (auto a = mlir::dyn_cast<ArrayType>(f))
      return rowBytes(a) != 0;
    if (auto in = mlir::dyn_cast<RecordType>(f))
      return transforms::holdsNoCode(in) || inRows(in);
    return scalarBytes(f) != 0;
  });
}

// The bytes an element of `t` takes in an `unsafe view`.
uint64_t Gen::rawBytes(Type t) {
  if (uint64_t n = recordBytes(t, /*raw=*/true))
    return n;
  return elementBytes(t);
}

// The bytes a slice field takes in a buffer of records: its address and
// length, 16 bytes, for each field of its elements that code keeps, since
// a slice of records is a slice per field. A slice of plain elements, or
// of a type parameter's stand-in (a record with no fields), which each
// instance makes plain, is one. 0 for a slice of slices.
uint64_t Gen::sliceBytes(Type e) {
  auto er = mlir::dyn_cast<RecordType>(e);
  if (mlir::isa<SliceType>(e))
    return 0;
  if (!er || er.getFieldTypes().empty() || transforms::holdsNoCode(er))
    return 16;
  uint64_t total = 0;
  for (auto [i, f] : llvm::enumerate(er.getFieldTypes())) {
    if (er.isSpecField(i) ||
        mlir::isa<UnboundedIntType, RealType, SortType, NamesType>(f))
      continue;
    if (auto inner = mlir::dyn_cast<RecordType>(f)) {
      if (transforms::holdsNoCode(inner))
        continue;
      uint64_t b = sliceBytes(f);
      if (b == 0)
        return 0;
      total += b;
      continue;
    }
    // A slice field of plain elements, such as a lease's in a string,
    // is a buffer of slices in the slice of records: the address of its
    // addresses, of its lengths, and its length, 24 bytes (#1325).
    if (auto s = mlir::dyn_cast<SliceType>(f)) {
      Type e = s.getElementType();
      if (mlir::isa<SliceType>(e) ||
          (mlir::isa<RecordType>(e) &&
           !mlir::cast<RecordType>(e).getFieldTypes().empty()))
        return 0;
      total += 24;
      continue;
    }
    // An array of records is a buffer of rows for each of their fields.
    if (mlir::isa<ArrayType>(f)) {
      total += 16 * transforms::codeLeaves(f);
      continue;
    }
    if (scalarBytes(f) == 0)
      return 0;
    total += 16;
  }
  return total;
}

// The bytes a scalar field takes in a buffer: an integer's storage, a
// float's width, a bool's byte. 0 for anything else.
uint64_t Gen::scalarBytes(Type f) {
  if (f == types_.boolType())
    return 1;
  if (auto ft = mlir::dyn_cast<mlir::FloatType>(f))
    return ft.getWidth() / 8;
  if (auto it = mlir::dyn_cast<IntType>(f))
    return llvm::PowerOf2Ceil(std::max(1u, (it.getStorageWidth() + 7) / 8));
  return 0;
}

// The alignment a cast's bytes need for a buffer of records: its
// largest field's, a slice's address being a word. A field's own is found the
// same way.
uint64_t Gen::recordAlign(Type t) {
  // A fixed array is aligned as its element is.
  while (auto arr = mlir::dyn_cast<ArrayType>(t))
    t = arr.getElementType();
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt)
    return std::min<uint64_t>(8, std::max<uint64_t>(1, scalarBytes(t)));
  uint64_t a = 1;
  for (auto [i, f] : llvm::enumerate(rt.getFieldTypes())) {
    if (rt.isSpecField(i) ||
        mlir::isa<UnboundedIntType, RealType, SortType, NamesType>(f))
      continue;
    a = std::max<uint64_t>(
        a, mlir::isa<SliceType, mlir::FunctionType>(f) ? 8 : recordAlign(f));
  }
  return a;
}

std::optional<Gen::RecLayout> Gen::recLayout(RecType rec) {
  std::vector<const sema::Ctor *> ctors = types_.ctorsOf(rec);
  if (ctors.empty())
    return std::nullopt;
  llvm::SmallVector<Type> fields{IntType::get(
      &ctx_, llvm::APInt(kWidth, 0), llvm::APInt(kWidth, ctors.size() - 1))};
  for (const sema::Ctor *c : ctors) {
    if (!c->payload)
      continue;
    if (mlir::isa<RecordType>(c->payload))
      transforms::recordLeaves(c->payload, fields);
    else
      fields.push_back(c->payload);
  }
  RecLayout out;
  uint64_t at = 0;
  for (Type f : fields) {
    uint64_t size = 0;
    uint64_t align = 0;
    int64_t fill = 0;
    if (mlir::isa<UnboundedIntType, RealType, SortType, NamesType>(f)) {
      align = 1; // Spec-only: no bytes.
    } else if (f == types_.boolType()) {
      size = align = 1;
    } else if (auto it = mlir::dyn_cast<IntType>(f)) {
      size = align = scalarBytes(f);
      if (!it.contains(llvm::APInt(kWidth, 0)))
        fill = it.getLo().sextOrTrunc(kWidth).getSExtValue();
    } else if (auto ft = mlir::dyn_cast<mlir::FloatType>(f)) {
      size = align = ft.getWidth() / 8;
    } else if (auto sl = mlir::dyn_cast<SliceType>(f)) {
      // An address and a length, so its elements must be one buffer:
      // plain, or a recursive value, not records that split into several.
      Type e = sl.getElementType();
      if (!mlir::isa<IntType, mlir::FloatType, RecType>(e) &&
          e != types_.boolType())
        return std::nullopt;
      size = 16;
      align = 8;
    } else {
      return std::nullopt;
    }
    at = llvm::alignTo(at, align) + size;
    out.align = std::max(out.align, align);
    out.fills.push_back(fill);
  }
  out.bytes = llvm::alignTo(at, out.align);
  return out;
}

// `size_of t` in code: the bytes an element of `t` takes in a buffer, a
// constant. Of a type parameter it is known only at each instance, so a
// generic that asks is proved at each instance.
// A dotted name, `Pia.Mem.Pool.lease`, as one name's text, or "".
// An expression as a counterexample shows it: a call by its function's
// last name, `holds (old s) z`, and its arguments parenthesised where
// they are applications themselves.
std::string Gen::termText(const Node &n, bool nested) {
  switch (n.kind) {
  case NodeKind::Name: {
    // `Pia.Mem.BtreeMap.holds` is `holds`.
    size_t dot = n.text.rfind('.');
    if (dot != std::string::npos && !n.text.empty() &&
        std::isupper(static_cast<unsigned char>(n.text[0])))
      return n.text.substr(dot + 1);
    return n.text;
  }
  case NodeKind::IntLit:
  case NodeKind::BoolLit:
    return n.text;
  case NodeKind::Field:
    if (n.kids.size() != 1)
      return "...";
    // A qualified function, `Pia.Mem.BtreeMap.holds`, is its own name;
    // a field of a value, `s.len`, is the field of the object.
    if (!dottedName(n).empty() && !n.text.empty() &&
        std::isupper(static_cast<unsigned char>(dottedName(n)[0])))
      return n.text;
    return cat(termText(*n.kids[0], true), ".", n.text);
  case NodeKind::Binary: {
    std::string out = cat(termText(*n.kids[0], true), " ", n.text, " ",
                          termText(*n.kids[1], true));
    return nested ? cat("(", out, ")") : out;
  }
  case NodeKind::Index:
    return cat(termText(*n.kids[0], true), ".[", termText(*n.kids[1]), "]");
  case NodeKind::Apply: {
    std::string out;
    for (size_t i = 0; i < n.kids.size(); ++i)
      out += (i ? " " : "") + termText(*n.kids[i], i > 0);
    return nested ? cat("(", out, ")") : out;
  }
  default:
    return "...";
  }
}

std::string Gen::dottedName(const Node &n) {
  if (n.kind == NodeKind::Name)
    return n.text;
  if (n.kind == NodeKind::Field && n.kids.size() == 1) {
    std::string base = dottedName(*n.kids[0]);
    return base.empty() ? base : cat(base, ".", n.text);
  }
  return "";
}

// `size_of (Pia.Mem.Pool.lease (node u64) r)`: an applied type, parsed
// as an application of names, as the type node it spells. Its region
// arguments, which the region pass strips from types but not from
// expressions, name no type and are left out: a size has no region.
syntax::NodePtr Gen::typeNodeOf(const Node &a) {
  if (a.kind == NodeKind::Apply) {
    auto app = syntax::makeNode(NodeKind::TypeApp, a.loc, "");
    for (const auto &k : a.kids) {
      auto arg = typeNodeOf(*k);
      if (!arg)
        return nullptr;
      if (!app->kids.empty() && arg->kind == NodeKind::TypeName) {
        size_t errors = diags_.count();
        bool type = static_cast<bool>(types_.resolve(*arg));
        diags_.truncate(errors);
        if (!type)
          continue;
      }
      app->add(std::move(arg));
    }
    return app;
  }
  std::string name = dottedName(a);
  if (name.empty())
    return nullptr;
  return syntax::makeNode(NodeKind::TypeName, a.loc, name);
}

Type Gen::appliedOperandType(const Node &a) {
  if (a.kind != NodeKind::Apply)
    return {};
  auto app = typeNodeOf(a);
  if (!app)
    return {};
  size_t errors = diags_.count();
  Type t = types_.resolve(*app);
  diags_.truncate(errors);
  return t;
}

R Gen::genSizeOf(const Node &n, Type expected) {
  const Node &a = *n.kids[1];
  Type t = boundOperandType(a);
  if (!t)
    t = appliedOperandType(a);
  if (!t)
    return fail(a, "'size_of' takes a type, as in 'size_of u32'");
  uint64_t bytes = elementBytes(t);
  // Checked over a stand-in, or a record that holds one, such as
  // `Pia.Mem.Pool.lease t r`, the size is a constant of the type that is
  // known only at each instance: the proof over sorts takes it as an
  // unknown, so it holds at every size (#1513).
  if (checking_ && (standIns_.contains(t) || mentionsStandIn(t)))
    return TV{standInSize(loc(n), t), Type(types_.usize())};
  // A record with a function reference, such as a lambda that captured one,
  // is as big as an `unsafe view` has it.
  if (bytes == 0)
    bytes = rawBytes(t);
  // Unit holds nothing, and nor does a lambda that captures nothing.
  auto rec = mlir::dyn_cast<RecordType>(t);
  if (bytes == 0 && !isUnit(t) && !(rec && transforms::holdsNoCode(rec)))
    return fail(a, cat("'size_of ", a.text,
                       "' is known only for integer, "
                       "float and bool types, and at each instance of a type "
                       "parameter"));
  noBytes_ |= bytes == 0 && !contract_ && !ghost_;
  // An instance has it as its generic's proof does, for its caller to convert.
  const bool known = ofInstance(t);
  auto lit = syntax::makeNode(NodeKind::IntLit, n.loc, std::to_string(bytes));
  R v = genInstead(n, std::move(lit),
                   expected && !known ? expected : Type(types_.usize()));
  if (v && v->type == types_.usize())
    saySize(v->value, t);
  return v;
}

// When `have`, a slice's length, is that of `x.[0 .. k * s]`, with `s`
// the same type's unknown size as `size` and the product exact (checked,
// not wrapping), the product and k; else nulls.
std::pair<Value, Value> Gen::countedBytes(Value have, Value size) {
  auto fromIdx = have.getDefiningOp<FromIndexOp>();
  auto len = fromIdx ? fromIdx->getOperand(0).getDefiningOp<LenOp>() : LenOp();
  auto sl = len ? len->getOperand(0).getDefiningOp<SliceOp>() : SliceOp();
  if (!sl)
    return {};
  auto lo = sl.getLo().getDefiningOp<ToIndexOp>();
  auto hi = sl.getHi().getDefiningOp<ToIndexOp>();
  if (!lo || !hi)
    return {};
  auto zero = lo->getOperand(0).getDefiningOp<ConstantOp>();
  if (!zero || !zero.getValue().isZero())
    return {};
  Value product = hi->getOperand(0);
  auto mul = product.getDefiningOp<MulOp>();
  if (!mul || mul.getOverflow() != OverflowMode::proof)
    return {};
  auto sizeCall = size.getDefiningOp<mlir::func::CallOp>();
  auto sameSize = [&](Value v) {
    if (auto k = v.getDefiningOp<ConstantOp>();
        k && k->hasAttr("pia.size_says"))
      return k->getAttr("pia.size_says") ==
             size.getDefiningOp()->getAttr("pia.size_says");
    auto c = v.getDefiningOp<mlir::func::CallOp>();
    return c && sizeCall && c.getCallee() == sizeCall.getCallee();
  };
  if (sameSize(mul.getRhs()))
    return {product, mul.getLhs()};
  if (sameSize(mul.getLhs()))
    return {product, mul.getRhs()};
  return {};
}

// Whether every bit pattern of an element of type `t` is a value of it, so
// that code may write any bytes over one: whole integers, floats, and records
// and fixed arrays of them that say no more of their fields. A type parameter
// may be any type, so a proof over it takes none for granted.
bool Gen::anyBytes(Type t) {
  if (standIns_.contains(t))
    return false;
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return anyBytes(a.getElementType());
  if (auto cell = mlir::dyn_cast<AtomicType>(t))
    return anyBytes(cell.getElementType());
  if (auto rt = mlir::dyn_cast<RecordType>(t))
    return !refined(t) && llvm::all_of(rt.getFieldTypes(),
                                       [&](Type f) { return anyBytes(f); });
  return plainBytes(t) != 0;
}

// A cast that fills its view writes over all of `bytes`, the value of `arg`:
// what they are after it is not known, by any name (#2296). The view is made
// right after this, and holds what it was filled with.
bool Gen::fillsOver(const Node &n, const Node &arg, Value bytes) {
  if (contract_ || ghost_)
    return true;
  Type elem = elementType(bytes.getType());
  const Node *root = &arg;
  while (!root->kids.empty() &&
         (root->kind == NodeKind::Field || root->kind == NodeKind::Index))
    root = root->kids[0].get();
  BindingPtr b = root->kind == NodeKind::Name && root->flags.empty()
                     ? lookup(root->text)
                     : nullptr;
  if (b) {
    if (!notKept(b, arg) || !wroteThrough(arg, b, bytes, elem))
      return false;
    forgetBorrowers(loc(n), b, elem, {}, nullptr, false, bytes);
    forgetViews(loc(n), {b}, elem, bytes);
  }
  auto h = create<contract::HavocOthersOp>(loc(n), bytes, bytes, Value(),
                                           Value(), Value(), Value());
  h->setAttr("pia.written", b_.getUnitAttr());
  h->setAttr("pia.filled", b_.getUnitAttr());
  return true;
}

// Says on a view of a buffer how many elements of the one make an element of
// the other, as the file for the checker has it: the detail of a constant, or
// the name of what stands for a type's unknown size.
void Gen::sayEach(mlir::Operation *view, Value ratio) {
  if (auto k = ratio.getDefiningOp<ConstantOp>()) {
    if (mlir::Attribute of = k->getAttr("pia.size_says"))
      view->setAttr("pia.each_says", of);
    view->setAttr(
        "pia.each",
        b_.getStringAttr(cat("value=", llvm::toString(k.getValue(), 10, true),
                             " : i", k.getValue().getBitWidth())));
  } else if (auto call = ratio.getDefiningOp<mlir::func::CallOp>())
    view->setAttr("pia.each", b_.getStringAttr(call.getCallee()));
}

// `cast b`: the elements of `b` seen as elements of another plain type,
// the slice type the context gives, `let w : [u32] = cast b` (ADR 0100,
// amendment, section 8). Plain types are whole integer types and
// floats, of which every bit pattern is a value, so nothing read
// through the view is outside its type. `b` must hold a whole number of
// the new elements, a goal. Alignment is checked when the cast runs, a
// mask and a compare, since the verifier does not follow addresses:
// memory not aligned for the new elements gives an empty view, so a
// caller tests the view's length, as for a foreign `@length`. The view
// is a loan of `b`, so `b` keeps still while it is live, and what is
// written through it reaches `b`.
R Gen::genCast(const Node &n, Type expected) {
  auto sl = mlir::dyn_cast_or_null<SliceType>(expected);
  auto cell =
      mlir::dyn_cast_or_null<AtomicType>(sl ? sl.getElementType() : Type());
  if (cell && plainBytes(cell.getElementType()) == 0)
    return fail(n, cat("a cast cannot make ", typeName(sl),
                       ", since not every bit pattern is a value of ",
                       typeName(cell.getElementType()),
                       "; use cells of a plain integer type"));
  uint64_t size = sl ? elementBytes(sl.getElementType()) : 0;
  // In a proof over sorts, a cast between bytes and elements of a type
  // that is or holds a stand-in counts its elements by the stand-in's
  // unknown size (standInSize, #1513). Any other cast of one is made at
  // each instance.
  auto abstract = [&](Type t) {
    return checking_ && (standIns_.contains(t) || mentionsStandIn(t));
  };
  bool abstractTo = sl && abstract(sl.getElementType());
  if (abstractTo)
    size = 1;
  if (size == 0)
    return fail(n, "'cast' needs its slice type from the context, a slice "
                   "of integers, floats, bools, records or variants of "
                   "them, as in 'let w : [u32] = cast b'");
  // A bool or a ranged integer has bit patterns that are not values, and
  // the bytes may hold anything, such as another type's elements from a
  // block given back to the heap: the view is filled with the type's
  // default when the cast runs, so every element is a value.
  std::optional<int64_t> fill;
  if (!cell && plainBytes(sl.getElementType()) == 0 &&
      !secretOfPlain(sl.getElementType())) {
    if (auto it = mlir::dyn_cast<IntType>(sl.getElementType()))
      fill = it.contains(llvm::APInt(kWidth, 0))
                 ? 0
                 : it.getLo().sextOrTrunc(kWidth).getSExtValue();
    else
      fill = 0;
  }
  const Node &arg = *n.kids[1];
  R b = genExpr(arg, Type());
  if (!b)
    return b;
  auto bs = mlir::dyn_cast<SliceType>(b->type);
  uint64_t from = bs ? elementBytes(bs.getElementType()) : 0;
  // A view at another type would read a secret's bytes as public ones, or
  // write secrets where public bytes are read. An allocator, whose module is
  // `@trusted`, makes a buffer of secrets from bytes it owns.
  if (bs && !trusted_ && adlModule_.empty() && !contract_ && !ghost_ &&
      (holdsSecret(bs.getElementType()) || holdsSecret(sl.getElementType())))
    return fail(n, cat("a cast from ", typeName(bs), " to ", typeName(sl),
                       " would give one memory both public and secret "
                       "elements, so it is for a @trusted module"));
  // One view would read the memory plainly while another task writes the
  // cells of the other, which is a race that no loan shows.
  if (bs && !trusted_ &&
      (cell != nullptr) != mlir::isa<AtomicType>(bs.getElementType()))
    return fail(n, cat("a cast from ", typeName(bs), " to ", typeName(sl),
                       " can make a data race, since atomic cells may be "
                       "shared and written while the other view is read, so "
                       "it is for a @trusted module"));
  bool abstractFrom = bs && abstract(bs.getElementType());
  if (abstractFrom)
    from = 1;
  if ((abstractTo && (abstractFrom || from != 1)) ||
      (abstractFrom && size != 1)) {
    perInstance_ = cat("a 'cast' of ", typeName(b->type), " to ", typeName(sl),
                       " is made at each instance");
    abstractTo = abstractFrom = false;
  }
  if (from == 0)
    return fail(arg, cat("'cast' views a slice of integers, floats or bools, "
                         "such as '[u8]', found ",
                         typeName(b->type)));
  // A buffer of records of slices and integers is made from bytes and
  // given back as bytes (ADR 0116, step 1): its size is not a power of
  // two, so it is cast to and from '[u8]' only.
  // A recursive variant's element is a struct whose size need not be a
  // power of two either.
  auto toRec = mlir::dyn_cast<RecType>(sl.getElementType());
  std::optional<RecLayout> recLay = toRec ? recLayout(toRec) : std::nullopt;
  // One of secrets of a plain type is laid out as one of that type.
  bool toRecord = (recordBytes(sl.getElementType()) != 0 || recLay) &&
                  !secretOfPlain(sl.getElementType());
  bool fromRecord = (recordBytes(bs.getElementType()) != 0 ||
                     mlir::isa<RecType>(bs.getElementType())) &&
                    !secretOfPlain(bs.getElementType());
  if (!abstractTo && !abstractFrom &&
      ((toRecord && from != 1) || (fromRecord && size != 1)))
    return fail(n, "a buffer of records is cast from bytes and back to "
                   "bytes, '[u8]', as in 'let w : [lease u64] = cast b'");
  if (fill && !contract_ && !ghost_ && !writable(arg))
    return fail(arg, cat("a cast to ", typeName(sl),
                         " fills the view with "
                         "the type's default, since not every bit pattern is "
                         "a value, so the slice must be writable, as an 'out' "
                         "or 'inout' parameter or an allocator's bytes are"));
  Location l = loc(n);
  Type usize = types_.usize();
  auto mode = OverflowModeAttr::get(&ctx_, overflow_);
  Value have = create<FromIndexOp>(
      l, usize, create<LenOp>(l, b_.getIndexType(), b->value));
  std::string what = typeName(sl.getElementType());
  const std::string each = abstractTo ? cat("size_of ", what) : cat(size);
  // Sizes are powers of two, so one divides the other: k old elements
  // make a new one, or one old element makes k new ones.
  Value count, ratio;
  // An instance counts as its generic's proof does.
  const bool byBytes =
      (from == 1) != (size == 1) &&
      ofInstance(from == 1 ? sl.getElementType() : bs.getElementType());
  if (abstractTo || abstractFrom || byBytes) {
    const bool wider = byBytes ? from == 1 : abstractTo;
    Type sized = wider ? sl.getElementType() : bs.getElementType();
    Value s = byBytes ? saySize(counterConst(l, wider ? size : from), sized)
                      : standInSize(l, sized);
    ratio = s;
    // Bytes counted out as k elements, `b.[0 .. k * size_of t]` with an
    // exact product, are k elements: the whole-number goal is that the
    // bytes are the product, and the count is k, so the proof never
    // divides by the unknown size (#1573).
    auto [product, k] =
        wider ? countedBytes(have, s) : std::pair<Value, Value>{};
    if (k) {
      if (!contract_ && !ghost_) {
        auto whole = create<contract::AssertOp>(
            l, cmp(l, CmpPredicate::eq, have, product));
        whole->setAttr("pia.claim", b_.getStringAttr(cat(
                                        "the slice is a whole number of '",
                                        what, "' (", each, " bytes each)")));
      }
      count = k;
    } else if (wider) {
      if (!contract_ && !ghost_) {
        auto whole = create<contract::AssertOp>(
            l, cmp(l, CmpPredicate::eq, create<RemOp>(l, usize, have, s, mode),
                   counterConst(l, 0)));
        whole->setAttr("pia.claim", b_.getStringAttr(cat(
                                        "the slice is a whole number of '",
                                        what, "' (", each, " bytes each)")));
      }
      count = create<DivOp>(l, usize, have, s, mode);
    } else {
      // As below: a slice's bytes fit in the address space.
      auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
      if (!contract_ && !ghost_) {
        llvm::APInt top =
            mlir::cast<IntType>(usize).getHi().zextOrTrunc(kWidth);
        Value most = exactWrap(create<DivOp>(
            l, usize, counterConst(l, top.getZExtValue()), s, wrap));
        derivedAssume(l, cmp(l, CmpPredicate::le, have, most));
      }
      count = exactWrap(create<MulOp>(l, usize, have, s, wrap));
    }
  } else if (from <= size) {
    Value k = ratio = counterConst(l, size / from);
    if (size == 1 && ofInstance(sl.getElementType()))
      saySize(k, sl.getElementType());
    if (!contract_ && !ghost_) {
      auto whole = create<contract::AssertOp>(
          l, cmp(l, CmpPredicate::eq, create<RemOp>(l, usize, have, k, mode),
                 counterConst(l, 0)));
      whole->setAttr("pia.claim",
                     b_.getStringAttr(cat("the slice is a whole number of '",
                                          what, "' (", size, " bytes each)")));
    }
    count = create<DivOp>(l, usize, have, k, mode);
  } else {
    // A slice's bytes fit in the address space, so its length times its
    // element's size is a usize: a fact of memory, not of the program.
    if (!contract_ && !ghost_) {
      llvm::APInt top =
          mlir::cast<IntType>(usize).getHi().zextOrTrunc(kWidth).udiv(
              llvm::APInt(kWidth, from));
      derivedAssume(l, cmp(l, CmpPredicate::le, have,
                           counterConst(l, top.getZExtValue())));
    }
    ratio = counterConst(l, from / size);
    count = create<MulOp>(l, usize, have, ratio, mode);
  }
  Value at = create<FromIndexOp>(
      l, usize, create<AddressOp>(l, b_.getIndexType(), b->value));
  Value cells = toIndex(l, count);
  if (fill && !fillsOver(n, arg, b->value))
    return std::nullopt;
  auto op = create<ViewOp>(l, sl, at, cells);
  // The view covers its source's bytes and no others, so the overlap
  // checks may count it as a span of the source (castSource).
  op->setAttr("pia.within", b_.getUnitAttr());
  sayEach(op, ratio);
  // A record's fields are laid out largest first, each aligned to its
  // own size, at most a word.
  op->setAttr("pia.align",
              b_.getI64IntegerAttr(abstractTo ? 1
                                   : recLay   ? recLay->align
                                   : toRecord ? recordAlign(sl.getElementType())
                                              : size));
  // Elements at least as large as the new ones are aligned for them, so
  // the view is never the empty one that misaligned bytes give.
  if (!abstractTo && !abstractFrom && !toRecord && !fromRecord && from >= size)
    op->setAttr("pia.aligned", b_.getUnitAttr());
  // Records' fields are these bytes only where they lie side by side, which is
  // checked when the cast runs (#2397).
  if (fromRecord && mlir::isa<RecordType>(bs.getElementType()))
    op->setAttr("pia.together", b_.getUnitAttr());
  if (fill) {
    op->setAttr("pia.fill", b_.getI64IntegerAttr(*fill));
    Type elem = sl.getElementType();
    llvm::SmallVector<int64_t> leaves;
    if (mlir::isa<RecordType>(elem) && !abstractTo) {
      leaves = startingLeaves(l, elem);
      if (llvm::any_of(leaves, [](int64_t v) { return v != 0; }))
        op->setAttr("pia.fill_leaves", b_.getDenseI64ArrayAttr(leaves));
    } else if (recLay) {
      // The tag, then the first constructor's payload.
      if (Type payload = types_.ctorsOf(toRec).front()->payload) {
        leaves = startingLeaves(l, payload);
        llvm::copy(leaves, recLay->fills.begin() + 1);
      }
    }
    if (!keepsDefault(l, elem, leaves))
      return std::nullopt;
  }
  // Whoever gets the bytes of a buffer of secrets is an allocator, which
  // lends them again as anything (ADR 0104, section 3).
  if (!contract_ && !ghost_ && isOrHoldsSecret(bs.getElementType()) &&
      !isOrHoldsSecret(sl.getElementType()))
    op->setAttr("pia.erases", b_.getUnitAttr());
  // Each field of a recursive variant's first element, and the size
  // codegen must find its struct to have.
  if (recLay) {
    op->setAttr("pia.fill_fields", b_.getDenseI64ArrayAttr(recLay->fills));
    op->setAttr("pia.elem_bytes", b_.getI64IntegerAttr(recLay->bytes));
  }
  if (!contract_ && !ghost_) {
    // While it is used, nothing may write over it by another name (Views).
    if (!anyBytes(sl.getElementType()))
      op->setAttr("pia.typed", b_.getUnitAttr());
    // A local that only holds a loan from a region, such as bytes from
    // an allocator, is moved into the view, which is then lent from the
    // region: the local cannot be used again, so the two never alias,
    // and the view may outlive the local (ADR 0100, amendment, section
    // 8: `cast` takes the bytes and lends the view).
    BindingPtr own = arg.kind == NodeKind::Name && arg.flags.empty()
                         ? lookup(arg.text)
                         : nullptr;
    // A `mutable` one too, which a fill needs (#1166): once moved, it is
    // not read again, so the view is the only way to its bytes.
    if (own && !own->isParam && !own->lenders.empty() &&
        llvm::all_of(own->lenders,
                     [](const BindingPtr &x) { return x && x->region; })) {
      if (own->loopDepth < loopDepth_)
        return fail(arg, cat("'", arg.text,
                             "' is moved into the view inside "
                             "a loop, so the next iteration would use it after "
                             "the move; bind it inside the loop"));
      moved_[own] =
          Move{arg.loc, "moved into a 'cast'", false, &arg, false, loopDepth_};
      lent_[&n] = own->lenders;
      if (writable(arg)) {
        writable_.insert(&n);
        // The local is gone, but its memory may have another name (Views).
        if (!anyBytes(bs.getElementType()))
          op->setAttr("pia.over_typed", b_.getUnitAttr());
      }
      return TV{op.getResult(), sl};
    }
    // The slice is there again when the view is gone, and whoever reads it
    // counts on its elements being values of their type, so nothing may be
    // written over them as another type (#2277).
    bool keeps = anyBytes(bs.getElementType());
    if (fill && !keeps)
      return fail(arg,
                  cat("a cast to ", typeName(sl),
                      " fills the view with the type's default, which may "
                      "not be a value of ",
                      typeName(bs.getElementType()), ", and '", termText(arg),
                      "' can be read again after it; cast memory that "
                      "nothing else reads, as an allocator does"));
    Lenders lenders = storageOf(arg);
    if (lenders.empty())
      return fail(arg, "'cast' lends its view from the slice, so it must "
                       "be a named value, whose scope the loan can end in; "
                       "bind it with 'let' first");
    lent_[&n] = std::move(lenders);
    if (keeps && writable(arg))
      writable_.insert(&n);
  }
  return TV{op.getResult(), sl};
}

} // namespace pia::irgen
