// Gen's methods for lowerings, externs and boxes' operations.
#include "irgen/Gen.h"

#include "verify/Varying.h"

namespace pia::irgen {

// The `@lower` of `t`'s record type (ADR 0074, section 3), or null.
const sema::TypeResolver::TypeLowering *Gen::typeLowering(Type t) const {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  return rt ? types_.lowering(rt.getName().str()) : nullptr;
}

// Whether codegen can hand `t` to MLIR text as one value: an integer, a
// bool, a float, a function's address, or a buffer of numbers, which is one
// memref, or a record whose type has `@lower`, which is a view of its buffer.
// Any other record becomes its fields and a buffer of records one buffer per
// field, so neither has a single value to splice.
bool Gen::spliceable(Type t) {
  // A distinct arrow type is a record of the reference alone.
  if (auto r = mlir::dyn_cast<RecordType>(t);
      r && r.getFieldTypes().size() == 1 &&
      mlir::isa<mlir::FunctionType>(r.getFieldTypes().front()))
    return true;
  if (typeLowering(t) || mlir::isa<mlir::FunctionType>(t) ||
      types_.borrowedArrow(t))
    return true;
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    t = a.getElementType();
  else if (auto s = mlir::dyn_cast<SliceType>(t))
    t = s.getElementType();
  return mlir::isa<IntType>(t) || isBool(t) || mlir::isa<mlir::FloatType>(t);
}

// Checks `@lower` on `fn` and marks it for codegen: the MLIR text, with
// escapes decoded, as `pia.lower`, the attribute's location as
// `pia.lower_at` (file:line:col), and each parameter's name as the argument
// attribute `pia.lower_name`, which the signature rewrites before codegen
// keep with the argument. Outside a @trusted file, `pia.lower_proved`
// says the lowering must be proved to refine the contract, since only a
// @trusted file may have a trusted item (ADR 0065, section 3). The body
// stays: the verifier proves it, and it is what `--lower=off` and the
// REPL run.
bool Gen::markLowering(const Node &attr, const sema::FuncSig &sig,
                       mlir::func::FuncOp fn, bool isExtern) {
  const std::string &name = sig.source();
  if (ghost_) {
    fail(attr, "@lower applies only to a function that runs, not to a "
               "spec function, a lemma or an axiom");
    return false;
  }
  if (isExtern) {
    fail(attr, "a lowered function keeps its Pia body, which is its "
               "specification and its fallback; a foreign function with "
               "no body stays '= extern \"symbol\"' (ADR 0065)");
    return false;
  }
  // A generic function's definition comes into an importer with its
  // @lower, which its own module, marked @trusted, already declared; its
  // instances here are trusted items of this program's report too, and
  // need no proof here.
  bool importedDefinition = false;
  if (sig.item)
    for (llvm::StringRef w : llvm::split(llvm::StringRef(sig.item->flags), ' '))
      if (w.starts_with("from:"))
        importedDefinition = true;
  const sema::TypeResolver::TypeLowering *resultLowering =
      sig.result ? typeLowering(sig.result) : nullptr;
  if (resultLowering && !resultLowering->vector)
    resultLowering = nullptr;
  if (sig.result && !isUnit(sig.result) && !mlir::isa<IntType>(sig.result) &&
      !isBool(sig.result) && !mlir::isa<mlir::FloatType>(sig.result) &&
      !typeLowering(sig.result)) {
    fail(attr, cat("a lowered function returns unit, an integer, a float, a "
                   "bool or a value of a type with @lower; '",
                   name, "' returns ", typeName(sig.result)));
    return false;
  }
  bool definesResult = false;
  std::string text = syntax::stringValue(attr.kids[0]->text);
  auto isNameChar = [](char c) {
    return std::isalnum(static_cast<unsigned char>(c)) || c == '_' || c == '\'';
  };
  for (size_t i = 0; i < text.size(); ++i) {
    if (text[i] != '$')
      continue;
    size_t end = i + 1;
    while (end < text.size() && isNameChar(text[end]))
      ++end;
    std::string splice = text.substr(i + 1, end - i - 1);
    if (splice.empty() || std::isdigit(static_cast<unsigned char>(splice[0]))) {
      fail(attr, "a '$' in @lower starts a splice: '$name' is the value of "
                 "the parameter 'name', and '$name.type' its MLIR type");
      return false;
    }
    // `$result` is the lowering's value (ADR 0078, section 2), which
    // codegen returns.
    if (splice == "result") {
      if (!sig.result || isUnit(sig.result)) {
        fail(attr, cat("@lower splices '$result', the value of a function "
                       "that returns one; '",
                       name, "' returns unit"));
        return false;
      }
      definesResult = true;
      i = end - 1;
      continue;
    }
    auto p = llvm::find_if(
        sig.params, [&](const sema::Param &q) { return q.name == splice; });
    if (p == sig.params.end()) {
      std::string names;
      for (const sema::Param &q : sig.params)
        names += cat((names.empty() ? "'" : ", '"), q.name, "'");
      fail(attr, cat("@lower splices '$", splice, "', but '", name,
                     "' has no parameter '", splice, "'",
                     (names.empty() ? std::string(" (it has none)")
                                    : cat("; its parameters are ", names))));
      return false;
    }
    if (p->spec) {
      fail(attr, cat("@lower splices '$", splice,
                     "', a spec parameter, which "
                     "code does not have (ADR 0058)"));
      return false;
    }
    if (!spliceable(p->type)) {
      fail(attr,
           cat("@lower splices '$", splice, "', of type ", typeName(p->type),
               "; a splice is an integer, a bool, a float, a "
               "buffer of them, a function reference, or a value of a "
               "type with @lower"));
      return false;
    }
    i = end - 1;
  }
  // An `out` or `inout` record is returned with its new value, which
  // MLIR text has no way to give. A lowered type whose elements are a
  // slice is the exception: the lowering writes through the loan, and
  // the record itself, the slice, comes back as it went in.
  std::vector<size_t> through = threaded(sig);
  for (size_t i : through) {
    const sema::Param &p = sig.params[i];
    const sema::TypeResolver::TypeLowering *tl = typeLowering(p.type);
    if (!tl) {
      fail(attr, cat("'", p.name, "' is '",
                     (sema::hasModifier(p.modifiers, "out") ? "out" : "inout"),
                     "', so '", name,
                     "' returns its new value, which a lowering cannot "
                     "give; an 'out' or 'inout' parameter of a lowered "
                     "function is a buffer, or a value of a type with "
                     "@lower whose elements are a slice"));
      return false;
    }
    auto rt = mlir::cast<RecordType>(p.type);
    if (tl->vector) {
      fail(attr, cat("'", p.name, "' is '",
                     (sema::hasModifier(p.modifiers, "out") ? "out" : "inout"),
                     "', but ", typeName(p.type),
                     " lowers to a vector, which is a value: return it, "
                     "as in '$result = ...' (ADR 0087)"));
      return false;
    }
    if (!mlir::isa<SliceType>(rt.getFieldTypes()[tl->fieldIndex])) {
      fail(attr, cat("'", p.name, "' is '",
                     (sema::hasModifier(p.modifiers, "out") ? "out" : "inout"),
                     "', but the elements of ", typeName(p.type),
                     " are an array, which is part of the value and is "
                     "copied back; give it a slice field, as in "
                     "'data : borrowed(r) mutable [t]', for the lowering "
                     "to write through"));
      return false;
    }
  }
  if (!through.empty() && sig.result && !isUnit(sig.result)) {
    fail(attr, cat("a lowered function with an 'out' or 'inout' value of a "
                   "lowered type returns unit, for now; '",
                   name, "' returns ", typeName(sig.result)));
    return false;
  }
  // A value of a lowered type is returned in its destination, a `moved
  // mutable` parameter of the same type, which the caller gave up and
  // the lowering writes in place (ADR 0074, section 4). A vector is the
  // exception: it is a value, returned whole (ADR 0087).
  std::optional<size_t> dest;
  if (const sema::TypeResolver::TypeLowering *rl =
          sig.result ? typeLowering(sig.result) : nullptr;
      rl && !rl->vector) {
    for (size_t i = 0; i < sig.params.size(); ++i) {
      const sema::Param &p = sig.params[i];
      if (p.type != sig.result || !sema::hasModifier(p.modifiers, "moved") ||
          !sema::hasModifier(p.modifiers, "mutable"))
        continue;
      if (dest) {
        fail(attr, cat("'", name, "' has two 'moved mutable' parameters of ",
                       typeName(sig.result),
                       ", so its lowering has no one destination for its "
                       "result"));
        return false;
      }
      dest = i;
    }
    if (!dest) {
      fail(attr, cat("'", name, "' returns ", typeName(sig.result),
                     ", which a lowering writes into its destination, a "
                     "'moved mutable' parameter of that type; '",
                     name, "' has none (ADR 0074, section 4)"));
      return false;
    }
    auto rt = mlir::cast<RecordType>(sig.result);
    if (!mlir::isa<SliceType>(rt.getFieldTypes()[rl->fieldIndex])) {
      fail(attr, cat("the elements of ", typeName(sig.result),
                     " are an array, which is part of the value and is "
                     "copied; give it a slice field, as in 'data : "
                     "borrowed(r) mutable [t]', for the lowering to write "
                     "its destination in place"));
      return false;
    }
    if (rl->tensor && !definesResult) {
      fail(attr, cat("'", name, "' returns a tensor, ", typeName(sig.result),
                     ", so its lowering gives it as '$result', which "
                     "codegen writes into '",
                     sig.params[*dest].name, "' (ADR 0074, section 4)"));
      return false;
    }
    if (!rl->tensor && definesResult) {
      fail(attr,
           cat("'", name, "' returns a memref, ", typeName(sig.result),
               ", which its lowering writes "
               "through '$",
               sig.params[*dest].name, "' rather than giving it as '$result'"));
      return false;
    }
  }
  fn->setAttr("pia.lower", b_.getStringAttr(text));
  // As text: the printed IR leaves locations out, so a location attribute
  // would print as an alias nothing defines.
  fn->setAttr("pia.lower_at",
              b_.getStringAttr(
                  cat(file_.str(), ":", attr.loc.line, ":", attr.loc.column)));
  if (!trusted_ && !importedDefinition)
    fn->setAttr("pia.lower_proved", b_.getUnitAttr());
  // The function's `@fp` licence covers the float ops of its lowering as
  // it covers those of its body (ADR 0012): codegen puts it on them, and
  // the vectoriser reads it to decide whether a contraction may fuse.
  if (fpFlags_ != mlir::arith::FastMathFlags::none)
    fn->setAttr("pia.lower_fp",
                mlir::arith::FastMathFlagsAttr::get(b_.getContext(), fpFlags_));
  for (size_t i = 0; i < sig.params.size(); ++i) {
    fn.setArgAttr(i, "pia.lower_name", b_.getStringAttr(sig.params[i].name));
    if (mlir::DictionaryAttr access = loweringAccess(sig.params[i]))
      fn.setArgAttr(i, "pia.lower_access", access);
    if (llvm::is_contained(through, i))
      fn.setArgAttr(i, "pia.lower_threaded", b_.getUnitAttr());
    if (dest == i)
      fn.setArgAttr(i, "pia.lower_dest", b_.getUnitAttr());
    if (const sema::TypeResolver::TypeLowering *tl =
            typeLowering(sig.params[i].type))
      if (!markTypeLowering(sig.params[i], *tl, fn, i))
        return false;
  }
  // A vector result (ADR 0087) is stored into the buffer codegen gives
  // a record result.
  if (resultLowering)
    fn->setAttr("pia.lower_result_view",
                loweringView(sig.result, *resultLowering));
  return true;
}

// How the meaning of a lowering's ops names parameter `p`'s elements in
// Pia (ADR 0065, section 3): `path`, the expression that indexes them,
// `a` for a buffer or `a.data` for a value of a lowered type, and
// `element`, their type. A scalar has `scalar`. Null for a parameter
// whose elements are not integers, which no meaning reads.
mlir::DictionaryAttr Gen::loweringAccess(const sema::Param &p) {
  std::string path = p.name;
  Type elems = p.type;
  bool scalar = mlir::isa<IntType>(p.type);
  if (const sema::TypeResolver::TypeLowering *tl = typeLowering(p.type)) {
    path += cat(".", tl->field);
    elems = mlir::cast<RecordType>(p.type).getFieldTypes()[tl->fieldIndex];
  }
  if (auto a = mlir::dyn_cast<ArrayType>(elems))
    elems = a.getElementType();
  else if (auto sl = mlir::dyn_cast<SliceType>(elems))
    elems = sl.getElementType();
  else if (!scalar)
    return {};
  if (!mlir::isa<IntType>(elems))
    return {};
  llvm::SmallVector<mlir::NamedAttribute> d{
      b_.getNamedAttr("path", b_.getStringAttr(path)),
      b_.getNamedAttr("element", b_.getStringAttr(typeName(elems)))};
  if (scalar)
    d.push_back(b_.getNamedAttr("scalar", b_.getUnitAttr()));
  return b_.getDictionaryAttr(d);
}

// What codegen needs to make a value of a lowered type from its buffer:
// the field, its shape, whether it is a vector, and how to name it.
mlir::DictionaryAttr
Gen::loweringView(Type t, const sema::TypeResolver::TypeLowering &tl) {
  auto rt = mlir::cast<RecordType>(t);
  llvm::SmallVector<mlir::NamedAttribute> view{
      b_.getNamedAttr("field", b_.getI64IntegerAttr(tl.fieldIndex)),
      b_.getNamedAttr("shape", b_.getDenseI64ArrayAttr(tl.extents)),
      b_.getNamedAttr("type", b_.getStringAttr(rt.getName())),
      b_.getNamedAttr("text", b_.getStringAttr(tl.text)),
      b_.getNamedAttr("at", b_.getStringAttr(cat(file_.str(), ":", tl.at.line,
                                                 ":", tl.at.column)))};
  if (!tl.element.empty())
    view.push_back(b_.getNamedAttr("element", b_.getStringAttr(tl.element)));
  if (tl.vector)
    view.push_back(b_.getNamedAttr("vector", b_.getUnitAttr()));
  if (tl.tensor)
    view.push_back(b_.getNamedAttr("tensor", b_.getUnitAttr()));
  return b_.getDictionaryAttr(view);
}

// Marks argument `i`, a value of a lowered type, with the view codegen
// makes of its buffer, `pia.lower_view`, which ScalarizeRecords moves to
// the buffer's own argument. A slice's length is not in its type, so
// the body proves it matches the view, from the type's invariant.
bool Gen::markTypeLowering(const sema::Param &p,
                           const sema::TypeResolver::TypeLowering &tl,
                           mlir::func::FuncOp fn, unsigned i) {
  auto rt = mlir::cast<RecordType>(p.type);
  fn.setArgAttr(i, "pia.lower_view", loweringView(p.type, tl));
  if (!mlir::isa<SliceType>(rt.getFieldTypes()[tl.fieldIndex]))
    return true;
  BindingPtr b = lookup(p.name);
  if (!b)
    return true;
  uint64_t count = 1;
  for (int64_t e : tl.extents)
    count *= static_cast<uint64_t>(e);
  Location l = loc(p.loc);
  Type ft = rt.getFieldTypes()[tl.fieldIndex];
  Value buf = create<FieldOp>(l, ft, b->value, b_.getStringAttr(tl.field));
  Value n = create<FromIndexOp>(l, types_.usize(),
                                create<LenOp>(l, b_.getIndexType(), buf));
  auto a = create<contract::AssertOp>(
      l, cmp(l, CmpPredicate::eq, n, counterConst(l, count)));
  a->setAttr("pia.claim",
             b_.getStringAttr(cat("'", p.name, ".", tl.field, "' holds ", count,
                                  " elements, as the @lower of ",
                                  typeName(p.type), " views it")));
  return true;
}

// Whether `body` is `extern "symbol"`, and the symbol.
bool Gen::externSymbol(const Node &body, std::string &symbol) {
  if (body.kind != NodeKind::Apply || body.kids.size() != 2)
    return false;
  const Node &f = *body.kids[0], &s = *body.kids[1];
  if (f.kind != NodeKind::Name || f.text != "extern" || !f.flags.empty() ||
      s.kind != NodeKind::StringLit)
    return false;
  symbol = s.text;
  if (symbol.size() >= 2 && symbol.front() == '"' && symbol.back() == '"')
    symbol = symbol.substr(1, symbol.size() - 2);
  return true;
}

bool Gen::foreignType(Type t) {
  if (mlir::isa<IntType>(t) || isBool(t) || isFloat(t))
    return true;
  // A function reference of a distinct arrow type is a C function
  // pointer (ADR 0071, step 3): C calls back through it, or gives one.
  if (arrowField(t))
    return true;
  // An `option` of one is C's nullable function pointer.
  if (oneAddressTag(t))
    return true;
  if (mlir::isa<ArrayType, SliceType>(t))
    return mlir::isa<IntType>(elementType(t)) || isFloat(elementType(t));
  return false;
}

// Whether a foreign function's parameter is a list of C strings: a slice
// of byte slices the function only reads, which C gets as an array of
// their addresses with `NULL` after the last, as `execve` takes argv.
bool Gen::isStringList(const sema::Param &p) {
  auto list = mlir::dyn_cast<SliceType>(p.type);
  auto text =
      list ? mlir::dyn_cast<SliceType>(list.getElementType()) : SliceType();
  auto byte = text ? mlir::dyn_cast<IntType>(text.getElementType()) : IntType();
  return byte && byte.getLo() == 0 && byte.getHi() == 255 &&
         p.modifiers.find("mutable") == std::string::npos &&
         p.modifiers.find("out") == std::string::npos &&
         p.modifiers.find("moved") == std::string::npos;
}

// The payload of the constructor that holds the reference in an
// `option` of one, from the variant down to the reference: each record
// type and the name of its one field.
std::vector<std::pair<Type, std::string>> Gen::oneAddressPath(Type t) {
  std::vector<std::pair<Type, std::string>> path;
  unsigned some = *oneAddressTag(t);
  for (const sema::Ctor *c : types_.ctorsOf(t))
    if (c->tag == some)
      path.emplace_back(t, c->name);
  Type leaf = mlir::cast<RecordType>(t).getFieldTypes()[1];
  while (auto r = mlir::dyn_cast<RecordType>(leaf)) {
    path.emplace_back(r, r.getFieldNames()[0].str());
    leaf = r.getFieldTypes()[0];
  }
  return path;
}

// A C variadic function's arguments after its named ones are promoted
// by C: integers narrower than an int and bools become an int, which
// the callee reads with va_arg. Pia does not promote silently, so those
// types are errors, and the declaration says the type C reads
// (ADR 0051, section 6).
bool Gen::checkVariadic(const sema::FuncSig &sig) {
  if (*variadic_ > sig.params.size()) {
    fail(*variadicNode_, cat("@variadic(", *variadic_,
                             ") names more parameters than the "
                             "declaration has"));
    return false;
  }
  std::vector<size_t> addresses = threaded(sig);
  for (size_t i = *variadic_; i < sig.params.size(); ++i) {
    const sema::Param &p = sig.params[i];
    // A buffer or an `inout` scalar is an address, which C does not
    // promote.
    if (mlir::isa<ArrayType, SliceType>(p.type) ||
        llvm::is_contained(addresses, i))
      continue;
    // C promotes a float to a double, which f64 is.
    if (p.type.isF64())
      continue;
    if (p.type.isF32()) {
      diags_.error(p.loc, cat("'", p.name,
                              "' is a variadic argument of a C "
                              "function, which C promotes to double, so it "
                              "must be an f64, not an f32"));
      return false;
    }
    auto it = mlir::dyn_cast<IntType>(p.type);
    if (it && it.getStorageWidth() >= 32)
      continue;
    diags_.error(p.loc, cat("'", p.name,
                            "' is a variadic argument of a C "
                            "function, which C promotes to int, so it must be "
                            "an integer of 32 bits or more, or a buffer: give "
                            "it the type the function reads, such as i32 or "
                            "u32, instead of ",
                            typeName(p.type)));
    return false;
  }
  return true;
}

// An extern's body: the C call, with the parameters as its arguments.
R Gen::genForeign(const Node &body, const std::string &symbol,
                  const sema::FuncSig &sig, Block *entry) {
  if (symbol.empty() || !llvm::all_of(symbol, [](char c) {
        return std::isalnum(static_cast<unsigned char>(c)) || c == '_';
      }))
    return fail(*body.kids[1], "a C symbol is letters, digits and '_'");
  if (length_)
    return genForeignSlice(body, symbol, sig, entry);
  for (const sema::Param &p : sig.params)
    if (!foreignType(p.type) && !isStringList(p)) {
      diags_.error(p.loc, cat("a foreign function takes integers, floats, "
                              "bools, buffers of integers or floats and "
                              "read-only lists of strings, '[[u8]]', for "
                              "now, but '",
                              p.name, "' has type ", typeName(p.type)));
      return std::nullopt;
    }
  if (!sig.result || !(isUnit(sig.result) || mlir::isa<IntType>(sig.result) ||
                       isBool(sig.result) || isFloat(sig.result) ||
                       arrowField(sig.result) || oneAddressTag(sig.result)))
    return fail(body, "a foreign function returns unit, an integer, a "
                      "float, a bool, a function reference of a distinct "
                      "arrow type or an 'option' of one for now");
  if (variadic_ && !checkVariadic(sig))
    return std::nullopt;
  if (deref_ && !mlir::isa<IntType>(sig.result))
    return fail(*deref_, "@deref reads an integer through the pointer C "
                         "returns, so the result must be an integer");
  Location l = loc(body);
  llvm::SmallVector<Type> results;
  if (!isUnit(sig.result))
    results.push_back(foreignRaw(sig.result));
  llvm::SmallVector<Value> args;
  llvm::SmallVector<int64_t> stringLists;
  for (auto [i, p] : llvm::enumerate(sig.params))
    if (isStringList(p))
      stringLists.push_back(int64_t(i));
  for (Value a : entry->getArguments()) {
    // C may call what it is given.
    if (arrowField(a.getType()) || oneAddressTag(a.getType()))
      noteReenters();
    args.push_back(toForeign(l, a));
  }
  std::vector<size_t> inout = threaded(sig);
  for (size_t i : inout)
    results.push_back(args[i].getType());
  auto op = create<ForeignOp>(l, results, b_.getStringAttr(symbol), args);
  if (!stringLists.empty())
    op->setAttr("pia.string_lists", b_.getDenseI64ArrayAttr(stringLists));
  if (stackNode_)
    op->setAttr("pia.stack_extern", b_.getI64IntegerAttr(stack_));
  if (variadic_)
    op->setAttr("pia.variadic", b_.getI64IntegerAttr(*variadic_));
  if (deref_)
    op->setAttr("pia.deref", b_.getUnitAttr());
  if (serial_)
    op->setAttr("pia.serial", b_.getUnitAttr());
  bindForeignInout(l, op, inout, inout, sig);
  if (isUnit(sig.result))
    return unit();
  return TV{fromForeign(l, op.getResult(0), sig.result), sig.result};
}

// The type C sees a value of type `t` as. A distinct arrow type's
// reference, its one field, is the function pointer it is, and an
// `option` of one is a pointer that may be `NULL`.
Type Gen::foreignRaw(Type t) {
  if (arrowField(t))
    return mlir::cast<RecordType>(t).getFieldTypes()[0];
  if (oneAddressTag(t)) {
    auto [last, field] = oneAddressPath(t).back();
    auto lr = mlir::cast<RecordType>(last);
    return lr.getFieldTypes()[*lr.fieldIndex(field)];
  }
  return t;
}

// `a` as C sees it.
Value Gen::toForeign(Location l, Value a) {
  Type t = a.getType();
  if (std::optional<std::string> f = arrowField(t))
    return create<FieldOp>(l, foreignRaw(t), a, b_.getStringAttr(*f));
  if (std::optional<unsigned> some = oneAddressTag(t)) {
    auto rt = mlir::cast<RecordType>(t);
    Value tag =
        create<FieldOp>(l, rt.getFieldTypes()[0], a, b_.getStringAttr("tag"));
    Value ref = a;
    for (auto &[rec, field] : oneAddressPath(t)) {
      auto r = mlir::cast<RecordType>(rec);
      ref = create<FieldOp>(l, r.getFieldTypes()[*r.fieldIndex(field)], ref,
                            b_.getStringAttr(field));
    }
    return create<ToOneAddressOp>(l, foreignRaw(t), tag, ref,
                                  b_.getI64IntegerAttr(*some));
  }
  return a;
}

// `v`, which C gave, as a value of type `t`.
Value Gen::fromForeign(Location l, Value v, Type t) {
  if (arrowField(t))
    return create<RecordOp>(l, t, mlir::ValueRange{v}).getResult();
  // C's nullable function pointer: the tag says whether it is `NULL`,
  // and the reference is the address, which nothing reads when it is.
  if (std::optional<unsigned> some = oneAddressTag(t)) {
    auto rt = mlir::cast<RecordType>(t);
    Value tag = create<FromOneAddressOp>(l, rt.getFieldTypes()[0], v,
                                         b_.getI64IntegerAttr(*some),
                                         b_.getI64IntegerAttr(1 - *some));
    std::vector<std::pair<Type, std::string>> path = oneAddressPath(t);
    for (size_t k = path.size(); k-- > 1;)
      v = create<RecordOp>(l, path[k].first, mlir::ValueRange{v}).getResult();
    return create<RecordOp>(l, t, mlir::ValueRange{tag, v}).getResult();
  }
  return v;
}

// C takes an `inout` or `out` scalar by address (#1723): `pia.inout`
// names those among `op`'s arguments, `at`, and its last results are
// what C left in them, which are the parameters' final values. `params`
// are the same ones' places in `sig`.
void Gen::bindForeignInout(Location l, ForeignOp op, llvm::ArrayRef<size_t> at,
                           llvm::ArrayRef<size_t> params,
                           const sema::FuncSig &sig) {
  if (at.empty())
    return;
  op->setAttr("pia.inout",
              b_.getDenseI64ArrayAttr(llvm::to_vector(llvm::map_range(
                  at, [](size_t i) { return static_cast<int64_t>(i); }))));
  unsigned first = op.getNumResults() - at.size();
  for (auto [k, i] : llvm::enumerate(params))
    if (BindingPtr b = lookup(sig.params[i].name))
      b->value = fromForeign(l, op.getResult(first + k), sig.params[i].type);
}

// A foreign function with `@length(n)`: C returns a pointer to `n`
// elements, or a null or all-ones pointer when it fails, as `malloc` and
// `mmap` do. The call gives a slice of the `n` elements, or an empty
// slice when it failed, so the caller checks `len r = n`. The verifier
// sees a new buffer, of length `n` or 0, overlapping no other: the
// foreign function's contract, trusted as every extern's is.
R Gen::genForeignSlice(const Node &body, const std::string &symbol,
                       const sema::FuncSig &sig, Block *entry) {
  auto sl = mlir::dyn_cast_or_null<SliceType>(sig.result);
  if (!sl || !mlir::isa<IntType>(sl.getElementType()))
    return fail(*length_, "@length gives a slice of the elements C points "
                          "to, so the result must be a slice of integers, "
                          "as in '[u8]'");
  std::string name = length_->kids[0]->text;
  std::optional<size_t> at;
  for (size_t i = 0; i < sig.params.size(); ++i)
    if (sig.params[i].name == name)
      at = i;
  if (!at || !mlir::isa<IntType>(sig.params[*at].type))
    return fail(*length_, cat("@length names the integer parameter that "
                              "counts the elements, but '",
                              name, "' is not one"));
  // A record parameter is what the result is borrowed from, such as the
  // address space pages are mapped into: it is Pia's, and C does not
  // see it.
  Location l = loc(body);
  llvm::SmallVector<Value> args;
  std::vector<size_t> addresses = threaded(sig), inout, params;
  for (auto [i, p] : llvm::enumerate(sig.params)) {
    if (mlir::isa<RecordType>(p.type))
      continue;
    if (!foreignType(p.type)) {
      diags_.error(p.loc, cat("a foreign function takes integers, floats, "
                              "bools and buffers of integers or floats for "
                              "now, but '",
                              p.name, "' has type ", typeName(p.type)));
      return std::nullopt;
    }
    if (llvm::is_contained(addresses, i)) {
      inout.push_back(args.size());
      params.push_back(i);
    }
    args.push_back(entry->getArgument(i));
  }
  llvm::SmallVector<Type> results{types_.usize()};
  for (size_t i : params)
    results.push_back(sig.params[i].type);
  auto op = create<ForeignOp>(l, results, b_.getStringAttr(symbol), args);
  bindForeignInout(l, op, inout, params, sig);
  if (stackNode_)
    op->setAttr("pia.stack_extern", b_.getI64IntegerAttr(stack_));
  Value n = toIndex(l, entry->getArgument(*at));
  auto view = create<ViewOp>(l, sl, op.getResult(0), n);
  view->setAttr("pia.may_fail", b_.getUnitAttr());
  return TV{view.getResult(), sl};
}

// The generator whose frame `item` makes or steps (Generators.h), if it
// does: the name of the function that proves it.
std::optional<std::string> Gen::generatorOf(const Node &item) {
  llvm::StringRef flags = item.flags;
  if (flags.contains("generator_start"))
    return generatorBody(item.text);
  // A task's functions say what they run: `task_next of:M.f`.
  if (flags.contains("task_start") || flags.contains("task_next"))
    return flags.split("of:").second.split(' ').first.str();
  if (flags.contains("generator_next"))
    return generatorBody(llvm::StringRef(item.text)
                             .drop_back(llvm::StringRef("'next").size())
                             .str());
  return std::nullopt;
}

// The function an argument is moved to, as written: what makes a task goes
// by the name of the function the task runs.
std::string Gen::movedTo(const sema::FuncSig &sig) {
  if (sig.item && hasFlag(*sig.item, "task_start"))
    if (std::optional<std::string> f = generatorOf(*sig.item))
      return taskName(*f);
  return sig.name;
}

std::string Gen::usesState(llvm::StringRef name, llvm::StringRef state) {
  return cat("the generator '", name.str(), "' reads module state, '",
             state.str(),
             "', which may change between its steps; read what it needs "
             "first and pass that");
}

// The body of the function that makes a generator's frame, or of the one
// that steps it: one `pia.generator`, whose code is split from the
// generator's body once that is proved.
R Gen::genGeneratorOp(const Node &body, const Node &item,
                      const sema::FuncSig &sig, Block *entry) {
  bool task = llvm::StringRef(item.flags).contains("task_");
  bool start = llvm::StringRef(item.flags).contains("_start");
  Type frame = start ? sig.result : sig.params.front().type;
  llvm::SmallVector<Value> args(entry->getArguments().begin(),
                                entry->getArguments().end());
  // A generic generator's instance runs its body's at the same types.
  std::string runs = *generatorOf(item);
  if (!sig.typeArgs.empty()) {
    const sema::FuncSig *generic = nullptr;
    for (const sema::FuncSig *s : overloadSet(runs))
      generic = s;
    Choice choice;
    if (!generic || constraintsUnmet(*generic, sig.typeArgs, {}, &choice))
      return fail(body, cat("'", runs, "' has no instance at these types"));
    const sema::FuncSig *inst = genericInstance(*generic, sig.typeArgs, choice);
    if (!inst)
      return std::nullopt;
    runs = inst->name;
  }
  // Its name may have overloads that do not suspend, as a program's own
  // `ended` has the concept `Task`'s.
  if (task && sig.typeArgs.empty())
    for (const sema::FuncSig *s : overloadSet(runs))
      if (hasFlag(*s->item, kSuspends)) {
        runs = s->name;
        break;
      }
  if (stepsTask(item)) {
    noteReenters();
    if (options_.collect && !costSymbol_.empty()) {
      options_.collect->calls[costSymbol_].insert(runs);
      options_.collect->binds.insert(costSymbol_);
    }
    // The task's code takes its statics after its parameters, which the
    // frame has.
    if (auto s = sigs_.find(runs); s != sigs_.end()) {
      ensureStaticParams(s->second);
      for (const sema::Param &p : s->second.params)
        if (p.isStatic)
          if (BindingPtr b = lookup(p.name))
            args.push_back(b->value);
    }
  }
  // A static of a generic type is known to be used only once its instances
  // are (ADR 0120); frameable refuses a state that a name shows.
  if (options_.footprints && !task)
    if (auto f = options_.footprints->footprint.find(runs);
        f != options_.footprints->footprint.end() && !f->second.empty()) {
      if (start)
        fail(item, usesState(item.text, f->second.begin()->first));
      return std::nullopt;
    }
  auto op = create<GeneratorOp>(
      loc(body), mlir::TypeRange{frame}, b_.getStringAttr(runs),
      start ? b_.getUnitAttr() : mlir::UnitAttr(),
      task ? b_.getUnitAttr() : mlir::UnitAttr(), args);
  if (options_.debugNames)
    op->setAttr("pia.frame", mlir::TypeAttr::get(frame));
  if (start)
    return TV{op->getResult(0), sig.result};
  if (BindingPtr g = lookup(sig.params.front().name))
    g->value = op->getResult(0);
  return unit();
}

// Whether every local in scope at the `yield` `n` may stay in the frame
// while the generator is suspended: one with a drop may not, since a
// frame is copied and left without running to its end.
bool Gen::keepsAcross(const Node &n) {
  if (spread_)
    return fail(n, kYieldInSpread), false;
  for (const auto &scope : scopes_)
    for (const auto &[name, x] : scope) {
      if (!x || x->isParam || moved_.count(x))
        continue;
      if (x->arena || x->region)
        return fail(n, "a 'yield' cannot be inside a 'with_arena', whose "
                       "memory is gone when the frame is left"),
               false;
      if (needsDrop(x) || isLinear(x->type))
        return fail(n, cat("'", x->name,
                           "' has a drop, so a generator's "
                           "frame cannot keep it across a 'yield': a frame "
                           "is a plain value, which may be copied or left "
                           "before its end; let it go before the 'yield'")),
               false;
    }
  return true;
}

// Whether the descriptor may hold `entry`, a function of the box's own
// that calls what the boxed type gives it. A call through the descriptor
// passes no state (#1226), so one that reaches module state, even by a
// value it drops, is an error.
bool Gen::passesNoState(const Node &body, const BoxOp &box,
                        const std::string &entry, const sema::FuncSig &sig,
                        std::string_view what) {
  if (!options_.footprints)
    return true;
  auto f = options_.footprints->footprint.find(entry);
  if (f == options_.footprints->footprint.end() || f->second.empty())
    return true;
  std::string of = sig.params.empty() || !sig.params.back().type
                       ? box.descriptor
                       : typeName(sig.params.back().type);
  if (stateInBox_.insert(of).second)
    diags_.error(body.loc,
                 cat("a box holds a '", of, "', and ", what,
                     " it calls through its descriptor uses the module state '",
                     f->second.begin()->first,
                     "', but no state is passed there (#1226); keep it off "
                     "module state, or do not box a '",
                     of, "'"));
  return false;
}

// A proof takes a call through a box for a function of the box and the
// arguments, whatever the box holds, so a box holds no object whose own
// function may give two results for the same arguments (#2305).
void Gen::checkPacked() {
  if (packed_.empty())
    return;
  const llvm::DenseSet<mlir::Operation *> varying =
      verify::varyingFunctions(module_);
  std::set<std::string> said;
  for (const Packed &p : packed_)
    for (const auto &[thunk, requirement] : p.functions) {
      auto f = module_.lookupSymbol<mlir::func::FuncOp>(thunk);
      if (!f || !varying.contains(f) ||
          !said.insert(cat(p.type, " ", thunk)).second)
        continue;
      diags_.error(p.at->loc,
                   cat("a box holds a '", p.type, "', whose '", requirement,
                       "' may give different results for the same arguments, "
                       "since it reads an atomic or module state, or calls "
                       "code that piac does not see; a proof takes a call "
                       "through a box to give the same each time (ADR 0069), "
                       "so do not box a '",
                       p.type, "'"));
    }
}

// The body of a box's own op (ADR 0046): one `pia.box_pack`,
// `pia.box_call`, `pia.box_holds`, `pia.box_unpack`, `pia.box_empty` or
// `pia.box_drop` of the parameters, which codegen lowers through the
// boxed type's descriptor.
R Gen::genBoxOp(const Node &body, const BoxOp &box, const sema::FuncSig &sig,
                Block *entry) {
  llvm::SmallVector<Type> results;
  if (!isUnit(sig.result))
    results.push_back(sig.result);
  // A call whose receiver is `inout`, a view's `step` (ADR 0105, views
  // as boxes), also gives the box back, walked in place, and one that
  // writes an argument gives that back.
  std::vector<size_t> inout;
  if (box.kind == BoxOp::Call)
    for (size_t i : threaded(sig)) {
      inout.push_back(i);
      results.push_back(sig.params[i].type);
    }
  llvm::SmallVector<Value> args(entry->getArguments().begin(),
                                entry->getArguments().end());
  mlir::Operation *op;
  if (box.kind == BoxOp::Pack) {
    llvm::SmallVector<mlir::Attribute> thunks;
    for (const std::string &t : box.thunks) {
      if (!passesNoState(body, box, t, sig, "a function"))
        return std::nullopt;
      thunks.push_back(b_.getStringAttr(t));
    }
    if (!box.functions.empty())
      packed_.push_back({&body,
                         sig.params.empty() || !sig.params.back().type
                             ? box.descriptor
                             : typeName(sig.params.back().type),
                         box.functions});
    mlir::StringAttr drop;
    if (!box.drop.empty()) {
      if (!passesNoState(body, box, box.drop, sig, "the drop"))
        return std::nullopt;
      drop = b_.getStringAttr(box.drop);
    }
    mlir::StringAttr lease;
    if (!box.lease.empty())
      lease = b_.getStringAttr(box.lease);
    op = create<BoxPackOp>(loc(body), results, b_.getStringAttr(box.descriptor),
                           b_.getArrayAttr(thunks), drop, lease, args)
             .getOperation();
    if (!sig.params.empty())
      markLentLeaves(op, sig.params.back().type);
    // The object is the last parameter, after a lease's block.
    if (options_.debugNames && !results.empty() && !sig.params.empty() &&
        sig.params.back().type) {
      auto &held = debugBoxes_[sema::typeName(results.front())];
      mlir::Attribute entry = b_.getDictionaryAttr(
          {b_.getNamedAttr("descriptor", b_.getStringAttr(box.descriptor)),
           b_.getNamedAttr("type",
                           mlir::TypeAttr::get(sig.params.back().type))});
      if (!llvm::is_contained(held, entry))
        held.push_back(entry);
    }
  } else if (box.kind == BoxOp::Give) {
    if (results.size() != 1)
      return fail(body, "a box's give returns one block");
    op = create<BoxGiveOp>(loc(body), results.front(),
                           b_.getStringAttr(box.lease), args)
             .getOperation();
    if (!sig.params.empty())
      markLentLeaves(op, sig.params.back().type);
    op->setAttr("pia.words", b_.getI64IntegerAttr(box.words));
  } else if (box.kind == BoxOp::Holds) {
    mlir::IntegerAttr entries;
    if (box.emptyBlock)
      entries = b_.getI64IntegerAttr(box.entry);
    op = create<BoxHoldsOp>(loc(body), b_.getStringAttr(box.descriptor),
                            entries, args)
             .getOperation();
  } else if (box.kind == BoxOp::Unpack) {
    op = create<BoxUnpackOp>(loc(body), results, args).getOperation();
  } else if (box.kind == BoxOp::Drop) {
    noteReenters();
    op = create<BoxDropOp>(loc(body), args).getOperation();
  } else if (box.kind == BoxOp::Empty) {
    op =
        create<BoxEmptyOp>(loc(body), results, b_.getStringAttr(box.descriptor),
                           b_.getI64IntegerAttr(box.entry), args)
            .getOperation();
  } else {
    noteReenters();
    op = create<BoxCallOp>(loc(body), results, b_.getI64IntegerAttr(box.entry),
                           b_.getI64IntegerAttr(box.words), args)
             .getOperation();
    if (box.function)
      op->setAttr("pia.function", b_.getUnitAttr());
    if (!box.direct.empty())
      op->setAttr("pia.direct", b_.getStringAttr(box.direct));
    if (!inout.empty()) {
      // The box is the first parameter. Any other is a scalar or record
      // the requirement writes, which its entry returns with its results.
      if (inout.front() == 0)
        op->setAttr("pia.inout", b_.getUnitAttr());
      unsigned first = isUnit(sig.result) ? 0 : 1;
      for (size_t k = 0; k < inout.size(); ++k)
        if (BindingPtr b = lookup(sig.params[inout[k]].name))
          b->value = op->getResult(first + k);
    }
  }
  if (results.empty() || isUnit(sig.result))
    return unit();
  return TV{op->getResult(0), sig.result};
}

// Which leaves of a boxed object of type `t`, in the order records are
// flattened, are in a field that holds a container by loan (ADR 0105,
// views as boxes): `pia.lent_leaves` on `op`, so codegen stores a buffer
// among them as its address, which the box's entries read it back
// from. A buffer anywhere else is not held in a box.
void Gen::markLentLeaves(mlir::Operation *op, Type t) {
  llvm::SmallVector<int64_t> lent;
  int64_t next = 0;
  std::function<void(Type, bool)> walk = [&](Type u, bool inLent) {
    if (auto rt = mlir::dyn_cast<RecordType>(u);
        rt && !rt.getFieldTypes().empty()) {
      for (auto [i, ft] : llvm::enumerate(rt.getFieldTypes()))
        walk(ft, inLent || rt.isLentField(i));
      return;
    }
    llvm::SmallVector<Type> parts;
    transforms::recordLeaves(u, parts);
    for (size_t k = 0; k < parts.size(); ++k, ++next)
      if (inLent)
        lent.push_back(next);
  };
  walk(t, false);
  if (!lent.empty())
    op->setAttr("pia.lent_leaves", b_.getDenseI64ArrayAttr(lent));
}

// `unsafe f x`: a call of a foreign function that has no contract. The
// caller vouches for it; the verifier assumes nothing it does.
R Gen::genUnsafe(const Node &n, Type expected) {
  if (n.kids.size() < 2 || n.kids[1]->kind != NodeKind::Name)
    return fail(n, "'unsafe' marks one call, as in 'unsafe f x'");
  // Code from another module does not see this one's own `view`.
  const bool elsewhere = !adlModule_.empty() && adlModule_ != moduleName_;
  if (n.kids[1]->text == "view" && n.kids[1]->flags.empty() &&
      !lookup("view") && (elsewhere || overloadSet("view").empty()))
    return genView(n, expected);
  if (n.kids[1]->text == "loan" && n.kids[1]->flags.empty() &&
      !lookup("loan") && overloadSet("loan").empty())
    return genLoan(n, expected);
  // The form, unless the file has a foreign function `lent` (callOwnLent).
  if (n.kids[1]->text == "lent" && n.kids[1]->flags.empty())
    return genLent(n);
  if (n.kids[1]->text == "pointer" && n.kids[1]->flags.empty() &&
      !lookup("pointer") && overloadSet("pointer").empty())
    return genPointer(n);
  syntax::NodePtr call;
  if (n.kids.size() == 2) {
    call = syntax::clone(*n.kids[1]);
  } else {
    call = syntax::makeNode(NodeKind::Apply, n.kids[1]->loc);
    for (size_t i = 1; i < n.kids.size(); ++i)
      call->add(syntax::clone(*n.kids[i]));
  }
  const Node *c = keep(std::move(call));
  const Node *saved = unsafeAt_;
  unsafeAt_ = c;
  R r = genExpr(*c, Type());
  unsafeAt_ = saved;
  if (r)
    passLenders(n, *c);
  return r;
}

// What a view of `b`'s address is lent from: whose memory it is, and what a
// write to it reaches. A local that only names a slice of another's memory is
// not such, nor is one whose value was moved on.
std::vector<BindingPtr> Gen::lentBy(const Node &b) {
  std::vector<BindingPtr> out = storageOf(b);
  llvm::erase_if(out, [&](const BindingPtr &x) {
    return moved_.contains(x) ||
           (!x->isParam && !x->region && !x->lenders.empty() &&
            mlir::isa_and_nonnull<SliceType>(x->type));
  });
  return out;
}

// `unsafe pointer b`: the address of `b`'s first element, as a number
// (ADR 0147). The number may go anywhere; an `unsafe view` of it in this
// function is a view of `b`, and lent from what `b` is.
R Gen::genPointer(const Node &n) {
  if (n.kids.size() != 3)
    return fail(n, "'unsafe pointer' takes one buffer, as in "
                   "'unsafe pointer b'");
  R buf = genExpr(*n.kids[2], Type());
  if (!buf)
    return buf;
  if (!elementType(buf->type))
    return fail(
        n, cat("'unsafe pointer' takes a buffer, found ", typeName(buf->type)));
  Location l = loc(n);
  Value whole = buf->value;
  if (auto a = mlir::dyn_cast<ArrayType>(buf->type))
    whole = create<SliceOp>(l, SliceType::get(&ctx_, a.getElementType()), whole,
                            toIndex(l, counterConst(l, 0)),
                            toIndex(l, counterConst(l, a.getLength())));
  Value at = startOf(l, whole);
  // A number is aligned for its size, and a record for its widest field, which
  // is laid first.
  Type held = elementType(whole.getType());
  const bool number = mlir::isa<IntType, mlir::FloatType>(held);
  if ((number || mlir::isa<RecordType>(held)) && !standIns_.contains(held) &&
      !contract_ && !ghost_)
    if (uint64_t align = number ? elementBytes(held) : recordAlign(held);
        align > 1 && align <= 8) {
      Type usize = types_.usize();
      auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
      Value low = create<RemOp>(l, usize, at, counterConst(l, align), wrap);
      Value have = create<LenOp>(l, b_.getIndexType(), whole);
      Value none = cmp(l, CmpPredicate::eq, create<FromIndexOp>(l, usize, have),
                       counterConst(l, 0));
      derivedAssume(
          l, create<mlir::arith::OrIOp>(
                 l, none, cmp(l, CmpPredicate::eq, low, counterConst(l, 0))));
    }
  addresses_[sameNumber(at)] = {whole,
                                contract_ || ghost_ ? std::vector<BindingPtr>()
                                                    : lentBy(*n.kids[2]),
                                nullptr};
  return TV{at, at.getType()};
}

// Where `buffer` starts, as the verifier counts it: `pia.bytes` is how far
// apart its elements are, when that is known.
Value Gen::startOf(Location l, Value buffer) {
  auto at = create<AddressOp>(l, b_.getIndexType(), buffer);
  at->setAttr("pia.bytes", b_.getI64IntegerAttr(
                               elementBytes(elementType(buffer.getType()))));
  Type usize = types_.usize();
  Value start = create<FromIndexOp>(l, usize, at);
  // All of it lies in the address space: a fact of memory, not of the program.
  if (uint64_t size = elementBytes(elementType(buffer.getType()));
      size != 0 && !contract_ && !ghost_) {
    auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
    Value have = create<FromIndexOp>(
        l, usize, create<LenOp>(l, b_.getIndexType(), buffer));
    Value bytes =
        exactWrap(create<MulOp>(l, usize, have, counterConst(l, size), wrap));
    Value end = exactWrap(create<AddOp>(l, usize, start, bytes, wrap));
    // `start` is bounded by itself too: the sum alone says nothing of a
    // number so large that adding to it wraps in the solver's width.
    Value top = counterConst(l, std::numeric_limits<uint64_t>::max());
    derivedAssume(l, cmp(l, CmpPredicate::ge, start, counterConst(l, 0)));
    derivedAssume(l, cmp(l, CmpPredicate::le, start, top));
    derivedAssume(l, cmp(l, CmpPredicate::le, end, top));
  }
  return start;
}

// What `v` was before it was converted to types that hold it: an `if` that
// chooses an address may have a wider type than one.
Value Gen::sameNumber(Value v) {
  while (auto to = v.getDefiningOp<ConvertOp>()) {
    if (to.getOverflow() != OverflowMode::proof)
      break;
    v = to.getInput();
  }
  return v;
}

// Where in a buffer an address is, when it was made by `unsafe pointer` in
// this function (ADR 0147), or its bytes are said to be lent (ADR 0148). Null
// for any other number. What was said of it last counts, where it was said on
// every way here.
std::optional<Gen::Place> Gen::placeOf(Value v) {
  const Value same = sameNumber(v);
  if (auto it = addresses_.find(same); it != addresses_.end()) {
    const Known &k = it->second;
    return Place{v, k.buffer, {}, k.lenders, k.over};
  }
  auto step = [&](Value from, bool less, Value by) -> std::optional<Place> {
    std::optional<Place> at = placeOf(from);
    if (at)
      at->steps.emplace_back(less, by);
    return at;
  };
  if (auto add = same.getDefiningOp<AddOp>()) {
    if (placeOf(add.getRhs()))
      return step(add.getRhs(), false, add.getLhs());
    return step(add.getLhs(), false, add.getRhs());
  }
  if (auto sub = same.getDefiningOp<SubOp>())
    return step(sub.getLhs(), true, sub.getRhs());
  return std::nullopt;
}

// Whether a buffer of `t` is one buffer per field, or may be at an instance.
bool Gen::elementsAreFields(Type t) {
  return mlir::isa<RecordType, RecType>(t) || sizeUnknown(t);
}

// Whether only an instance knows the bytes of `t`, in a proof over sorts.
bool Gen::sizeUnknown(Type t) {
  return checking_ && (standIns_.contains(t) || mentionsStandIn(t));
}

// The bytes an element of `t` takes, which for a type that holds a type
// parameter's are at least those of its other fields.
Value Gen::elementSize(Location l, Type t) {
  if (!sizeUnknown(t)) {
    uint64_t bytes = elementBytes(t);
    noBytes_ |= bytes == 0 && !contract_ && !ghost_;
    return saySize(counterConst(l, bytes), t);
  }
  auto rec = mlir::dyn_cast<RecordType>(t);
  uint64_t least = elementBytes(t);
  if (!rec || standIns_.contains(t) || least <= 1 || contract_ || ghost_)
    return standInSize(l, t);
  mlir::Operation *before = lastMade();
  Value s = sizeSymbol(l, t);
  // A field that is a record with a size of its own is counted by it. One of a
  // type parameter's may take no bytes at all.
  Value sum;
  bool exact = true; // `least` and `sum` leave out type parameters' fields only
  for (auto [i, f] : llvm::enumerate(rec.getFieldTypes())) {
    uint64_t known = mlir::isa<RecordType>(f) && !rec.isSpecField(i) &&
                             !standIns_.contains(f) && sizeUnknown(f)
                         ? recordBytes(f)
                         : 0;
    if (known == 0) {
      // A slice takes 16 bytes for each field of its elements, so of a type
      // parameter's only an instance knows it.
      exact &= rec.isSpecField(i) || standIns_.contains(f) || !sizeUnknown(f);
      continue;
    }
    least -= known;
    Value one = elementSize(l, f);
    auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
    sum =
        sum ? exactWrap(create<AddOp>(l, types_.usize(), sum, one, wrap)) : one;
  }
  auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
  Value all = counterConst(l, least);
  if (sum)
    all = exactWrap(create<AddOp>(l, types_.usize(), sum, all, wrap));
  // With its type parameters' fields, which `least` leaves out, that is all
  // there is: a buffer of records is one buffer per field, with no padding.
  if (!exact) {
    derivedAssume(l, cmp(l, CmpPredicate::ge, s, all));
    markSizeFacts(s.getDefiningOp(), before);
    return s;
  }
  Value whole = all;
  for (auto [i, f] : llvm::enumerate(rec.getFieldTypes()))
    if (!rec.isSpecField(i) && standIns_.contains(f))
      whole = exactWrap(
          create<AddOp>(l, types_.usize(), whole, sizeSymbol(l, f), wrap));
  derivedAssume(l, cmp(l, CmpPredicate::eq, s, whole));
  markSizeFacts(s.getDefiningOp(), before);
  return s;
}

// A buffer of records as the bytes that a cast laid its fields in, one after
// the other. That they lie so is vouched for by the `unsafe pointer`, where a
// cast checks it when it runs (#2397), and is in the trust report.
Value Gen::bytesOfRecords(Location l, const Place &at) {
  Type usize = types_.usize(), held = elementType(at.buffer.getType());
  auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
  Value have = create<FromIndexOp>(
      l, usize, create<LenOp>(l, b_.getIndexType(), at.buffer));
  Value each = elementSize(l, held);
  Value count = exactWrap(create<MulOp>(l, usize, have, each, wrap));
  auto start = create<AddressOp>(l, b_.getIndexType(), at.buffer);
  start->setAttr("pia.vouched", b_.getUnitAttr());
  Type byte = types_.builtin("u8");
  auto view = create<ViewOp>(l, SliceType::get(&ctx_, byte),
                             create<FromIndexOp>(l, usize, start).getResult(),
                             toIndex(l, count));
  for (const char *mark : {"pia.within", "pia.aligned", "pia.vouched"})
    view->setAttr(mark, b_.getUnitAttr());
  sayEach(view, each);
  // It starts where the buffer does.
  auto first = create<AddressOp>(l, b_.getIndexType(), view.getResult());
  first->setAttr("pia.bytes", b_.getI64IntegerAttr(1));
  derivedAssume(l, cmp(l, CmpPredicate::eq,
                       create<FromIndexOp>(l, usize, first), at.call));
  return view.getResult();
}

// The bytes of the buffer that an address is in.
Value Gen::bytesOf(Location l, const Place &at) {
  Type held = elementType(at.buffer.getType()), byte = types_.builtin("u8");
  if (elementsAreFields(held))
    return bytesOfRecords(l, at);
  if (held == byte)
    return at.buffer;
  Type usize = types_.usize();
  auto wrap = OverflowModeAttr::get(&ctx_, OverflowMode::wrap);
  Value have = create<FromIndexOp>(
      l, usize, create<LenOp>(l, b_.getIndexType(), at.buffer));
  Value each = counterConst(l, elementBytes(held));
  Value count = exactWrap(create<MulOp>(l, usize, have, each, wrap));
  Value start = create<FromIndexOp>(
      l, usize, create<AddressOp>(l, b_.getIndexType(), at.buffer));
  auto view =
      create<ViewOp>(l, SliceType::get(&ctx_, byte), start, toIndex(l, count));
  for (const char *mark : {"pia.within", "pia.aligned"})
    view->setAttr(mark, b_.getUnitAttr());
  sayEach(view, each);
  return view.getResult();
}

// Whether every pattern of its bits is a value of `t`.
bool Gen::anyPattern(Type t) {
  if (auto i = mlir::dyn_cast<IntType>(t)) {
    unsigned bits = i.getStorageWidth();
    if (bits % 8 != 0 || bits > 64)
      return false;
    llvm::APInt lo = i.isSigned() ? llvm::APInt::getSignedMinValue(bits)
                                  : llvm::APInt::getMinValue(bits);
    llvm::APInt hi = i.isSigned() ? llvm::APInt::getSignedMaxValue(bits)
                                  : llvm::APInt::getMaxValue(bits);
    return i.contains(i.isSigned() ? lo.sext(kWidth) : lo.zext(kWidth)) &&
           i.contains(i.isSigned() ? hi.sext(kWidth) : hi.zext(kWidth));
  }
  return mlir::isa<mlir::FloatType>(t);
}

// The bytes of an element that a view reads as they are, 0 where only an
// instance knows them, and what its address is a multiple of: a word at most,
// which is the widest thing that memory holds.
std::pair<uint64_t, uint64_t> Gen::placeNeeds(Type elem) {
  if (sizeUnknown(elem))
    return {0, 8};
  uint64_t size = rawBytes(elem);
  return {size, recordBytes(elem, /*raw=*/true) ? recordAlign(elem)
                                                : std::min<uint64_t>(size, 8)};
}

// `unsafe view a n` where `a` is an address in a buffer the program has: a
// view of those bytes, as a cast of `b.[k .. k + n * size]` is. That they are
// the buffer's is the goal of that slice. The address has to be aligned for
// the elements, which is a goal here and a test at run time in a cast.
R Gen::viewWithin(const Node &n, SliceType sl, const Place &at, Value len) {
  Location l = loc(n);
  Type usize = types_.usize(), elem = sl.getElementType();
  Value buffer = at.buffer;
  if (!stillLent(n, at))
    return std::nullopt;
  if (at.over)
    return fail(n, "the bytes at this address were said to be lent as they "
                   "are, beside the buffer it was taken from; view them in a "
                   "function that 'requires unsafe lent' of it");
  if (elementsAreFields(elementType(buffer.getType())))
    buffer = bytesOfRecords(l, at);
  Type held = elementType(buffer.getType());
  uint64_t from = elementBytes(held);
  const auto [size, align] = placeNeeds(elem);
  const bool sized = !sizeUnknown(elem);
  Value bytes =
      sized ? saySize(counterConst(l, size), elem) : elementSize(l, elem);
  auto mode = OverflowModeAttr::get(&ctx_, OverflowMode::proof);
  Value lo = counterConst(l, 0);
  for (auto [less, by] : at.steps)
    lo = less ? create<SubOp>(l, usize, lo, by, mode).getResult()
              : create<AddOp>(l, usize, lo, by, mode).getResult();
  Value count = create<FromIndexOp>(l, usize, len);
  Value hi = create<AddOp>(l, usize, lo,
                           create<MulOp>(l, usize, count, bytes, mode), mode);
  auto claim = [&](Value ok, const std::string &what) {
    create<contract::AssertOp>(l, ok)->setAttr("pia.claim",
                                               b_.getStringAttr(what));
  };
  if (from > 1) {
    Value k = counterConst(l, from);
    for (Value *end : {&lo, &hi}) {
      claim(cmp(l, CmpPredicate::eq, create<RemOp>(l, usize, *end, k, mode),
                counterConst(l, 0)),
            cat("the view is of whole elements of '", typeName(held), "'"));
      *end = create<DivOp>(l, usize, *end, k, mode);
    }
  }
  Value part = create<SliceOp>(l, SliceType::get(&ctx_, held), buffer,
                               toIndex(l, lo), toIndex(l, hi));
  writable_.insert(&n);
  lent_[&n] = at.lenders;
  // The same elements are the slice itself, which the verifier follows.
  if (held == elem)
    return TV{part, sl};
  Value start = create<FromIndexOp>(
      l, usize, create<AddressOp>(l, b_.getIndexType(), part));
  if (align > from) {
    auto first = create<AddressOp>(l, b_.getIndexType(), part);
    first->setAttr("pia.bytes", b_.getI64IntegerAttr(from));
    claim(cmp(l, CmpPredicate::eq,
              create<RemOp>(l, usize, create<FromIndexOp>(l, usize, first),
                            counterConst(l, align), mode),
              counterConst(l, 0)),
          cat("the address is aligned for '", typeName(elem), "'"));
  }
  auto view = create<ViewOp>(l, sl, start, len);
  view->setAttr("pia.within", b_.getUnitAttr());
  view->setAttr("pia.unsafe", b_.getUnitAttr());
  if (from == 1)
    sayEach(view, bytes);
  // Nothing checks that what the bytes hold is a value of the elements on
  // either side, so the trust report lists it (#2401).
  if (!anyPattern(elem) || !anyPattern(held))
    view->setAttr("pia.raw", b_.getUnitAttr());
  return TV{view.getResult(), sl};
}

// `unsafe view addr n`: the n elements at the address addr, such as the
// pages a foreign `mmap` returned. The caller vouches that the memory is
// there and overlaps no other buffer; the view may be written, and it
// borrows nothing, since the foreign code that made it owns it. Elements
// of a type with a layout in bytes, such as a record, are read as they
// are, where a `cast` fills them: the caller vouches that they were
// written as that type.
R Gen::genView(const Node &n, Type expected) {
  if (n.kids.size() != 4)
    return fail(n, "'unsafe view' takes an address and a length, as in "
                   "'unsafe view addr n'");
  auto sl = mlir::dyn_cast_or_null<SliceType>(expected);
  // In a proof over sorts, a stand-in's size is not known, and each
  // instance checks its own (genCast). Elements that are all spec state
  // take no bytes, so nothing is read or written there (#2000).
  auto rec =
      mlir::dyn_cast_or_null<RecordType>(sl ? sl.getElementType() : Type());
  bool erased =
      rec && !rec.getFieldTypes().empty() && transforms::holdsNoCode(rec);
  bool sized = sl && (erased || rawBytes(sl.getElementType()) != 0 ||
                      (checking_ && (standIns_.contains(sl.getElementType()) ||
                                     mentionsStandIn(sl.getElementType()))));
  if (!sized)
    return fail(n,
                cat("'unsafe view' needs its slice type from the "
                    "context, a slice of elements with a layout in "
                    "bytes, as in 'let mem : [u8] = unsafe view addr n'",
                    (sl ? cat("; ", typeName(sl.getElementType()), " has none")
                        : std::string())));
  R addr = genExpr(*n.kids[2], types_.usize());
  if (!addr)
    return addr;
  addr = coerce(*addr, types_.usize(), *n.kids[2]);
  if (!addr)
    return addr;
  auto len = genIndexValue(*n.kids[3]);
  if (!len)
    return std::nullopt;
  if (!contract_ && !ghost_)
    if (std::optional<Place> at = placeOf(addr->value))
      return viewWithin(n, sl, *at, *len);
  auto op = create<ViewOp>(loc(n), sl, addr->value, *len);
  op->setAttr("pia.unsafe", b_.getUnitAttr());
  // Nothing says what is at this address. The verifier asks whether it can
  // be right at all, and the unsafe_hazard lint names it (ADR 0148).
  // How many elements it asks for is a literal, or not known here (-1).
  Value count = *len;
  if (auto from = count.getDefiningOp<ToIndexOp>())
    count = from.getInput();
  auto literal = count.getDefiningOp<ConstantOp>();
  const int64_t asked = literal ? literal.getValue().getLimitedValue(
                                      std::numeric_limits<int64_t>::max())
                                : -1;
  if (!contract_ && !ghost_ && !erased && asked != 0) {
    const auto [size, align] = placeNeeds(sl.getElementType());
    op->setAttr("pia.asks",
                b_.getDenseI64ArrayAttr({static_cast<int64_t>(size),
                                         static_cast<int64_t>(size ? align : 1),
                                         asked}));
    if (n.flags == "unsafe_hazard" ||
        (itemNow_ && syntax::allowsLint(*itemNow_, "unsafe_hazard")))
      op->setAttr("pia.accepted", b_.getUnitAttr());
  }
  // Elements that take no bytes, or none of them: nothing is there.
  if (erased || asked == 0)
    op->setAttr("pia.no_bytes", b_.getUnitAttr());
  if (!mlir::isa<IntType>(sl.getElementType()))
    op->setAttr("pia.raw", b_.getUnitAttr());
  writable_.insert(&n);
  return TV{op.getResult(), sl};
}

// `unsafe loan b`: a view of all of `b` that is lent from nothing, for a
// trusted module that ends the loan by other means, as Pia.Coro ends one
// of a suspended stack at the next resume. What it holds is anyone's: the
// view is a buffer of its own to the prover, with unknown contents. The
// caller vouches that `b` lives, and that nobody else writes it, while
// the view is used, and that `b` itself is not read after they have.
R Gen::genLoan(const Node &n, Type expected) {
  if (n.kids.size() != 3)
    return fail(n, "'unsafe loan' takes one buffer, as in 'unsafe loan b'");
  R buf = genExpr(*n.kids[2], expected);
  if (!buf)
    return buf;
  Type elem = elementType(buf->type);
  if (!elem || contract_ || ghost_)
    return fail(n, cat("'unsafe loan' takes a buffer, in code, found ",
                       typeName(buf->type)));
  Location l = loc(n);
  Type t = SliceType::get(&ctx_, elem);
  auto op = create<LoanOp>(l, t, buf->value);
  // The caller vouches for whoever holds it later, too: it may be handed out
  // to be written while a state still holds `b`.
  if (writableArgument(*n.kids[2])) {
    writable_.insert(&n);
    lentToWrite_.insert(op.getResult());
  }
  lent_[&n] = {};
  return TV{op.getResult(), t};
}

} // namespace pia::irgen
