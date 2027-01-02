// Gen's methods for loans.
#include "irgen/Gen.h"

namespace pia::irgen {

// " inout mutable" from "borrowed inout mutable".
std::string Gen::withoutBorrowed(llvm::StringRef mods) {
  std::string out;
  llvm::SmallVector<llvm::StringRef> words;
  mods.split(words, ' ', -1, false);
  for (llvm::StringRef w : words)
    if (w != "borrowed")
      out += cat(" ", w.str());
  return out;
}

void Gen::addLenders(Lenders &to, const Lenders &from) {
  for (const BindingPtr &b : from)
    if (llvm::find(to, b) == to.end())
      to.push_back(b);
}

// "regions:r,s" (Regions.cpp) -> {r, s}.
std::vector<std::string> Gen::regionsOfFlags(llvm::StringRef flags) {
  std::vector<std::string> out;
  flags.consume_front("keeps;");
  if (!flags.consume_front("regions:"))
    return out;
  llvm::SmallVector<llvm::StringRef> names;
  flags.split(names, ',', -1, false);
  for (llvm::StringRef n : names)
    out.push_back(n.str());
  return out;
}

// The binding that stands for the region `r` in the current function.
BindingPtr Gen::regionBinding(const std::string &r, const std::string &of) {
  BindingPtr &b = regionBindings_[r];
  if (!b) {
    b = std::make_shared<Binding>();
    b->name = r;
    b->region = true;
    b->regionOf = of;
  }
  return b;
}

// Whether a value of type `t` holds a field that borrows from a region,
// as `vec<u8>` holds `buf`. Each such field's type then may borrow.
// Whether a value of `t` holds a field lent from a container, `src :
// borrowed c` (ADR 0105, step 3), at any depth.
// The first run's record of a type boxed as `view e` (ADR 0105, views
// as boxes): its box, from the generic `widen`'s result, and its bytes.
void Gen::recordViewWiden(const sema::FuncSig &generic, Type t,
                          syntax::SourceLoc at) {
  std::function<const Node *(const Node &)> boxOf =
      [&](const Node &n) -> const Node * {
    if (n.kind == NodeKind::TypeName &&
        llvm::StringRef(n.text).starts_with("box_view_"))
      return &n;
    for (const syntax::NodePtr &k : n.kids)
      if (const Node *b = boxOf(*k))
        return b;
    return nullptr;
  };
  const Node *ret = retAnnotOf(generic);
  const Node *box = ret ? boxOf(*ret) : nullptr;
  if (!box)
    return;
  std::string type = sema::typeName(t);
  for (const Options::ViewWiden &w : *options_.viewWidens)
    if (w.box == box->text && w.type == type)
      return;
  options_.viewWidens->push_back(
      {box->text, type, viewBoxBytes(t).value_or(-1), holdsLentField(t), at});
}

// The bytes a view of type `t` takes in a box's line, laid out as
// codegen lays out a box's object: each field in turn at its own
// alignment, and in a lent field, a buffer of its lender's as its
// address, and a slice's length after it. None when a field cannot be
// held in a box.
std::optional<int64_t> Gen::viewBoxBytes(Type t) {
  llvm::SmallVector<int64_t> sizes;
  std::function<bool(Type, unsigned, bool)> leaves = [&](Type u, unsigned depth,
                                                         bool lent) -> bool {
    if (auto rt = mlir::dyn_cast<RecordType>(u)) {
      if (depth > 8 || types_.isVariant(rt))
        return false;
      for (auto [i, ft] : llvm::enumerate(rt.getFieldTypes()))
        if (!leaves(ft, depth + 1, lent || rt.isLentField(i)))
          return false;
      return true;
    }
    if (lent && mlir::isa<SliceType, ArrayType>(u)) {
      // A buffer of records is one buffer per field (ADR 0047).
      llvm::SmallVector<Type> parts;
      transforms::recordLeaves(u, parts);
      for (Type p : parts)
        sizes.append(mlir::isa<SliceType>(p) ? 2 : 1, 8);
      return true;
    }
    if (types_.isUnit(u))
      return true;
    std::optional<int64_t> n =
        mlir::isa<IntType, mlir::FloatType>(u) || u == types_.boolType()
            ? byteSize(u)
            : std::nullopt;
    if (!n || *n == 0 || *n > 8)
      return false;
    sizes.push_back(*n);
    return true;
  };
  if (!leaves(t, 0, false))
    return std::nullopt;
  int64_t end = 0, align = 1;
  for (int64_t n : sizes) {
    end = llvm::alignTo(end, n);
    end += n;
    align = std::max(align, n);
  }
  return static_cast<int64_t>(llvm::alignTo(end, align));
}

bool Gen::holdsLentField(Type t, unsigned depth) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt || depth > 8)
    return false;
  if (!rt.getLentFields().empty())
    return true;
  for (Type ft : rt.getFieldTypes())
    if (holdsLentField(ft, depth + 1))
      return true;
  return false;
}

bool Gen::holdsRegionField(Type t, unsigned depth) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt || depth > 8)
    return false;
  std::string base = rt.getName().split('<').first.str();
  bool any = false;
  unsigned i = 0;
  for (auto [f, ft] : llvm::zip(rt.getFieldNames(), rt.getFieldTypes())) {
    // A field that holds a loan, `src : borrowed c`, is the lender's
    // address, and what holds it is lent from the lender already: what
    // the lender borrows is the lender's to keep alive (ADR 0105).
    if (rt.isLentField(i++))
      continue;
    if (regionInfo_.lentFields.count(cat(base, ".", f.str()))) {
      lentTypes_.insert(ft.getAsOpaquePointer());
      any = true;
    }
    any |= holdsRegionField(ft, depth + 1);
  }
  return any;
}

// What the arguments for the regions `regions` of `sig` borrow from.
Gen::Lenders Gen::regionLenders(const sema::FuncSig &sig,
                                const std::vector<std::string> &regions,
                                const std::vector<const Node *> &args) {
  Lenders out;
  // `program` lends by itself, whatever the arguments are.
  if (llvm::is_contained(regions, "program"))
    out.push_back(regionBinding("program"));
  for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i)
    for (const std::string &r : sig.params[i].regions)
      if (llvm::is_contained(regions, r)) {
        Lenders from = lendersOf(*args[i]);
        // An inout field, such as the allocator in `take t.alloc n`, is
        // a place, not a slice read from `t`: what the call hands out
        // is lent from the region, as for a whole local allocator, not
        // from the record that holds it (#1067).
        if (sema::hasModifier(sig.params[i].modifiers, "inout"))
          if (BindingPtr root = fieldRoot(*args[i]))
            llvm::erase_if(from,
                           [&](const BindingPtr &x) { return x == root; });
        addLenders(out, from);
        break;
      }
  return out;
}

// A call returns what may be a view of any buffer that an argument for one of
// its result's regions holds (#1957): both hold one more loan, `shared`.
void Gen::shareStorage(const sema::FuncSig &sig,
                       const std::vector<const Node *> &args,
                       Lenders &lenders) {
  bool fresh = sema::hasModifier(sig.lentModifiers, "out");
  if (fresh)
    llvm::erase_if(lenders, [](const BindingPtr &x) { return x->fresh; });
  if (!sig.result)
    return;
  for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i) {
    const sema::Param &p = sig.params[i];
    // One the result says it is lent from lends it already.
    if (p.name == sig.resultLender ||
        llvm::is_contained(sig.moreLenders, p.name) ||
        llvm::none_of(p.regions, [&](const std::string &r) {
          return llvm::is_contained(sig.resultRegions, r);
        }))
      continue;
    // A value with one owner that comes with a new value of its argument, as
    // a box does with the allocator's, is made in memory that one lent.
    bool made = writes(p) && !sharesSlices(sig.result, /*sealedOnly=*/false);
    addLenders(lenders, sharedWith(p, *args[i], sig.result, fresh || made));
  }
}

// Whether a `t` holds a slice that something else may hold too: not one in a
// value with one owner, which holds its slices alone. Any module may build
// such a value from a slice it shares, unless its type is sealed, as a
// lease's is, so with `sealedOnly` only the sealed ones count as owners.
bool Gen::sharesSlices(Type t, bool sealedOnly, unsigned depth) {
  if (mlir::isa<SliceType>(t))
    return true;
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return depth <= 8 &&
           sharesSlices(a.getElementType(), sealedOnly, depth + 1);
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || depth > 8)
    return false;
  if (hasOneOwner(t) &&
      (!sealedOnly || sealed_.contains(rt.getName().split('<').first.str())))
    return false;
  for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
    if (!rt.isSpecField(i) && !rt.isLentField(i) &&
        sharesSlices(f, sealedOnly, depth + 1))
      return true;
  return false;
}

// The loan that a `t`, which a call made and which may hold slices that the
// argument `a` for `p` holds, has with `a`; none when it can hold none of
// them. `fresh` says that the call lent it from what `a` holds.
Gen::Lenders Gen::sharedWith(const sema::Param &p, const Node &a, Type t,
                             bool fresh) {
  if (p.spec || p.isStatic || !p.type ||
      !sharesSlices(p.type, /*sealedOnly=*/false) ||
      !sharesSlices(t, /*sealedOnly=*/true) || !mayView(t, p.type))
    return {};
  BindingPtr b = rootOf(a);
  if (!b || b->region || b->state)
    return {};
  auto loan = std::make_shared<Binding>();
  loan->name = b->name;
  loan->region = loan->shared = true;
  loan->fresh = fresh;
  // What was read from `b` before is a view of the same storage: of what it
  // lends now too, though not what it lent before (#1957).
  std::vector<BindingPtr> views;
  for (const auto &scope : scopes_)
    for (const auto &[name, x] : scope)
      if (x && x != b && !x->region && x->type && holdsSlices(x->type) &&
          (llvm::is_contained(x->holds, b) ||
           llvm::is_contained(x->lenders, b)) &&
          !(fresh && llvm::any_of(x->lenders, [&](const BindingPtr &y) {
              return y->fresh && y->allocator.lock() == b;
            })))
        views.push_back(x);
  Lenders out = {loan};
  if (fresh) {
    loan->allocator = b;
    for (const Node *f = &a; f->kind == NodeKind::Field; f = f->kids[0].get())
      loan->allocatorAt.insert(loan->allocatorAt.begin(), f->text);
    if (!views.empty()) {
      auto seen = std::make_shared<Binding>();
      seen->name = b->name;
      seen->region = seen->shared = true;
      for (const BindingPtr &x : views)
        addLenders(x->lenders, {seen});
      out.push_back(seen);
    }
  } else {
    for (const BindingPtr &x : views)
      addLenders(x->lenders, {loan});
  }
  addLenders(b->lenders, {loan});
  return out;
}

// The local a field path such as `t.a.b` starts from, if it is one.
BindingPtr Gen::fieldRoot(const Node &n) {
  if (n.kind != NodeKind::Field)
    return nullptr;
  const Node *root = &n;
  while (root->kind == NodeKind::Field && !root->kids.empty())
    root = root->kids[0].get();
  if (root->kind != NodeKind::Name || !root->flags.empty())
    return nullptr;
  return lookup(root->text);
}

// What a state lends besides `program`: a loan of its own, so that a write
// of memory it holds is seen by each value read from it (#1920).
void Gen::lendState(const BindingPtr &b) {
  b->selfLoan = std::make_shared<Binding>();
  b->selfLoan->name = "program";
  b->selfLoan->region = b->selfLoan->ofState = true;
  b->lenders.push_back(b->selfLoan);
}

// A part of a state, or of a copy of one, holds the state's slices however
// it is read, so it carries the state's loan.
Gen::Lenders Gen::lendersOf(const Node &n) {
  Lenders out = loansOf(n);
  if (contract_ || ghost_)
    return out;
  const Node *root = &n;
  while (true) {
    const Node *whole = wholeOf(root);
    if (whole->kind == NodeKind::Index && !whole->kids.empty())
      whole = whole->kids[0].get();
    if (whole == root)
      break;
    root = whole;
  }
  if (root->kind == NodeKind::Name)
    if (BindingPtr b = lookup(root->text); b && !b->region) {
      Lenders own = b->lenders;
      if (b->selfLoan)
        own.push_back(b->selfLoan);
      for (const BindingPtr &x : own)
        if (x->ofState)
          addLenders(out, {x});
    }
  return out;
}

// What a value read from `b` borrows: its loans, but for the places that a
// pattern's binder refers through (`Binding::refPlaces`).
Gen::Lenders Gen::heldLenders(const Binding &b) {
  Lenders out = b.lenders;
  llvm::erase_if(out, [&](const BindingPtr &x) {
    return llvm::is_contained(b.refPlaces, x);
  });
  return out;
}

Gen::Lenders Gen::loansOf(const Node &n) {
  auto it = lent_.find(&n);
  if (it != lent_.end())
    return it->second;
  // A name read without `genExpr`, such as the hidden scrutinee of
  // `#payload #match0 Ok`.
  if (n.kind == NodeKind::Name && !contract_ && !ghost_)
    if (BindingPtr b = lookup(n.text)) {
      Lenders out = heldLenders(*b);
      if (b->selfLoan)
        addLenders(out, {b->selfLoan});
      return out;
    }
  return {};
}

// The first of `from` that may end before the program does. The region
// `program` and what module state lends do not (ADR 0120, section 3).
BindingPtr Gen::endsEarly(const Lenders &from) {
  for (const BindingPtr &x : from) {
    if (x->state || x->ofState ||
        (x->region && x->regionOf.empty() && x->name == "program"))
      continue;
    // Bytes that this function may give away do not end with it (ADR 0148).
    if (x->mayGive)
      continue;
    if (!x->kept)
      return x;
    if (BindingPtr y = endsEarly(x->lenders))
      return y;
  }
  return nullptr;
}

// Whether the type of `field` in `record` says that what it holds is from
// `program`.
bool Gen::inProgramField(Type record, llvm::StringRef field) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(record);
  return rt && regionInfo_.programFields.count(
                   cat(rt.getName().split('<').first, ".", field));
}

// Whether every slice in a `t` is from the region `program`, as its type
// says, so that a value of it is lent from nothing that ends. `program` says
// whether the regions of `t` itself are. What an element holds is in no
// region its type names, so its own type decides.
bool Gen::viewsOnlyProgram(Type t, bool program, unsigned depth) {
  if (depth > 8)
    return false;
  if (mlir::isa_and_nonnull<SliceType>(t) && !program)
    return false;
  if (Type e = t ? elementType(t) : Type())
    return viewsOnlyProgram(e, false, depth + 1);
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt)
    return t && !holdsSlices(t) && !mlir::isa<RecType>(t);
  std::string base = rt.getName().split('<').first.str();
  for (auto [i, f] : llvm::enumerate(rt.getFieldNames())) {
    if (rt.isSpecField(i))
      continue;
    if (rt.isLentField(i))
      return false;
    std::string field = cat(base, ".", f.str());
    bool own = regionInfo_.lentFields.count(field) ||
               regionInfo_.regionFields.count(field);
    if (!viewsOnlyProgram(rt.getFieldTypes()[i],
                          own ? program : inProgramField(rt, f), depth + 1))
      return false;
  }
  return true;
}

// A field whose type says `program` is given only what is from it, so that
// whoever reads it may keep it (#1941).
bool Gen::keepsProgram(const Node &value, Type record, llvm::StringRef field,
                       const Lenders &from) {
  if (contract_ || ghost_ || instanceOnly() || !inProgramField(record, field))
    return true;
  BindingPtr x = endsEarly(from);
  if (!x)
    return true;
  fail(value, cat("'", field, "' of '", typeName(record),
                  "' borrows only from 'program', which outlives every call, "
                  "and this is borrowed from ",
                  spellLender(x), ", which may end before the program does",
                  sayProgram(x)));
  return false;
}

std::string Gen::spellLender(const BindingPtr &x) {
  if (x->temporary)
    return "an array made in this call";
  if (x->region && !x->regionOf.empty())
    return cat("what '", x->regionOf, "' borrows from");
  return cat(x->region ? "the region '" : "'", x->name, "'");
}

// How a parameter says that the loan `x` is from `program`, where one can.
std::string Gen::sayProgram(const BindingPtr &x) {
  BindingPtr p = x->region && !x->regionOf.empty() ? lookup(x->regionOf) : x;
  if (!p || p->region || !(p->selfLent || p->isParam) || !p->type)
    return "";
  return cat("; if what '", p->name, "' borrows is from 'program', say so, ",
             "as in '(", p->name, " : borrowed(program) ",
             sema::hasModifier(p->modifiers, "moved") ? "moved " : "",
             typeName(p->type), ")'");
}

// The local array whose own storage `n` names, if it does: a slice of
// it points into the function's frame (#960).
BindingPtr Gen::frameArray(const Node &n) {
  if (contract_ || ghost_ || n.kind != NodeKind::Name || !n.flags.empty())
    return nullptr;
  BindingPtr b = lookup(n.text);
  return b && b->frame ? b : nullptr;
}

// What a slice of the array `n` is lent from (#1763, #1766): the local or
// parameter that `n` names, alone or as a field of a record, or else the
// unnamed storage in this frame that holds it, as a call's result has and
// an element read from a buffer is copied to. `v` is the array or a slice
// of it. Null when it is no array's, or constant data.
BindingPtr Gen::arrayLender(const Node &n, Value v) {
  if (contract_ || ghost_)
    return nullptr;
  if (BindingPtr b = frameArray(n))
    return b;
  while (auto s = v.getDefiningOp<SliceOp>())
    v = s.getBuffer();
  if (!holdsArrays(v.getType()) || isConstantData(v))
    return nullptr;
  const Node *root = wholeOf(&n);
  if (root->kind == NodeKind::Name && root->flags.empty())
    if (BindingPtr b = lookup(root->text)) {
      if (b->state || b->spec || b->region)
        return nullptr;
      if (!b->isParam && mlir::isa<ArrayType>(b->type))
        return b;
      if (BindingPtr l = arraysWithin(b); l || b->arraysOf)
        return l;
    }
  BindingPtr &t = temporaries_[&n];
  if (!t) {
    t = std::make_shared<Binding>();
    t->name = "an unnamed array";
    t->frame = t->temporary = true;
    t->loopDepth = loopDepth_;
  }
  return t;
}

// The name `n` is a field or a payload of, at any depth, or `n` itself.
const Node *Gen::wholeOf(const Node *n) {
  while (true) {
    if (n->kind == NodeKind::Field && !n->kids.empty())
      n = n->kids[0].get();
    else if (n->kind == NodeKind::Apply && n->kids.size() > 1 &&
             n->kids[0]->kind == NodeKind::Name &&
             n->kids[0]->text == "#payload")
      n = n->kids[1].get();
    else
      return n;
  }
}

// `b` names the record or variant `value`, or a part or payload of one, so
// its arrays are that value's: `i.b` in `match s with Inline i` views `s`
// (#1766).
void Gen::nameArrays(const BindingPtr &b, const Node &value) {
  if (contract_ || ghost_ || !holdsArrays(b->type))
    return;
  b->arrayLoan = arrayLender(value, b->value);
  b->arraysOf = true;
}

// The loan of the arrays in `b`, a parameter or a local record. Null for
// a record parameter given a new value, which holds its arrays in this
// frame until it is handed back.
BindingPtr Gen::arraysWithin(const BindingPtr &b) {
  if (b->isParam)
    return mlir::isa<ArrayType>(b->type) || b->value == b->entry ? b->arrayLoan
                                                                 : nullptr;
  if (!b->arrayLoan && !b->arraysOf) {
    b->arrayLoan = std::make_shared<Binding>();
    b->arrayLoan->name = b->name;
    b->arrayLoan->frame = true;
    b->arrayLoan->loopDepth = b->loopDepth;
  }
  return b->arrayLoan;
}

// The same for each array that `n`, with the value `v`, may be.
void Gen::arrayLenders(const Node &n, Value v, Lenders &out) {
  switch (n.kind) {
  case NodeKind::Reading:
  case NodeKind::Sequence:
    arrayLenders(*n.kids.back(), v, out);
    return;
  case NodeKind::Cleanup:
    arrayLenders(*n.kids[0], v, out);
    return;
  case NodeKind::LetIn:
    arrayLenders(*n.kids[4], v, out);
    return;
  case NodeKind::If:
    for (size_t i = 1; i < n.kids.size(); ++i)
      arrayLenders(*n.kids[i], v, out);
    return;
  default:
    if (BindingPtr b = arrayLender(n, v))
      addLenders(out, {b});
  }
}

// Whether `v`, assigned to `b`, views an unnamed array made in a loop
// that `b` outlives: the next iteration reuses its storage (#1766).
bool Gen::outlivesLoop(const BindingPtr &b, const Node &v) {
  if (contract_ || ghost_)
    return false;
  for (const BindingPtr &l : lendersOf(v))
    if (l->temporary && l->loopDepth > b->loopDepth) {
      fail(v, cat("'", b->name,
                  "' outlives the loop's body, and this views an array "
                  "made in it, whose storage the next iteration uses "
                  "again; copy the array into a mutable local declared "
                  "before the loop"));
      return true;
    }
  return false;
}

// The local arrays whose own storage `n`'s value points into. An
// element written with it holds a loan of this frame (#960).
Gen::Lenders Gen::frameLenders(const Node &n) {
  Lenders out;
  for (const BindingPtr &l : lendersOf(n))
    if (l->frame)
      out.push_back(l);
  return out;
}

// Whether `n`'s value is a buffer borrowed as writable.
bool Gen::writable(const Node &n) {
  if (writable_.count(&n))
    return true;
  if (n.kind == NodeKind::Name && !contract_ && !ghost_)
    if (BindingPtr b = lookup(n.text))
      return writableValue(*b);
  return false;
}

// Whether the buffers `b` holds may be written: a borrow that may, or an
// `out` or `inout` parameter, whose fields' buffers may be too. A
// `moved mutable` parameter is the callee's alone, so it may be too, as
// a box's `drop` moves its value out of its slot.
bool Gen::writableValue(const Binding &b) {
  if (b.writable)
    return true;
  if (!b.isParam)
    return false;
  return sema::hasModifier(b.modifiers, "out") ||
         sema::hasModifier(b.modifiers, "inout") ||
         (sema::hasModifier(b.modifiers, "moved") &&
          sema::hasModifier(b.modifiers, "mutable"));
}

// `n` was generated as `other`, a tree made from it.
void Gen::passLenders(const Node &n, const Node &other) {
  if (writable(other))
    writable_.insert(&n);
  Lenders l = lendersOf(other);
  if (l.empty())
    lent_.erase(&n);
  else
    lent_[&n] = std::move(l);
}

// Generates `made` in place of `n`. What its value borrows is recorded on the
// nodes of `made`, and the checks of the code around `n` ask for `n`'s.
R Gen::genInstead(const Node &n, syntax::NodePtr made, Type expected) {
  // A call made in place of one that `wait` was written on waits too.
  if (n.kind == NodeKind::Apply && made->kind == NodeKind::Apply &&
      made->flags.empty())
    for (const char *flag : {kWaitedCall, kUnwaitedCall})
      if (hasFlag(n, flag))
        made->flags = flag;
  const Node &m = *keep(std::move(made));
  R v = genExpr(m, expected);
  if (!v)
    return v;
  passLenders(n, m);
  if (passedOn_.contains(&m))
    passedOn_.insert(&n);
  return v;
}

// What `n`'s value, just generated, is borrowed from: a local that holds
// a borrow, a part of one, or either branch's. A call records its own.
// A copied value, such as an integer read from a borrowed slice, borrows
// nothing.
void Gen::noteLenders(const Node &n, const TV &r) {
  // A record built with a field that holds a buffer holds the storage
  // that field names, so that `{ data = x }` and `x`, or two such
  // records, are not apart (#677). Storage, not a borrow: the record
  // may outlive a local it was built from, as a copy.
  if (!contract_ && !ghost_ && n.kind == NodeKind::RecordLit)
    if (auto rt = mlir::dyn_cast<RecordType>(r.type)) {
      std::vector<BindingPtr> held;
      for (const syntax::NodePtr &f : n.kids) {
        std::optional<unsigned> i = rt.fieldIndex(f->text);
        if (!f->kids.empty() && i && holdsBuffer(rt.getFieldTypes()[*i]))
          addLenders(held, heldBy(*f->kids[0]));
      }
      if (!held.empty())
        held_[&n] = std::move(held);
      // A value that owns its slices, such as a lease built from a slice
      // a `match` took out of one, takes the local slices it is built
      // from: they cannot be used once it is given back (ADR 0100,
      // section 2).
      if (ownsSlices(r.type))
        for (const syntax::NodePtr &f : n.kids) {
          if (f->kids.empty() || f->kids[0]->kind != NodeKind::Name ||
              !f->kids[0]->flags.empty())
            continue;
          BindingPtr b = lookup(f->kids[0]->text);
          if (!b || b->isParam || !mlir::isa<SliceType>(b->type))
            continue;
          Move m{f->kids[0]->loc, "moved into a lease"};
          m.node = f->kids[0].get();
          m.depth = loopDepth_;
          moved_[b] = m;
        }
    }
  // An element of a writable buffer that owns its slices, such as a box,
  // may be written through (ADR 0048): ownership keeps the elements'
  // slices apart.
  if (!contract_ && !ghost_ && n.kind == NodeKind::Index &&
      n.kids[1]->kind != NodeKind::Range && ownsSlices(r.type) &&
      (writable(*n.kids[0]) || writablePath(*n.kids[0]))) {
    writable_.insert(&n);
    // What it holds is lent from the buffer, or the record whose field
    // holds it, while it is live, so the element cannot be replaced
    // under it.
    const Node *root = n.kids[0].get();
    while (root->kind == NodeKind::Field && !root->kids.empty())
      root = root->kids[0].get();
    if (root->kind == NodeKind::Name && root->flags.empty())
      if (BindingPtr b = lookup(root->text)) {
        Lenders l = b->lenders;
        // Read as a value, the element is moved out (ADR 0048, section
        // 6): the buffer keeps an empty slot, so what the element holds
        // is lent only from the buffer's regions, not from the buffer
        // (#961). A borrow of it, `keepElement`, lends the buffer too.
        // A buffer read from a lease, `let s = b.slot`, is lent from
        // the lease too; the element taken out of it is not, only from
        // the regions they share (#1488).
        if (movedOut_.count(&n)) {
          elementRoots_[&n] = b;
          Lenders regions;
          for (const BindingPtr &x : l) {
            if (x->region) {
              addLenders(regions, {x});
              continue;
            }
            for (const BindingPtr &y : x->lenders)
              if (y->region)
                addLenders(regions, {y});
          }
          l = std::move(regions);
        } else
          addLenders(l, {b});
        lent_[&n] = std::move(l);
        lentTypes_.insert(r.type.getAsOpaquePointer());
        return;
      }
  }
  if (!contract_ && !ghost_ && n.kind == NodeKind::Field &&
      n.kids[0]->kind == NodeKind::Index && writable_.count(n.kids[0].get()))
    writable_.insert(&n);
  // A slice of a local array's own storage is lent from the array
  // (#960), so its type may borrow.
  if (n.kind == NodeKind::Index && n.kids[1]->kind == NodeKind::Range &&
      arrayLender(*n.kids[0], r.value))
    lentTypes_.insert(r.type.getAsOpaquePointer());
  if (contract_ || ghost_ || lent_.count(&n) || !mayBorrow(r.type))
    return;
  Lenders l;
  bool w = false;
  switch (n.kind) {
  case NodeKind::Name:
    if (n.flags.empty())
      if (BindingPtr b = lookup(n.text)) {
        l = heldLenders(*b);
        if (b->selfLoan)
          addLenders(l, {b->selfLoan});
        w = writableValue(*b);
      }
    break;
  case NodeKind::Apply:
    // Not a call, which records its own: a constructor, `Ok (lend p)`,
    // or `#payload x Ok` from a match or a `?`. Either holds what its
    // arguments borrow.
    for (size_t i = 1; i < n.kids.size(); ++i) {
      addLenders(l, lendersOf(*n.kids[i]));
      w |= writable(*n.kids[i]);
    }
    break;
  case NodeKind::Field:
    l = lendersOf(*n.kids[0]);
    w = writable(*n.kids[0]);
    // A field of a record taken apart by a match is the arm's own, lent
    // from no local, only from its regions: the fields are apart from
    // each other, so an allocator and a lease it handed out pass to one
    // call.
    if (n.kids[0]->kind == NodeKind::Name && n.kids[0]->flags.empty())
      if (BindingPtr b = lookup(n.kids[0]->text); b && b->taken)
        llvm::erase_if(l, [](const BindingPtr &x) { return !x->region; });
    // A slice read from a local that owns its slices, such as an
    // allocator's lease, is lent from that local: it cannot be given
    // back, freeing the slice, while the slice is used (ADR 0100).
    if (n.kids[0]->kind == NodeKind::Name && n.kids[0]->flags.empty())
      if (BindingPtr b = lookup(n.kids[0]->text))
        if (ownsSlices(b->type) && !b->taken)
          addLenders(l, {b});
    break;
  case NodeKind::Index:
    if (n.kids[1]->kind == NodeKind::Range) {
      l = lendersOf(*n.kids[0]);
      w = writable(*n.kids[0]);
      if (BindingPtr b = arrayLender(*n.kids[0], r.value))
        addLenders(l, {b});
    } else if (viewsStorage(r.type) && !ownsSlicesWithin(r.type)) {
      // A slice the element only shares borrows what the buffer's
      // elements do. It does not point into the bytes that were lent at an
      // address, so it may be used after they are given back (ADR 0148).
      l = lendersOf(*n.kids[0]);
      llvm::erase_if(l, [](const BindingPtr &x) { return x->atAddress; });
    }
    break;
  case NodeKind::ListLit:
    for (const syntax::NodePtr &k : n.kids)
      addLenders(l, lendersOf(*k));
    break;
  case NodeKind::Reading:
  case NodeKind::Sequence:
    l = lendersOf(*n.kids.back());
    w = writable(*n.kids.back());
    break;
  case NodeKind::Cleanup:
    l = lendersOf(*n.kids[0]);
    w = writable(*n.kids[0]);
    break;
  case NodeKind::If:
    w = n.kids.size() > 2;
    for (size_t i = 1; i < n.kids.size(); ++i) {
      addLenders(l, lendersOf(*n.kids[i]));
      w &= writable(*n.kids[i]);
    }
    break;
  case NodeKind::RecordLit: {
    auto rt = mlir::dyn_cast<RecordType>(r.type);
    for (const syntax::NodePtr &f : n.kids) {
      if (f->kids.empty())
        continue;
      addLenders(l, lendersOf(*f->kids[0]));
      // A field that holds a loan lends the record its value's own
      // local too, unless the value is read through another loan,
      // whose lenders it then shares (ADR 0105).
      std::optional<unsigned> i = rt ? rt.fieldIndex(f->text) : std::nullopt;
      if (!i || !rt.isLentField(*i) || lentReads_.count(f->kids[0].get()))
        continue;
      if (BindingPtr root = rootOf(*f->kids[0]))
        addLenders(l, {root});
    }
    break;
  }
  default:
    break;
  }
  // What a record's `borrowed` field holds is read-only, whoever holds the
  // record and whatever name it goes by (ADR 0105).
  if (w && loanIn(n).empty())
    writable_.insert(&n);
  if (!l.empty())
    lent_[&n] = std::move(l);
}

// Whether a value of type `t` can hold a borrow: it is, or holds, a type
// that some call's result borrows, such as the `[u8]` of `result
// (borrowed(m) [u8]) e`. So the error of that result, a copy of a
// field, or a length borrows nothing. With `inCode`, only what code
// keeps counts: a record's spec fields are erased with it.
bool Gen::mayBorrow(Type t, unsigned depth, bool inCode) {
  if (!t)
    return false;
  if (keptTypes_.count(t.getAsOpaquePointer()))
    return true;
  if (copied(t) || depth > 8)
    return false;
  if (lentTypes_.count(t.getAsOpaquePointer()))
    return true;
  if (auto rt = mlir::dyn_cast<RecordType>(t)) {
    if (holdsRegionField(rt))
      return true;
    // A field that holds a loan borrows from its lender (ADR 0105).
    if (!rt.getLentFields().empty())
      return true;
    for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
      if (!(inCode && rt.isSpecField(i)) && mayBorrow(f, depth + 1, inCode))
        return true;
  }
  if (Type e = elementType(t))
    return mayBorrow(e, depth + 1, inCode);
  return false;
}

// Whether the buffer `n` reaches may be written: one a writable name
// holds, a field of an `out` or `inout` record, or a field of an element
// that owns its slices of a writable buffer (ADR 0048).
bool Gen::writablePath(const Node &n) {
  if (writable_.count(&n))
    return true;
  if (n.kind == NodeKind::Name && n.flags.empty() && !contract_ && !ghost_)
    if (BindingPtr b = lookup(n.text))
      return writableBuffer(*b) || writableValue(*b);
  if (n.kind == NodeKind::Field && !n.kids.empty())
    return writablePath(*n.kids[0]);
  return false;
}

// Whether the buffer argument `n` may be written by the callee: a
// writable buffer, as `writablePath` says; a range of one,
// `m.[lo .. hi]`; a `mutable` parameter, which its caller lends for
// writing (`borrowed mutable`); or a field of a `mutable` record. A
// read-only parameter, a local array that is not `mutable` and a 'cast'
// view are not (#1166).
bool Gen::writableArgument(const Node &n) {
  if (writable(n) || writablePath(n))
    return true;
  if (n.kind == NodeKind::Index && n.kids.size() > 1 &&
      n.kids[1]->kind == NodeKind::Range)
    return writableArgument(*n.kids[0]);
  const Node *root = &n;
  while (root->kind == NodeKind::Field && !root->kids.empty())
    root = root->kids[0].get();
  if (root->kind != NodeKind::Name || !root->flags.empty())
    return false;
  BindingPtr b = lookup(root->text);
  if (!b)
    return false;
  if (b->isParam && sema::hasModifier(b->modifiers, "mutable"))
    return true;
  return root != &n && b->isMutable;
}

// Whether the buffer `b` names may be written: an `out` or `inout`
// parameter, or a local holding a borrow whose result type lets it be
// written, as `alloc`'s does.
bool Gen::writableBuffer(const Binding &b) {
  if (b.isParam)
    return sema::hasModifier(b.modifiers, "out") ||
           sema::hasModifier(b.modifiers, "inout");
  return b.writable;
}

// A use of the local `x` after `at`, which keeps its loans alive there
// (ADR 0042): a mention of it later in its scope, in evaluation order,
// which follows the source except around loops. In a loop opened after
// `x` was bound, every use is later, so `at` itself is returned.
// The last source offset in `n`.
size_t Gen::endOffset(const Node &n) {
  size_t end = n.loc.offset;
  syntax::preorder(n, [&](const Node &k) {
    end = std::max<size_t>(end, k.loc.offset);
    return true;
  });
  return end;
}

// Whether the outermost loop in `x`'s scope that holds `at` names `x`: an
// `x` it does not name was last used before the loop. True when no such
// loop is found, as for one that was generated.
bool Gen::loopNames(const Binding &x, const Node &at) {
  const Node *loop = nullptr;
  syntax::preorder(*x.scope, [&](const Node &k) {
    if (loop)
      return false;
    if ((k.kind == NodeKind::For || k.kind == NodeKind::While ||
         k.kind == NodeKind::Spread) &&
        syntax::containsNode(k, [&](const Node &i) { return &i == &at; }))
      loop = &k;
    return !loop;
  });
  return !loop || syntax::containsNode(*loop, [&](const Node &k) {
    return k.kind == NodeKind::Name && k.text == x.name;
  });
}

// With `inLoops`, a loop that holds `at` counts as a use of an `x` bound
// outside it only if it names `x`.
const Node *Gen::usedAfter(const BindingPtr &x, const Node &at, bool inLoops) {
  if (!x->scope)
    return &at;
  if (x->loopDepth < loopDepth_ && (!inLoops || loopNames(*x, at)))
    return &at;
  std::set<const Node *> inside;
  syntax::preorder(at, [&](const Node &k) {
    inside.insert(&k);
    return true;
  });
  // A cleanup, such as a `defer` or a drop, runs after the exit it is
  // attached to, wherever its source is, so a use in one is later unless
  // `at` is in that cleanup itself.
  auto holdsAt = [&](const Node &root) {
    return syntax::containsNode(root, [&](const Node &k) { return &k == &at; });
  };
  auto holdsCopyOfAt = [&](const Node &root) {
    return syntax::containsNode(root, [&](const Node &k) {
      return &k == &at || (k.kind == at.kind && k.loc.offset == at.loc.offset);
    });
  };
  // When `at` is in a cleanup, which runs at an exit of `x`'s scope,
  // everything in the scope has run by then but the cleanups after it,
  // wherever their source is: `defer free b; let s = peek b in let y =
  // s.[0] in y` moves `b` after `s`'s last use (#952, #1009).
  // A `defer` is generated from a copy of its scope, so `at` may be in
  // a copy of the cleanup found here.
  auto cleanupHoldsAt = [&](const Node &root) {
    return syntax::containsNode(root, [&](const Node &k) {
      if (k.kind != NodeKind::Cleanup)
        return false;
      for (size_t i = 1; i < k.kids.size(); ++i)
        if (holdsCopyOfAt(*k.kids[i]))
          return true;
      return false;
    });
  };
  bool atInCleanup = cleanupHoldsAt(*x->scope);
  // `at` and the nodes around it. A match is generated from a copy of its
  // arms, so `at` may stand for the one node here of its kind and place.
  std::set<const Node *> around;
  size_t copies = 0;
  std::function<bool(const Node &, bool)> enter = [&](const Node &k,
                                                      bool copy) {
    bool here = &k == &at ||
                (copy && k.kind == at.kind && k.loc.offset == at.loc.offset);
    copies += here;
    for (const syntax::NodePtr &i : k.kids)
      here |= enter(*i, copy);
    if (here)
      around.insert(&k);
    return here;
  };
  if (!enter(*x->scope, false) && (enter(*x->scope, true), copies != 1))
    around.clear();
  // Of an `if` or a `match` one branch runs, so when `at` is in one, no use
  // in another comes later (#1982).
  auto runsInstead = [&](const Node &k, const Node &kid) {
    return (k.kind == NodeKind::If || k.kind == NodeKind::Match) &&
           around.contains(&k) && !around.contains(&kid) &&
           !around.contains(k.kids[0].get()) && &kid != k.kids[0].get();
  };
  const Node *use = nullptr;
  std::function<void(const Node &, bool)> find = [&](const Node &k,
                                                     bool later) {
    if (use || inside.count(&k))
      return;
    if (k.kind == NodeKind::Name && k.text == x->name &&
        (later || (!atInCleanup && k.loc.offset > at.loc.offset))) {
      use = &k;
      return;
    }
    // A `defer` in the source is generated from a copy of its scope, so
    // `at` may be a copy of a node here: it is the same node if it has
    // the same kind and place.
    // A `defer` whose whole sequence ends before `at` has run by then,
    // as an `inout` binder's write back has after its last use.
    if (!later && k.kind == NodeKind::Sequence && k.kids.size() == 2 &&
        k.kids[0]->kind == NodeKind::Defer && !holdsCopyOfAt(k) &&
        endOffset(k) < at.loc.offset) {
      for (const syntax::NodePtr &d : k.kids[0]->kids)
        find(*d, false);
      find(*k.kids[1], false);
      return;
    }
    // A `defer` inside the scope of the one whose cleanup holds `at` is
    // registered later, so its cleanup runs before `at` does.
    if (atInCleanup && k.kind == NodeKind::Sequence && k.kids.size() == 2 &&
        k.kids[0]->kind == NodeKind::Defer && cleanupHoldsAt(*k.kids[1])) {
      find(*k.kids[1], later);
      return;
    }
    if (k.kind == NodeKind::Defer && !holdsCopyOfAt(k))
      later = true;
    // What the cleanup that holds `at` follows, inner cleanups included,
    // has run by then.
    size_t first = 0;
    if (k.kind == NodeKind::Cleanup)
      for (size_t i = 1; i < k.kids.size(); ++i)
        if (holdsCopyOfAt(*k.kids[i]))
          first = i;
    for (size_t i = first; i < k.kids.size(); ++i) {
      if (runsInstead(k, *k.kids[i]))
        continue;
      bool cleanup =
          k.kind == NodeKind::Cleanup && i > 0 && !holdsAt(*k.kids[i]);
      find(*k.kids[i], later || cleanup);
    }
  };
  find(*x->scope, false);
  return use;
}

// A closure that captures `b` as `inout`, is in scope, and is used after
// `at`, if any, with that use (ADR 0044, section 6).
std::pair<BindingPtr, const Node *> Gen::writerOf(const BindingPtr &b,
                                                  const Node &at) {
  for (const auto &scope : scopes_)
    for (const auto &[name, x] : scope)
      if (x != b && !internalName(name) &&
          (std::any_of(x->refs.begin(), x->refs.end(),
                       [&](const auto &r) { return r.second == b; }) ||
           (!x->refMode.empty() && x->refMode == "inout" &&
            llvm::is_contained(x->lenders, b))))
        if (const Node *use = usedAfter(x, at))
          return {x, use};
  return {nullptr, nullptr};
}

// A named local that borrows from `b`, is in scope, and is used after
// `at`, if any, with that use.
std::pair<BindingPtr, const Node *> Gen::borrowerOf(const BindingPtr &b,
                                                    const Node &at) {
  for (const auto &scope : scopes_)
    for (const auto &[name, x] : scope)
      if (x != b && !internalName(name) &&
          llvm::find(x->lenders, b) != x->lenders.end())
        if (const Node *use = usedAfter(x, at))
          return {x, use};
  return {nullptr, nullptr};
}

// Why `x`'s loan is still alive at `at`.
std::string Gen::stillUsed(const BindingPtr &x, const Node &at,
                           const Node *use) {
  if (use == &at)
    return cat("'", x->name,
               "' was bound outside this loop, so its borrow "
               "lasts through the loop");
  return cat("'", x->name, "' is used later, at ", where(*use));
}

// The buffer written through, when it is a plain slice: a write through a
// cast view's face, or into bytes that have faces, says itself which bytes it
// wrote (ADR 0130). A store to atomic cells does not.
Value Gen::plainSlice(Value by) {
  auto t = by ? mlir::dyn_cast<SliceType>(by.getType()) : SliceType();
  return t && mlir::isa<IntType, mlir::FloatType>(t.getElementType()) ? by
                                                                      : Value();
}

bool Gen::forgetBuffers(Location l, Value v, Type t, Type elem,
                        llvm::ArrayRef<Value> except, Value by,
                        llvm::function_ref<bool(const StorageKey &)> known) {
  if (!v || !t)
    return false;
  if (auto st = mlir::dyn_cast<SliceType>(t)) {
    if (elem && st.getElementType() != elem)
      return false;
    StorageKey self = storageKey(v);
    if (llvm::any_of(except,
                     [&](Value e) { return e && storageKey(e) == self; }))
      return false;
    if (known && known(self))
      return true;
    auto h = create<contract::HavocOthersOp>(l, v, v, plainSlice(by), Value(),
                                             Value(), Value());
    h->setAttr("pia.lent", b_.getUnitAttr());
    return false;
  }
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || !holdsSlice(rt))
    return false;
  bool left = false;
  for (auto [j, name] : llvm::enumerate(rt.getFieldNames())) {
    Type ft = rt.getFieldTypes()[j];
    if (rt.isSpecField(j) || !holdsSlice(ft))
      continue;
    auto f = create<FieldOp>(l, ft, v, name);
    if (!forgetBuffers(l, f.getResult(), ft, elem, except, by, known))
      continue;
    left = true;
    // Left in, an unused read would keep the record alive in the proof.
    if (f->use_empty())
      f->erase();
  }
  return left;
}

// Whether the buffer `key`, which the record `x` holds, is one that another
// binding names, so that what a write does to it is known without `x`
// (#2370). `x` borrows from whatever lent any of its fields, so a write to
// one of them would forget the rest: in `{ a = a; b = b }`, a write to `b`
// says nothing of `a`. The binding's own loans say whether the write
// reaches it, and forgetLoans follows those too. `written` are the bindings
// the write started from: of what they name, only the buffer that `by`
// writes is followed by the verifier.
bool Gen::namedApart(const Binding &x, const StorageKey &key, Value by,
                     const std::set<Binding *> &written,
                     const std::set<Binding *> *rebound) {
  // What `x` did not take from another value is its own to forget.
  if (!x.value || storageKey(x.value).first == key.first)
    return false;
  // forgetBuffers says nothing of a fixed array, so one that borrows is not
  // followed.
  Type leaf = key.first.getType();
  for (llvm::StringRef name : key.second)
    leaf = mlir::cast<RecordType>(leaf)
               .getFieldTypes()[*mlir::cast<RecordType>(leaf).fieldIndex(name)];
  bool slice = mlir::isa<SliceType>(leaf);
  bool direct = by && storageKey(by).first == key.first;
  bool named = false;
  for (const auto &scope : scopes_)
    for (const auto &[name, y] : scope) {
      if (!y || y.get() == &x || !y->value || !y->type || y->closure)
        continue;
      StorageKey its = storageKey(y->value);
      if (its.first != key.first || its.second.size() > key.second.size() ||
          !std::equal(its.second.begin(), its.second.end(), key.second.begin()))
        continue;
      if (moved_.contains(y) || (rebound && rebound->contains(y.get())) ||
          (!direct && written.contains(y.get())) ||
          (!slice && !y->lenders.empty()))
        return false;
      named = true;
    }
  return named;
}

// The storage of each slice `v`, of type `t`, holds: itself, or every
// slice among its fields.
void Gen::sliceLeaves(Location l, Value v, Type t,
                      llvm::SmallVectorImpl<Value> &out,
                      llvm::SmallVectorImpl<mlir::Operation *> &made) {
  if (!v || !t)
    return;
  if (mlir::isa<SliceType>(t)) {
    out.push_back(fieldSource(bufferOf(v)));
    return;
  }
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || !holdsSlice(rt))
    return;
  for (auto [j, name] : llvm::enumerate(rt.getFieldNames())) {
    Type ft = rt.getFieldTypes()[j];
    if (rt.isSpecField(j) || !holdsSlice(ft))
      continue;
    auto f = create<FieldOp>(l, ft, v, name);
    made.push_back(f);
    sliceLeaves(l, f.getResult(), ft, out, made);
  }
}

// Whether every buffer in `self` is one of the buffers `x` holds.
bool Gen::holdsEach(Location l, const Binding &x, llvm::ArrayRef<Value> self) {
  if (self.empty() || !x.value || !x.type)
    return false;
  llvm::SmallVector<Value> held;
  llvm::SmallVector<mlir::Operation *> made;
  sliceLeaves(l, x.value, x.type, held, made);
  std::vector<StorageKey> keys;
  for (Value h : held)
    keys.push_back(storageKey(h));
  eraseDeadFields(made);
  return llvm::all_of(self, [&](Value v) {
    return v && llvm::is_contained(keys, storageKey(v));
  });
}

// Erases the ops in `made` that nothing uses, last made first.
void Gen::eraseDeadFields(llvm::ArrayRef<mlir::Operation *> made) {
  for (mlir::Operation *op : llvm::reverse(made))
    if (op->use_empty())
      op->erase();
}

// Whether `b` borrows, directly or through another borrower, from a
// value whose storage a write through `b` could reach: not a region or
// an arena, whose loans are fresh memory, unless the region is a state's.
bool Gen::lendsStorage(const BindingPtr &b) {
  std::vector<BindingPtr> work(b->lenders.begin(), b->lenders.end());
  std::set<Binding *> seen = {b.get()};
  while (!work.empty()) {
    BindingPtr x = work.back();
    work.pop_back();
    if (!x || !seen.insert(x.get()).second || x->kept ||
        (!x->ofState && !x->shared && (x->region || x->arena)))
      continue;
    return true;
  }
  return false;
}

// Whether a value of type `t` holds a slice code keeps, in itself, in a
// field, or in an array.
bool Gen::viewsStorage(Type t, unsigned depth) {
  if (!t || depth > 8)
    return false;
  if (mlir::isa<SliceType>(t))
    return true;
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return viewsStorage(a.getElementType(), depth + 1);
  if (auto rt = mlir::dyn_cast<RecordType>(t))
    for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
      if (!rt.isSpecField(i) && viewsStorage(f, depth + 1))
        return true;
  return false;
}

// Whether `t` is, or has a field that is, a buffer whose elements hold
// slices. With `shared`, only slices the elements do not own count: an
// owned slice is reached through its element alone (ADR 0048).
bool Gen::holdsViews(Type t, bool shared, unsigned depth) {
  if (!t || depth > 8)
    return false;
  if (Type e = elementType(t))
    return viewsStorage(e) && !(shared && ownsSlicesWithin(e));
  if (auto rt = mlir::dyn_cast<RecordType>(t))
    for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
      if (!rt.isSpecField(i) && holdsViews(f, shared, depth + 1))
        return true;
  return false;
}

// The type of a place, a name with fields read from it and indexing,
// and its root. `element` says an element that holds slices it does not
// own was read on the way.
Type Gen::placeType(const Node &n, BindingPtr &root, bool &element) {
  if (n.kind == NodeKind::Name) {
    root = n.flags.empty() ? lookup(n.text) : nullptr;
    return root ? root->type : Type();
  }
  if (n.kids.empty())
    return Type();
  if (n.kind == NodeKind::Field) {
    auto rt = mlir::dyn_cast_or_null<RecordType>(
        placeType(*n.kids[0], root, element));
    std::optional<unsigned> i = rt ? rt.fieldIndex(n.text) : std::nullopt;
    return i ? Type(rt.getFieldTypes()[*i]) : Type();
  }
  if (n.kind != NodeKind::Index)
    return Type();
  Type t = placeType(*n.kids[0], root, element);
  Type e = t ? elementType(t) : Type();
  if (!e || n.kids[1]->kind == NodeKind::Range)
    return e ? t : Type();
  element |= holdsViews(t, /*shared=*/true);
  return e;
}

// The bindings whose storage the value of `n`, an expression in code, may
// view: every one it names, except where it reads only a number. A name
// bound inside `n` stands for the names in what it is bound to. Inside a
// loop's body `loop`, not generated yet, a name it binds is looked up
// there, and `inner` is set when that is an array of its own.
void Gen::viewedBy(const Node &n, Viewed &out, const Node *loop, bool *inner,
                   std::set<std::string> *seen, bool inCall) {
  if (n.kind == NodeKind::Name || n.kind == NodeKind::Field ||
      n.kind == NodeKind::Index) {
    BindingPtr root;
    bool element = false;
    Type t = placeType(n, root, element);
    if (root) {
      if (!t || mlir::isa<ArrayType>(t) || viewsStorage(t)) {
        if (element) {
          out.element = true;
          addLenders(out.from, root->cells);
        } else {
          out.element |= root->fromCells ||
                         (inCall && holdsViews(root->type, /*shared=*/true));
          addLenders(out.from, {root});
          if (!inCall || !holdsViews(t, /*shared=*/true))
            addLenders(out.whole, {root});
        }
      }
      return;
    }
    if (n.kind == NodeKind::Name) {
      if (!loop || !seen || !seen->insert(n.text).second)
        return;
      const Node *let = firstNode(*loop, [&](const Node &k) {
        return k.kind == NodeKind::LetIn && k.text == n.text &&
               k.kids.size() > 3;
      });
      if (let) {
        if (inner && firstNode(*let->kids[1], [](const Node &k) {
              return k.kind == NodeKind::ArrayType;
            }))
          *inner = true;
        viewedBy(*let->kids[3], out, loop, inner, seen, inCall);
        return;
      }
      // Bound by a pattern: whatever the loop names.
      if (syntax::containsNode(*loop, [&](const Node &k) {
            return k.kind == NodeKind::PVar && k.text == n.text;
          })) {
        if (inner)
          *inner = true;
        viewedBy(*loop, out, nullptr, nullptr, nullptr, /*inCall=*/true);
      }
      return;
    }
    // An index is a number: only what is indexed may be viewed.
    viewedBy(*n.kids[0], out, loop, inner, seen, inCall);
    return;
  }
  bool call = inCall;
  if (n.kind == NodeKind::Apply && !n.kids.empty()) {
    const Node &f = *n.kids[0];
    if (f.kind == NodeKind::Name && f.text == "len" && !lookup(f.text))
      return;
    call |= !(f.kind == NodeKind::Name && types_.isCtorName(f.text));
    out.element |= loop ? mayPassOn(f) : passedOn_.count(&n) > 0;
  }
  for (const syntax::NodePtr &k : n.kids)
    if (k)
      viewedBy(*k, out, loop, inner, seen, call);
}

// Whether the result of a call to `sig` may be a slice it was given, or a
// view of one, with no loan in its type that says so (#1810).
bool Gen::passesOn(const sema::FuncSig &sig) {
  return sig.resultLender.empty() && sig.resultRegions.empty() && sig.result &&
         holdsSlices(sig.result) &&
         llvm::any_of(sig.params, [](const sema::Param &p) {
           return !p.spec && !p.isStatic && p.regions.empty() && p.type &&
                  (holdsArrays(p.type) || holdsSlices(p.type));
         });
}

// The same for a call of `f` that is not generated yet, by any function
// it may name.
bool Gen::mayPassOn(const Node &f) {
  const Node *g = &f;
  if (g->kind == NodeKind::Instantiate && !g->kids.empty())
    g = g->kids[0].get();
  return g->kind == NodeKind::Name &&
         llvm::any_of(overloadSet(g->text),
                      [&](const sema::FuncSig *s) { return passesOn(*s); });
}

// `b` was bound to, or its elements were given, a value that views `v`.
// With `owned`, the element owns its slices: storing it moved them, so
// only an array, or a slice the caller lent, is still reached another
// way.
void Gen::addViews(const BindingPtr &b, const Viewed &v, bool owned) {
  auto stays = [](const Binding &x) {
    return x.frame || (x.isParam && mlir::isa<SliceType>(x.type) &&
                       !sema::hasModifier(x.modifiers, "moved"));
  };
  for (const BindingPtr &x : v.from)
    if (x && !x->region && (!owned || stays(*x)))
      addLenders(b->cells, {x});
}

// Every binding whose storage `from` reaches, through loans and copies,
// and with `cells` through the slices in elements. Two loans from a
// region or an arena are fresh memory, so those are not storage shared.
std::set<const Binding *> Gen::storageReached(const Lenders &from, bool cells) {
  std::set<const Binding *> out;
  Lenders work = from;
  while (!work.empty()) {
    BindingPtr x = work.back();
    work.pop_back();
    if (!x || x->region || x->arena || x->selfLent ||
        !out.insert(x.get()).second)
      continue;
    work.insert(work.end(), x->lenders.begin(), x->lenders.end());
    work.insert(work.end(), x->holds.begin(), x->holds.end());
    if (cells)
      work.insert(work.end(), x->cells.begin(), x->cells.end());
  }
  return out;
}

bool Gen::meet(const std::set<const Binding *> &a,
               const std::set<const Binding *> &b) {
  return llvm::any_of(a, [&](const Binding *x) { return b.count(x); });
}

// The storage of `written`, or of what it borrows from, was written at
// elements of type `elem` (null for any type): the slices in elements,
// or taken out of one, that may view it have unknown contents now. `by`
// is the buffer written, if one is, which the verifier follows itself.
// `self`, an argument of a call, has what the callee's contract says.
void Gen::forgetViews(Location l, const Lenders &written, Type elem, Value by,
                      const Binding *self) {
  if (contract_ || ghost_)
    return;
  std::set<const Binding *> storage;
  bool found = false;
  for (const auto &scope : scopes_)
    for (const auto &[name, x] : scope) {
      if (!x || x->cells.empty() || x.get() == self || !x->value)
        continue;
      if (!found)
        storage = storageReached(written, /*cells=*/false);
      found = true;
      if (meet(storageReached(x->cells, /*cells=*/true), storage))
        forgetViewed(l, x->value, x->type, elem, by, x->fromCells);
    }
}

void Gen::forgetViewed(Location l, Value v, Type t, Type elem, Value by,
                       bool whole) {
  bool header = elem && viewsStorage(elem);
  if (Type e = elementType(t)) {
    bool nested = viewsStorage(e);
    // A write of slices changes what a slice reads only where that is
    // slices of the same type; any other write only what the innermost
    // read.
    if (nested ? header && !holdsElements(e, elem) : header || !whole)
      return;
    if (!nested && by && storageKey(v) == storageKey(by))
      return;
    auto h = create<contract::HavocOthersOp>(l, v, v, Value(), Value(), Value(),
                                             Value());
    h->setAttr("pia.lent", b_.getUnitAttr());
    if (nested && !header)
      h->setAttr("pia.cells", b_.getUnitAttr());
    return;
  }
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || !(whole ? viewsStorage(rt) : holdsViews(rt)))
    return;
  for (auto [j, name] : llvm::enumerate(rt.getFieldNames())) {
    Type ft = rt.getFieldTypes()[j];
    if (!rt.isSpecField(j) && (whole ? viewsStorage(ft) : holdsViews(ft)))
      forgetViewed(l, create<FieldOp>(l, ft, v, name).getResult(), ft, elem, by,
                   whole);
  }
}

// Whether a value of type `t` holds a buffer of `elem`s.
bool Gen::holdsElements(Type t, Type elem, unsigned depth) {
  if (!t || depth > 8)
    return false;
  if (Type e = elementType(t))
    return e == elem || holdsElements(e, elem, depth + 1);
  if (auto rt = mlir::dyn_cast<RecordType>(t))
    return llvm::any_of(rt.getFieldTypes(), [&](Type f) {
      return holdsElements(f, elem, depth + 1);
    });
  return false;
}

// The element types of the buffers a call may write through an argument
// of type `t`: not those only an element's shared slice reaches.
void Gen::writtenElements(Type t, llvm::SmallVectorImpl<Type> &out,
                          unsigned depth) {
  if (!t || depth > 8)
    return;
  if (Type e = elementType(t)) {
    if (!llvm::is_contained(out, e))
      out.push_back(e);
    if (ownsSlicesWithin(e))
      writtenElements(e, out, depth + 1);
    return;
  }
  if (auto rt = mlir::dyn_cast<RecordType>(t))
    for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
      if (!rt.isSpecField(i))
        writtenElements(f, out, depth + 1);
}

// `b`'s elements were given `v`, or a call stored in them what `v` views.
void Gen::viewsOf(const BindingPtr &b, const Node &v) {
  if (contract_ || ghost_ || !b || !holdsViews(b->type))
    return;
  Viewed views;
  viewedBy(v, views);
  addViews(b, views, !holdsViews(b->type, /*shared=*/true));
  noteSelfView(b, views);
}

// Marks a record given elements, or with `buffers` other fields, that may
// view what the rest of it does.
void Gen::noteSelfView(const BindingPtr &b, const Viewed &v, bool buffers) {
  if (!mlir::isa<RecordType>(b->type) || !holdsViews(b->type, /*shared=*/true))
    return;
  if (buffers) {
    b->viewsSelf |= meet(storageReached(b->cells, /*cells=*/true),
                         storageReached(v.whole, /*cells=*/false));
    addLenders(b->buffers, v.whole);
    return;
  }
  std::set<const Binding *> own = storageReached(b->buffers, /*cells=*/false);
  own.insert(b.get());
  b->viewsSelf |= meet(storageReached(v.whole, /*cells=*/false), own);
}

// `b`, or its field of type `field`, was given the value of `v`: it may
// hold elements with slices, or a slice that came out of one.
void Gen::rebound(const BindingPtr &b, const Node &v, Type field) {
  if (contract_ || ghost_ || !b || !viewsStorage(b->type))
    return;
  if (auto rt = mlir::dyn_cast<RecordType>(b->type);
      rt && !field && v.kind == NodeKind::RecordLit) {
    for (const syntax::NodePtr &f : v.kids)
      if (std::optional<unsigned> i = rt.fieldIndex(f->text);
          i && !f->kids.empty() && !rt.isSpecField(*i))
        rebound(b, *f->kids[0], rt.getFieldTypes()[*i]);
    return;
  }
  Viewed views;
  viewedBy(v, views);
  bool nested = holdsViews(b->type);
  if (nested && field && !holdsViews(field))
    noteSelfView(b, views, /*buffers=*/true);
  if (field ? !holdsViews(field) && !views.element : !nested && !views.element)
    return;
  b->fromCells |= views.element;
  if (field)
    noteSelfView(b, views);
  else
    for (const BindingPtr &x : views.whole) {
      b->viewsSelf |= x->viewsSelf;
      addLenders(b->buffers, x->buffers);
    }
  addViews(b, views, nested && !holdsViews(b->type, /*shared=*/true));
}

// The start of a loop's body: an element it stores views, from the next
// iteration on, what the store's value does, also ahead of the store;
// and an array the body makes is made again in the same storage, so an
// element that kept a slice of it has unknown contents.
void Gen::enterLoop(Location l, const Node &body) {
  if (contract_ || ghost_)
    return;
  enterWithStates(body);
  std::set<Binding *> remade;
  auto store = [&](const Node &place, const Node &value, bool assigned) {
    BindingPtr h = rootOf(place);
    if (!h || !viewsStorage(h->type))
      return;
    Viewed v;
    bool inner = false;
    std::set<std::string> seen;
    viewedBy(value, v, &body, &inner, &seen);
    // `h` itself views it too: a write of either, also ahead of the store,
    // is seen by the other (#1965).
    // An element stored is not the buffer: `cells` has what it views.
    bool whole = !syntax::containsNode(place, [](const Node &k) {
      return k.kind == NodeKind::Index;
    }) && (assigned || !mlir::isa<SliceType>(h->type));
    if (whole && !h->region && sharesSlices(h->type, /*sealedOnly=*/true))
      for (const BindingPtr &x : v.whole)
        if (x != h && !x->region && x->type && mayView(h->type, x->type) &&
            (holdsArrays(x->type) ||
             sharesSlices(x->type, /*sealedOnly=*/false))) {
          auto loan = std::make_shared<Binding>();
          loan->name = x->name;
          loan->region = loan->shared = true;
          addLenders(h->lenders, {loan});
          addLenders(x->lenders, {loan});
        }
    if (!holdsViews(h->type) && !v.element)
      return;
    h->fromCells |= v.element && !holdsViews(h->type);
    addViews(h, v, !holdsViews(h->type, /*shared=*/true));
    if (inner)
      remade.insert(h.get());
  };
  syntax::preorder(body, [&](const Node &n) {
    if (n.kind == NodeKind::Assign && n.kids.size() > 1)
      store(*n.kids[0], *n.kids[1], /*assigned=*/true);
    if (n.kind != NodeKind::Apply || n.kids.empty())
      return true;
    const Node *f = n.kids[0].get();
    if (f->kind == NodeKind::Instantiate && !f->kids.empty())
      f = f->kids[0].get();
    if (f->kind != NodeKind::Name)
      return true;
    for (sema::FuncSig *sig : overloadSet(f->text))
      for (size_t i = 0; i < sig->params.size() && i + 1 < n.kids.size(); ++i) {
        const sema::Param &p = sig->params[i];
        for (size_t j = 0; j < sig->params.size() && j + 1 < n.kids.size(); ++j)
          if (j != i && (sig->params[j].name == p.lender ||
                         (writes(p) && shareRegion(p, sig->params[j]))))
            store(*n.kids[i + 1], *n.kids[j + 1], /*assigned=*/false);
      }
    return true;
  });
  for (const auto &scope : scopes_)
    for (const auto &[name, x] : scope)
      if (x && remade.count(x.get()) && x->value)
        forgetViewed(l, x->value, x->type, Type(), Value(), x->fromCells);
}

// What a value stored in an element of type `elem` borrows, which the
// buffer then does: every loan of a slice the element only shares
// (#1716), and of one it owns, this frame's storage (#960).
Gen::Lenders Gen::elementLenders(const Node &n, Type elem) {
  if (viewsStorage(elem) && !ownsSlicesWithin(elem))
    return lendersOf(n);
  return frameLenders(n);
}

// `from` is lent to `b`: where `b` is a buffer, to its elements alone.
void Gen::lendElements(const BindingPtr &b, const Lenders &from) {
  if (b->type && mlir::isa<ArrayType, SliceType>(b->type))
    for (const BindingPtr &x : from)
      if (!llvm::is_contained(b->lenders, x))
        b->elementLoans.push_back(x);
  addLenders(b->lenders, from);
}

// The buffer `n` names, itself or a range of it. Null for anything else.
BindingPtr Gen::bufferNamed(const Node &n) {
  const Node *r = &n;
  while (r->kind == NodeKind::Index && r->kids.size() > 1 &&
         r->kids[1]->kind == NodeKind::Range)
    r = r->kids[0].get();
  BindingPtr b =
      r->kind == NodeKind::Name && r->flags.empty() ? lookup(r->text) : nullptr;
  return b && b->type && mlir::isa<ArrayType, SliceType>(b->type) ? b : nullptr;
}

// `from` is lent to an element of `b`'s storage. That storage may be
// another value's, whose elements then hold the loan too: in `let s :
// mutable = c.slot in s.[0] <- v`, what `v` borrows is lent to `c`, and
// to a box made from it (#1799).
void Gen::lendInto(const BindingPtr &b, const Lenders &from) {
  lendElements(b, from);
  if (from.empty() || contract_ || ghost_)
    return;
  std::vector<BindingPtr> work = {b};
  std::set<Binding *> seen = {b.get()};
  for (const BindingPtr &x : from)
    seen.insert(x.get());
  while (!work.empty()) {
    BindingPtr x = work.back();
    work.pop_back();
    Lenders storage = x->holds;
    addLenders(storage, x->lenders);
    for (const BindingPtr &y : storage) {
      if (y->region || y->selfLent || !y->type || !holdsViews(y->type) ||
          !seen.insert(y.get()).second)
        continue;
      lendElements(y, from);
      work.push_back(y);
    }
  }
}

// An element of `lender`'s storage was just written, of type `elem`, so
// what a live loan of it knew of that storage is stale: each borrower's
// buffers of that element type take unknown elements, and every buffer
// of a borrower of a plain slice, which may view it as another type
// (`cast`, ADR 0100). Before this, a read through the loan could prove
// the value it held before the write.
//
// A slice such as `let s = xs.[0 .. 1]` holds its buffer's storage with no
// loan. The verifier sees a write to either in both, but a loan of one is
// a loan of the other, so the loans of both are followed (#1810). Reached
// that way, a borrower read from the same record as `by` keeps what it
// knew: it is the buffer written, which the verifier follows, or another
// field's, and a record's buffers are apart. And however it is reached, a
// borrower that is a part of `by` itself, as `xs.[1 ..]` is of a local array
// `xs`, or a record that holds one, is written where the verifier sees it
// (#2588).
//
// `skip`, a borrower that did the writing, and the storage `except` it
// writes keep what they know: wroteThrough forgets the rest of its
// lenders' loans. A null `elem` is any type.
void Gen::forgetBorrowers(Location l, const BindingPtr &lender, Type elem,
                          llvm::ArrayRef<Value> except, Binding *skip,
                          bool castsOnly, Value by) {
  forgetLoans(l, lender, elem, except, skip, castsOnly, by, nullptr);
}

// The same for a write by a call, which gave the bindings in `rebound` new
// values that its postconditions describe.
void Gen::forgetCallLoans(Location l, const BindingPtr &lender, Type elem,
                          Value by, const std::set<Binding *> &rebound) {
  forgetLoans(l, lender, elem, {}, nullptr, /*castsOnly=*/false, by, &rebound);
}

void Gen::forgetLoans(Location l, const BindingPtr &lender, Type elem,
                      llvm::ArrayRef<Value> except, Binding *skip,
                      bool castsOnly, Value by,
                      const std::set<Binding *> *rebound) {
  if (contract_ || ghost_ || !lender)
    return;
  bool bytes = mlir::isa_and_nonnull<SliceType>(lender->type);
  std::vector<LoanWork> work = {{lender, bytes, false}};
  std::set<Binding *> seen = {lender.get()};
  if (skip)
    seen.insert(skip);
  if (bytes)
    for (const BindingPtr &x : lender->holds)
      if (x->type && seen.insert(x.get()).second)
        work.push_back({x, mlir::isa<SliceType>(x->type), true});
  // A parameter's own loan is a loan of its storage.
  for (size_t i = 0, n = work.size(); i < n; ++i)
    if (BindingPtr own = work[i].lender->selfLoan;
        own && seen.insert(own.get()).second)
      work.push_back({own, work[i].any, true});
  const std::set<Binding *> written = seen;
  while (!work.empty()) {
    LoanWork from = work.back();
    work.pop_back();
    for (const auto &scope : scopes_)
      for (const auto &[name, x] : scope) {
        if (!x || seen.count(x.get()) || x->closure)
          continue;
        bool lent = llvm::is_contained(x->lenders, from.lender);
        if (!lent && !(x->type && mlir::isa<SliceType>(x->type) &&
                       llvm::is_contained(x->holds, from.lender)))
          continue;
        seen.insert(x.get());
        work.push_back({x, from.any || !lent, from.held || !lent});
        // A task borrows nothing of a state (checkTaskLoans): only the slot
        // it lies in may be from one.
        if (!internalName(name) && !moved_.count(x) && itemNow_ &&
            !lender->state && !lender->ofState && isConcurrent(x->type) &&
            !lentInParts_.contains(lender.get()))
          failAt(*itemNow_, l,
                 cat("'", lender->name, "' is lent to '", x->name,
                     "', so nobody writes it until '", x->name,
                     "' is consumed: a task that reads it runs beside "
                     "this one"));
        if (!lent || (rebound && rebound->count(x.get())) ||
            (castsOnly && !castSource(bufferOf(x->value))))
          continue;
        if ((from.held || rebound) && by && x->value &&
            mlir::isa<SliceType>(x->type) &&
            storageKey(x->value).first == storageKey(by).first)
          continue;
        const Binding &holder = *x;
        forgetBuffers(l, x->value, x->type, from.any ? Type() : elem, except,
                      by, [&](const StorageKey &key) {
                        return (by && key == storageKey(by)) ||
                               namedApart(holder, key, by, written, rebound);
                      });
      }
  }
}

// A lambda that writes a variable it captures, or a value that holds one.
bool Gen::writesCaptures(Type t, unsigned depth) {
  if (!t || depth > 8)
    return false;
  if (writingClosures_.count(t.getAsOpaquePointer()))
    return true;
  auto rt = mlir::dyn_cast<RecordType>(t);
  return rt && llvm::any_of(rt.getFieldTypes(), [&](Type f) {
           return writesCaptures(f, depth + 1);
         });
}

// The argument `a` is moved to the parameter `i` of `sig`, which `where`
// keeps out of sight: `from`, what it borrows, stands together as one more
// lender (Binding::kept).
bool Gen::keptOutOfSight(const sema::FuncSig &sig, size_t i, const Node &a,
                         const std::string &where, Lenders &from) {
  // What such a lambda writes, its maker reads back after each call it can
  // see; it sees none of the calls of one that is kept.
  if (writesCaptures(sig.params[i].type)) {
    fail(a, cat("'", sig.name, "' keeps '", sig.params[i].name, "' in ", where,
                ", out of sight, so what is moved there may not be a "
                "lambda that captures an 'inout' variable; capture it "
                "'moved', and return its value"));
    return false;
  }
  if (from.empty())
    return true;
  auto kept = std::make_shared<Binding>();
  kept->name = sig.params[i].name;
  kept->kept = true;
  kept->lenders = from;
  from.push_back(kept);
  return true;
}

// A value of type `t` keeps loans whatever its type shows, and so does what
// a match takes out of it, as `c` in `Ok c`.
void Gen::keepsType(Type t) {
  keptTypes_.insert(t.getAsOpaquePointer());
  if (auto rt = mlir::dyn_cast<RecordType>(t); rt && types_.isVariant(rt))
    for (Type f : rt.getFieldTypes())
      if (mlir::isa<RecordType>(f))
        keptTypes_.insert(f.getAsOpaquePointer());
}

// Whether a value of type `t` may hold a loan that its fields do not show, as
// a coroutine holds what its body borrows. Some function returns or writes
// one as `borrowed(x)`, and only that says so (#2129).
bool Gen::hidesLoans(Type t, unsigned depth) {
  if (!t || depth > 8)
    return false;
  if (Type e = elementType(t))
    return hidesLoans(e, depth + 1);
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt)
    return false;
  llvm::StringRef base = rt.getName().split('<').first;
  auto it = hiding_.find(base.str());
  if (it == hiding_.end())
    it = hiding_.find(base.substr(base.rfind('.') + 1).str());
  // A slice from any region but `program`, or a field that is a loan, shows
  // that the value borrows, and the checks of the callee follow it.
  if (it != hiding_.end() && viewsOnlyProgram(rt, false) &&
      !holdsLentReferences(rt)) {
    const sema::Instance *in = types_.instanceOf(rt);
    if (it->second || !in ||
        llvm::any_of(in->args, [&](Type a) { return canBorrow(a, depth + 1); }))
      return true;
  }
  for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
    if (!rt.isSpecField(i) && hidesLoans(f, depth + 1))
      return true;
  return false;
}

// Whether a value of type `t` can hold any loan that ends before the program
// does, shown or not. A type nobody knows more of, such as a type parameter,
// can.
bool Gen::canBorrow(Type t, unsigned depth) {
  if (t && copied(t))
    return false;
  if (!t || depth > 8 || !viewsOnlyProgram(t, false) || hidesLoans(t, depth))
    return true;
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt)
    return !elementType(t) || canBorrow(elementType(t), depth + 1);
  for (auto [i, f] : llvm::enumerate(rt.getFieldTypes())) {
    Type e = elementType(f);
    if (!rt.isSpecField(i) && canBorrow(e ? e : f, depth + 1))
      return true;
  }
  return false;
}

// What the arguments of a call of `sig` borrow that the callee cannot see: a
// value whose type hides a loan gives no sign there that it holds one. A
// linear value the callee only reads stays with the caller.
Gen::Lenders Gen::hiddenLoans(const sema::FuncSig &sig,
                              const std::vector<const Node *> &args) {
  Lenders hidden;
  if (contract_ || ghost_)
    return hidden;
  for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i) {
    const sema::Param &p = sig.params[i];
    bool leaves = sema::hasModifier(p.modifiers, "moved") || writes(p);
    if (!p.spec && !p.isStatic && hidesLoans(p.type) &&
        (leaves || !isLinear(p.type)))
      addLenders(hidden, lendersOf(*args[i]));
  }
  return hidden;
}

// No check of the callee's body, and no part of its type, says where such
// a loan goes. So each result, and each argument it writes, that can hide a
// loan may now hold every one of `hidden` (#2129).
void Gen::handOnHidden(const sema::FuncSig &sig,
                       const std::vector<const Node *> &args,
                       const Lenders &hidden, Lenders &result) {
  if (hidden.empty())
    return;
  if (hidesLoans(sig.result)) {
    addLenders(result, hidden);
    keepsType(sig.result);
  }
  for (size_t i = 0; i < sig.params.size() && i < args.size(); ++i) {
    const sema::Param &p = sig.params[i];
    if (p.spec || !writes(p) || !hidesLoans(p.type))
      continue;
    BindingPtr b = rootOf(*args[i]);
    if (!b)
      continue;
    Lenders from = hidden;
    llvm::erase_if(from, [&](const BindingPtr &x) { return x == b; });
    lendInto(b, from);
    if (!from.empty())
      keepsType(p.type);
  }
}

// Whether a `t` holds a slice that no region lends: a field `[u8]`, and not
// `borrowed(r) mutable [u8]` or one that holds a loan.
bool Gen::holdsPlainSlice(Type t, unsigned depth) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt || depth > 8)
    return mlir::isa_and_nonnull<SliceType>(t);
  if (isTaskFrame(rt))
    return false;
  std::string base = rt.getName().split('<').first.str();
  for (auto [i, name] : llvm::enumerate(rt.getFieldNames()))
    if (!rt.isSpecField(i) && !rt.isLentField(i) &&
        !regionInfo_.lentFields.count(cat(base, ".", name.str())) &&
        holdsPlainSlice(rt.getFieldTypes()[i], depth + 1))
      return true;
  return false;
}

// Whether an element of the buffer type `t` lends a slice for writing.
bool Gen::elementsLendToWrite(Type t, unsigned depth) {
  Type e = elementType(t);
  if (e && depth <= 8 && elementsLendToWrite(e, depth + 1))
    return true;
  auto rt = mlir::dyn_cast_or_null<RecordType>(e ? e : t);
  if (!rt || depth > 8 || (!e && depth == 0))
    return false;
  for (auto [i, name] : llvm::enumerate(rt.getFieldNames()))
    if (!rt.isSpecField(i) && !rt.isLentField(i) &&
        (lendsToWrite(rt, name) ||
         elementsLendToWrite(rt.getFieldTypes()[i], depth + 1)))
      return true;
  return false;
}

// The buffers in `p` that its function may write though it hands no new value
// back, as leaves in the order ScalarizeRecords gives them: every one of a
// `mutable` parameter, and of a `moved` one those that a region lends to be
// written, or an owner holds. A field that holds a loan is only read. The
// caller still has the memory under another name (#2180).
mlir::DenseI64ArrayAttr Gen::mayWriteLeaves(const sema::Param &p) {
  bool all = sema::hasModifier(p.modifiers, "mutable");
  if (p.spec || !p.type || writes(p) || isFrame(p.type) ||
      !(all || sema::hasModifier(p.modifiers, "moved")))
    return {};
  llvm::SmallVector<int64_t> marks;
  int64_t leaf = 0;
  std::function<void(Type, bool)> walk = [&](Type t, bool written) {
    if (auto rt = mlir::dyn_cast<RecordType>(t)) {
      std::string base = rt.getName().split('<').first.str();
      for (auto [i, name] : llvm::enumerate(rt.getFieldNames()))
        walk(rt.getFieldTypes()[i],
             !rt.isSpecField(i) && !rt.isLentField(i) &&
                 (written ||
                  regionInfo_.lentFields.contains(cat(base, ".", name.str()))));
      return;
    }
    llvm::SmallVector<Type> leaves;
    transforms::recordLeaves(t, leaves);
    for (Type u : leaves) {
      if (mlir::isa<ArrayType, SliceType>(u) &&
          (written || elementsLendToWrite(u)))
        marks.push_back(leaf);
      ++leaf;
    }
  };
  walk(p.type, all);
  if (marks.empty())
    return {};
  return b_.getDenseI64ArrayAttr(marks);
}

// An `ensures` that names what was moved to `sig`: the function may have
// written it since, or given it away, as a box that it drops is. A contract
// describes the value (ADR 0042), so each such name is read as it was at the
// call, `old b`, as the fields that are no buffers are already.
const syntax::Node &Gen::asGiven(const Node &clause, const sema::FuncSig &sig) {
  std::set<std::string> given;
  for (const sema::Param &p : sig.params)
    if (!sema::hasModifier(p.modifiers, "mutable") && mayWriteLeaves(p) &&
        mentionsOutsideOld(clause, p.name))
      given.insert(p.name);
  if (given.empty())
    return clause;
  std::function<void(syntax::NodePtr &)> wrap = [&](syntax::NodePtr &n) {
    if (!n)
      return;
    if (n->kind == NodeKind::Name && given.contains(n->text)) {
      syntax::NodePtr old = syntax::makeNode(NodeKind::Apply, n->loc);
      old->add(syntax::makeNode(NodeKind::Name, n->loc, "old"));
      old->add(std::move(n));
      n = std::move(old);
      return;
    }
    // Whether a slot was moved out of is asked of the slot itself.
    if (n->kind == NodeKind::Apply && !n->kids.empty() &&
        n->kids[0]->kind == NodeKind::Name &&
        (n->kids[0]->text == "old" || n->kids[0]->text == "moved"))
      return;
    for (syntax::NodePtr &k : n->kids)
      wrap(k);
  };
  syntax::NodePtr said = syntax::clone(clause);
  wrap(said);
  return *keep(std::move(said));
}

// Whether a buffer that a `to` holds may be storage that a `from` views: a
// `cast` shows numbers as other numbers, and never makes a buffer of views.
// What a task's frame holds only the task writes, as its parameters allow.
bool Gen::mayView(Type to, Type from) {
  llvm::SmallVector<Type> own, lent;
  std::function<void(Type, unsigned)> held = [&](Type t, unsigned depth) {
    if (elementType(t)) {
      writtenElements(t, own);
    } else if (auto rt = mlir::dyn_cast<RecordType>(t);
               rt && depth <= 8 && !isTaskFrame(rt)) {
      for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
        if (!rt.isSpecField(i) && !rt.isLentField(i))
          held(f, depth + 1);
    }
  };
  held(to, 0);
  std::function<void(Type, unsigned)> all = [&](Type t, unsigned depth) {
    if (!t || depth > 8)
      return;
    if (Type e = elementType(t)) {
      lent.push_back(e);
      all(e, depth + 1);
      return;
    }
    if (auto rt = mlir::dyn_cast<RecordType>(t))
      for (Type f : rt.getFieldTypes())
        all(f, depth + 1);
  };
  all(from, 0);
  return llvm::any_of(own, [&](Type a) {
    return llvm::any_of(lent, [&](Type b) {
      return a == b || (!viewsStorage(a) && !viewsStorage(b));
    });
  });
}

// A parameter this function may only read whose slices `a`, a `t`, may
// hold, however they got there; null for none. Of a lambda's closure only what
// the lambda may write counts: its body is held to read what it borrows
// (readCapture), whatever else it writes (#2608).
BindingPtr Gen::readOnlyLender(const Node &a, Type t) {
  auto among = [&](const Lenders &from, Type t) -> BindingPtr {
    for (const BindingPtr &x : lendersBehind(from))
      if (!x->region && !x->arena && (x->selfLent || x->isParam) &&
          !writableValue(*x) && !sema::hasModifier(x->modifiers, "mutable") &&
          mayView(t, x->type))
        return x;
    return nullptr;
  };
  std::shared_ptr<const Binding::Written> written;
  if (a.kind == NodeKind::Lambda) {
    if (auto it = closureWritten_.find(&a); it != closureWritten_.end())
      written = it->second;
  } else if (a.kind == NodeKind::Name && a.flags.empty()) {
    if (BindingPtr b = lookup(a.text); b && b->type == t)
      written = b->written;
  }
  if (written) {
    for (const auto &[type, from] : *written)
      if (BindingPtr x = among(from, type))
        return x;
    return nullptr;
  }
  return among(lendersOf(a), t);
}

// Whether each slice the `t` `v` holds, but in a field that holds a loan, is
// seen to be of an array of this function or of a parameter it may write.
bool Gen::ownsWritable(Value v, Type t, unsigned depth) {
  if (auto rt = mlir::dyn_cast<RecordType>(t)) {
    auto rec = v.getDefiningOp<RecordOp>();
    if (!rec || depth > 8)
      return !holdsOwnSlice(t);
    for (auto [i, ft] : llvm::enumerate(rt.getFieldTypes()))
      if (!rt.isSpecField(i) && !rt.isLentField(i) &&
          !ownsWritable(rec->getOperand(i), ft, depth + 1))
        return false;
    return true;
  }
  if (!mlir::isa<SliceType>(t))
    return true;
  Value from = storageKey(v).first;
  if (from.getDefiningOp<RegionOp>())
    return true;
  for (const auto &scope : scopes_)
    for (const auto &[name, b] : scope)
      if (b->isParam && b->entry == from)
        return writableValue(*b) || sema::hasModifier(b->modifiers, "mutable");
  return false;
}

// The value `a`, `v`, is given to a callee that may write the slices a `t`
// holds: an error when one is of a parameter this function may only read
// (#1956). What is in `program` is no parameter's.
bool Gen::mayWriteLent(const Node &a, Value v, Type t) {
  if (contract_ || ghost_ || viewsOnlyProgram(t))
    return true;
  writesNoCapture(a, v);
  if (ownsWritable(v, t))
    return true;
  BindingPtr x = readOnlyLender(a, t);
  if (!x)
    return true;
  fail(a, cat("this holds a slice of '", x->name,
              "', which this function borrows read-only, and the call may "
              "write it; take '",
              x->name, "' 'borrowed mutable', or keep the slice in a field ",
              "declared 'borrowed'"));
  return false;
}

// `writer` wrote the buffers `self`. If it is fresh memory that an allocator
// lent, `loan`, what the allocator holds has changed; and if it is the
// allocator's own memory, so has what that lent.
void Gen::wroteFresh(Location l, const Binding &loan, const BindingPtr &writer,
                     Type elem, llvm::ArrayRef<Value> self, Value by) {
  BindingPtr b = loan.allocator.lock();
  if (!b || !b->value)
    return;
  llvm::SmallVector<mlir::Operation *> reads;
  Value held = b->value;
  for (const std::string &f : loan.allocatorAt) {
    auto rt = mlir::dyn_cast<RecordType>(held.getType());
    std::optional<unsigned> i = rt ? rt.fieldIndex(f) : std::nullopt;
    if (!i)
      return;
    held = create<FieldOp>(l, rt.getFieldTypes()[*i], held, f).getResult();
    reads.push_back(held.getDefiningOp());
  }
  if (writer != b) {
    forgetBuffers(l, held, held.getType(), elem, self, by);
  } else {
    llvm::SmallVector<Value> own;
    sliceLeaves(l, held, held.getType(), own, reads);
    if (llvm::any_of(own, [&](Value o) {
          return llvm::any_of(self,
                              [&](Value v) { return v && sameStorage(o, v); });
        }))
      for (const auto &scope : scopes_)
        for (const auto &[name, x] : scope)
          if (x && x != b && x->value && x->type &&
              llvm::any_of(x->lenders, [&](const BindingPtr &y) {
                return y.get() == &loan;
              }))
            forgetBuffers(l, x->value, x->type, elem, self, by);
  }
  eraseDeadFields(reads);
}

// `at` writes storage of `b`: an error while a value that keeps a loan of
// it out of sight (Binding::kept) is used later. `through` is what the
// write went through: a value's own write is not behind its back.
bool Gen::notKept(const BindingPtr &b, const Node &at,
                  const std::set<Binding *> &through) {
  if (contract_ || ghost_ || writingBack_ || !b)
    return true;
  auto keeps = [&](const BindingPtr &x) {
    std::vector<BindingPtr> work;
    for (const BindingPtr &l : x->lenders)
      if (l->kept)
        work.push_back(l);
    std::set<Binding *> seen;
    while (!work.empty()) {
      BindingPtr l = work.back();
      work.pop_back();
      if (l == b)
        return true;
      if (seen.insert(l.get()).second)
        work.insert(work.end(), l->lenders.begin(), l->lenders.end());
    }
    return false;
  };
  for (const auto &scope : scopes_)
    for (const auto &[name, x] : scope) {
      if (!x || x == b || through.count(x.get()) ||
          name.find('#') != std::string::npos ||
          (isConcurrent(x->type) && lentInParts_.contains(b.get())) ||
          !keeps(x))
        continue;
      const Node *use = usedAfter(x, at, /*inLoops=*/true);
      if (!use)
        continue;
      fail(at, cat("'", b->name, "' is lent to '", x->name,
                   "', which keeps the loan, so it cannot be written here; ",
                   stillUsed(x, at, use),
                   ", and a borrow lasts until its last use"));
      return false;
    }
  return true;
}

// `from` and everything they are lent from in turn.
std::vector<BindingPtr>
Gen::lendersBehind(const std::vector<BindingPtr> &from) {
  std::vector<BindingPtr> all;
  std::vector<BindingPtr> work = from;
  while (!work.empty()) {
    BindingPtr x = work.back();
    work.pop_back();
    if (!x || llvm::is_contained(all, x))
      continue;
    all.push_back(x);
    work.insert(work.end(), x->lenders.begin(), x->lenders.end());
  }
  return all;
}

// Whether `l` is a read-only parameter, or a view lent only from such
// parameters, which outlive the frame of the generator they are given to.
bool Gen::lentByParams(const BindingPtr &l) {
  return llvm::all_of(lendersBehind({l}), [](const BindingPtr &x) {
    if (x->isParam || x->selfLent)
      return !writableValue(*x);
    return !x->frame && !x->region && !x->arena && !x->lenders.empty();
  });
}

// `b` is a view lent from its lenders, and `at` just wrote `buffer`
// through it, so it wrote their storage too (#824). A lender a caller
// lent read-only may not be written. Views are not yet modelled as
// their lender and an offset (ADR 0103, section 3), so each lender's
// buffers of the written element type take unknown elements, all but
// the written buffer itself.
bool Gen::wroteThrough(const Node &at, const BindingPtr &b, Value buffer,
                       Type elem) {
  writesOwnRecords(at, buffer);
  Value self = fieldSource(bufferOf(buffer));
  return wroteThrough(at, b, llvm::ArrayRef<Value>(self), elem, buffer,
                      bufferNamed(at) == b);
}

// The same, for a write of every buffer in `written` (their storage, as
// fieldSource(bufferOf(.)) gives it); a null `elem` is any element type.
// Where the buffer written is `b` itself (`named`), and its elements own no
// slices, only what lent its storage sees the write (#1842). `mayWrite` says
// that mayWriteLent found no slice of a read-only parameter among them.
bool Gen::wroteThrough(const Node &at, const BindingPtr &b,
                       llvm::ArrayRef<Value> self, Type elem, Value by,
                       bool named, bool mayWrite) {
  if (!b || contract_ || ghost_ || b->lenders.empty() || b->isSequence)
    return true;
  bool cells = named && elem && !ownsSlicesWithin(elem);
  std::vector<BindingPtr> work;
  auto lentBy = [&](const Binding &y) {
    for (const BindingPtr &x : y.lenders)
      if (!cells || !llvm::is_contained(y.elementLoans, x))
        work.push_back(x);
  };
  lentBy(*b);
  std::set<Binding *> seen = {b.get()};
  while (!work.empty()) {
    BindingPtr x = work.back();
    work.pop_back();
    // A read-only parameter lends its own slices only for what an
    // `inout` parameter may keep (#1456); writes through them are
    // checked as before.
    if (!x || !seen.insert(x.get()).second)
      continue;
    // What a state holds is one value wherever it is read, so a write
    // through one read of it is seen by the others.
    // So is one through a view that a call returned, or through what the
    // call was given. A call that is given an allocator writes nothing that
    // it lent before.
    if (x->fresh && !mayWrite)
      wroteFresh(loc(at), *x, b, elem, self, by);
    if (x->region && (x->ofState || (x->shared && !x->fresh)))
      forgetBorrowers(loc(at), x, elem, self, b.get(), false, by);
    if (x->region || x->arena || x->selfLent || x->kept)
      continue;
    if (x->isParam && !writableValue(*x)) {
      if (mayWrite)
        continue;
      fail(at, cat("'", b->name, "' is lent from '", x->name, "', which ",
                   "this function borrows read-only, so it cannot be ",
                   "written through; take '", x->name, "' 'inout'"));
      return false;
    }
    if (!notKept(x, at, seen))
      return false;
    lentBy(*x);
    // A part of a value a ref binder refers into, `h.b` for
    // `Some (inout c)`, has no value of its own: the value it is part
    // of stands for it.
    if (!x->value || !x->type)
      continue;
    // A loan that is one of the lender's own buffers, as `let vs = m.vals`
    // is, wrote that buffer and no other: the verifier sees the write
    // in the lender already.
    if (holdsEach(loc(at), *x, self))
      continue;
    // A fixed array is written in place through its slices, which the
    // verifier follows, but not through a `cast` of one or a slice that a
    // call lent (#2393).
    if (mlir::isa<ArrayType>(x->type) && llvm::none_of(self, [&](Value v) {
          return v && bufferOf(v) == bufferOf(x->value);
        }))
      forgetArray(loc(at), x->value, by);
    // A plain slice may be viewed as another type (`cast`), so all of
    // it is forgotten, not only buffers of the written element type.
    forgetBuffers(loc(at), x->value, x->type,
                  mlir::isa<SliceType>(x->type) ? Type() : elem, self, by);
    // So did its other loans that view it as other elements: a cast
    // view of the same bytes, or any loan when the write went through a
    // cast (#1277). A plain loan beside a plain loan keeps what it knew,
    // as two slices from one allocator do.
    forgetBorrowers(
        loc(at), x, elem, self, b.get(),
        llvm::none_of(self, [](Value v) { return castSource(v) != Value(); }),
        by);
  }
  return true;
}

// Whether a `t` is or holds atomic cells.
bool Gen::holdsCells(Type t, unsigned depth) {
  if (!t || depth > 8)
    return false;
  if (mlir::isa<AtomicType>(t))
    return true;
  if (Type e = elementType(t))
    return holdsCells(e, depth + 1);
  auto rt = mlir::dyn_cast<RecordType>(t);
  return rt && llvm::any_of(rt.getFieldTypes(),
                            [&](Type f) { return holdsCells(f, depth + 1); });
}

// `at`, one or more atomic cells in `buffer`, was stored to. Each load of a
// cell is a fresh value, so only the plain buffers the cells were `cast` from
// have to be forgotten (#2394). Cells may be stored to through a read-only
// borrow, so this is no write that the borrow rules see (wroteThrough).
void Gen::wroteCells(const Node &at, Value buffer) {
  if (contract_ || ghost_)
    return;
  // What holds the cells as cells is not what they were cast from.
  if (auto cell = buffer.getDefiningOp<AtomicAtOp>())
    buffer = cell.getBuffer();
  Value from = bufferOf(buffer);
  bool cast =
      from && (castSource(from) || from.getDefiningOp<mlir::func::CallOp>());
  std::vector<BindingPtr> work = lendersOf(at);
  BindingPtr root = rootOf(at);
  if (root)
    work.insert(work.end(), root->lenders.begin(), root->lenders.end());
  std::set<Binding *> seen = {root.get()};
  Location l = loc(at);
  // Tasks may store to one cell beside each other, so a task that borrows it
  // is no reason to refuse the store (forgetLoans).
  llvm::SaveAndRestore<const Node *> noItem(itemNow_, nullptr);
  while (!work.empty()) {
    BindingPtr x = work.back();
    work.pop_back();
    if (!x || !seen.insert(x.get()).second)
      continue;
    if (x->region || x->arena || x->selfLent || x->kept) {
      if (x->ofState)
        forgetBorrowers(l, x, Type());
      continue;
    }
    work.insert(work.end(), x->lenders.begin(), x->lenders.end());
    if (!x->value || !x->type ||
        !(mlir::isa<ArrayType>(x->type) || holdsSlice(x->type)) ||
        (holdsCells(x->type) && !(cast && mlir::isa<RecordType>(x->type))))
      continue;
    if (mlir::isa<ArrayType>(x->type))
      forgetArray(l, x->value, buffer);
    forgetBuffers(l, x->value, x->type, Type(), {}, buffer);
    forgetBorrowers(l, x, Type());
  }
}

// Every element of the fixed array `array` is unknown now: `by` wrote it.
void Gen::forgetArray(Location l, Value array, Value by) {
  create<contract::HavocOthersOp>(l, array, array, plainSlice(by), Value(),
                                  Value(), Value())
      ->setAttr("pia.lent", b_.getUnitAttr());
}

// A call ran a lambda that writes what it captures, and left `closure`:
// each referenced variable sees its field's value. A slice or an array is
// written in place, so the variable stays the buffer it was, and what lent it
// and what it lent see the write too (#1735); anything else is a new value.
bool Gen::capturesWritten(
    const Node &n, const std::vector<std::pair<std::string, BindingPtr>> &refs,
    Value closure) {
  auto rt = mlir::dyn_cast<RecordType>(closure.getType());
  if (!rt)
    return true;
  Location l = loc(n);
  for (auto &[field, target] : refs) {
    std::optional<unsigned> i = rt.fieldIndex(field);
    if (!i)
      continue;
    Type t = rt.getFieldTypes()[*i];
    Value now = create<FieldOp>(l, t, closure, field).getResult();
    Value was = target->value;
    if (mlir::isa<SliceType, ArrayType>(t)) {
      Type element = elementType(t);
      create<contract::HavocOthersOp>(l, was, now, Value(), Value(), Value(),
                                      Value())
          ->setAttr("pia.written", b_.getUnitAttr());
      Value self = fieldSource(bufferOf(was));
      if (!wroteThrough(n, target, llvm::ArrayRef<Value>(self), element, was,
                        /*named=*/true))
        return false;
      // The verifier sees it in a slice of an array taken here, as it does an
      // assignment of the whole array.
      forgetBorrowers(l, target, element,
                      mlir::isa<ArrayType>(t) ? llvm::ArrayRef<Value>(was)
                                              : llvm::ArrayRef<Value>(),
                      nullptr, false, was);
    } else {
      target->value = now;
      if (holdsSlice(t)) {
        llvm::SmallVector<Value> self;
        llvm::SmallVector<mlir::Operation *> reads;
        sliceLeaves(l, was, t, self, reads);
        // The closure hands the record back, but no slice of it says that it
        // is still the one the lambda wrote through: what each viewed is
        // unknown.
        for (Value v : self)
          if (v && mlir::isa<SliceType, ArrayType>(v.getType())) {
            auto h = create<contract::HavocOthersOp>(l, v, v, Value(), Value(),
                                                     Value(), Value());
            h->setAttr("pia.lent", b_.getUnitAttr());
            h->setAttr("pia.captured", b_.getUnitAttr());
          }
        bool ok = wroteThrough(n, target, self, Type());
        eraseDeadFields(reads);
        if (!ok)
          return false;
        forgetBorrowers(l, target, Type());
      }
    }
    forgetViews(l, {target}, Type());
  }
  return true;
}

// `place`, of type `t`, is about to be replaced. When it is, or is part
// of, a `@keeps` parameter and holds a buffer, that is an error: the
// caller's loans from the parameter view those buffers (ADR 0103). Its
// elements may still be written in place.
bool Gen::keepsStorage(const Node &place, Type t, const std::string &how) {
  // An `inout` binder's write back puts back what it took: the binder
  // is `@keeps` when its source is, so nothing replaced a buffer.
  if (contract_ || ghost_ || writingBack_ || !t || !holdsSlice(t))
    return true;
  BindingPtr r = rootOf(place);
  if (!r || !r->keeps)
    return true;
  fail(place, cat("'", r->name, "' is '@keeps', so ", how, ": that may ",
                  "move a buffer its caller's loans view; write the ",
                  "buffer's elements instead (ADR 0103)"));
  return false;
}

// A call's result borrowed from `b` views some part of it the caller
// cannot see, so two such loans may overlap. The verifier keeps what
// each loan knew when another is written, as for two slices from one
// allocator, so while a loan that may be written is live, `b` lends
// nothing else, and while another loan is live, it lends nothing that
// may be written (#1493).
bool Gen::loanApart(const BindingPtr &b, const Node &at,
                    const std::string &callee, bool writes) {
  if (contract_ || ghost_ || writingBack_ || b->arena || b->region)
    return true;
  for (const auto &scope : scopes_)
    for (const auto &[name, x] : scope) {
      if (x == b || internalName(name) || (!writes && !x->writable) ||
          !llvm::is_contained(x->lenders, b))
        continue;
      const Node *use = usedAfter(x, at);
      if (!use)
        continue;
      fail(at, cat("'", b->name, "' is lent to '", x->name, "'",
                   (writes ? "," : ", which may write it,"),
                   " so it cannot also lend the result of '", callee, "'",
                   (writes ? ", which may be written," : ""),
                   " here, since the two may overlap; ", stillUsed(x, at, use),
                   ", and a borrow lasts until its last use"));
      return false;
    }
  return true;
}

// `b` is about to change: not while something that borrows from it is
// used later.
bool Gen::notLent(const BindingPtr &b, const Node &at, const std::string &how) {
  if (contract_ || ghost_ || writingBack_)
    return true;
  if (!notRead(b, at, how))
    return false;
  for (const auto &[w, src] : walking_)
    if (w == b) {
      fail(at, cat("'", b->name, "' is lent to the walk at ", where(*src),
                   ", so it cannot be ", how,
                   " inside it; a walk "
                   "lends its container until the loop ends"));
      return false;
    }
  auto [x, use] = borrowerOf(b, at);
  if (!x)
    return true;
  fail(at, cat("'", b->name, "' is lent to '", x->name,
               "', so it cannot "
               "be ",
               how, " here; ", stillUsed(x, at, use),
               ", and a borrow lasts until its last use"));
  return false;
}

// At the end of `b`'s scope, the 'let' `n` with body `body`: its value
// cannot outlive `b` by being borrowed from it, and none of `b`'s own
// lenders may have been moved while `b` was in scope.
bool Gen::borrowsEnd(const BindingPtr &b, const Node &n, const Node &body) {
  if (contract_ || ghost_)
    return true;
  Lenders out = lendersOf(body);
  if (b->arena) {
    if (llvm::is_contained(out, b)) {
      fail(*n.kids[4], cat("this value is in the arena '", b->name,
                           "', or "
                           "borrowed from it, so it cannot leave the "
                           "'with_arena', which frees the arena here"));
      return false;
    }
    if (auto m = moved_.find(b); m != moved_.end()) {
      fail(m->second.node ? *m->second.node : n,
           cat("the arena '", b->name, "' cannot be ", m->second.what,
               ", since its memory is freed when its 'with_arena' ends"));
      return false;
    }
    lent_[&n] = std::move(out);
    b->lenders.clear(); // it lent itself; break the cycle
    return true;
  }
  // A slice local that only holds a loan from regions, as bytes mapped
  // from a page space do, owns nothing that ends with its scope: what is
  // borrowed from it is borrowed from those regions after it (#1018),
  // as a `cast` of the whole local is. Two such views that leave
  // together in a record or tuple were proved apart when it was built.
  if (llvm::is_contained(out, b) && mlir::isa<SliceType>(b->type) &&
      !b->isParam && !b->isMutable && !b->lenders.empty() &&
      llvm::all_of(b->lenders,
                   [](const BindingPtr &x) { return x && x->region; })) {
    out.erase(std::remove(out.begin(), out.end(), b), out.end());
    addLenders(out, b->lenders);
  }
  // A payload a match binds out of a value this function only borrows
  // owns nothing (#1241, #1279): what is borrowed from it is borrowed
  // from what the matched value is, so a view of it may leave the arm.
  if (llvm::is_contained(out, b) && b->borrowedPart && !b->lenders.empty()) {
    out.erase(std::remove(out.begin(), out.end(), b), out.end());
    addLenders(out, b->lenders);
  }
  if (llvm::is_contained(out, b) ||
      (!b->isParam && b->arrayLoan && !b->arraysOf &&
       llvm::is_contained(out, b->arrayLoan))) {
    fail(*n.kids[4],
         cat("this value is borrowed from '", b->name,
             "', so it cannot outlive '", b->name, "', whose scope ends here"));
    return false;
  }
  for (const BindingPtr &l : b->lenders) {
    auto m = moved_.find(l);
    if (m == moved_.end())
      continue;
    const Node &at = m->second.node ? *m->second.node : n;
    const Node *use = m->second.node ? usedAfter(b, at) : &at;
    if (!use)
      continue; // moved after `b`'s last use
    fail(at, cat("'", l->name, "' is lent to '", b->name,
                 "', so it cannot "
                 "be ",
                 m->second.what, " here; ", stillUsed(b, at, use),
                 ", and a borrow lasts until its last use"));
    return false;
  }
  lent_[&n] = std::move(out);
  if (writable(body))
    writable_.insert(&n);
  return true;
}

// A use of a linear local, or of one with a drop, as a value consumes
// it, unless the use turns out to be a borrow (`unconsume`).
void Gen::consumeValue(const BindingPtr &b, const Node &n) {
  if (contract_ || ghost_ || internalName(n.text))
    return;
  // An atomic cell is a place: copying one would not be atomic, so a use
  // as a value moves it (ADR 0052, section 1).
  if (mlir::isa<AtomicType>(b->type)) {
    moved_[b] = Move{n.loc,
                     "moved by its use as a value (an atomic cell "
                     "is not copyable; borrow it instead)",
                     false, &n};
    return;
  }
  if (ownerArray(b->type)) {
    moved_[b] = Move{n.loc, "used as a value", false, &n, false, loopDepth_};
    return;
  }
  // A ref is a handle on its container's value, read through where it
  // is used: only `drop r` moves it (ADR 0103).
  if (!hasOneOwner(b->type) || isRefType(b->type))
    return;
  moved_[b] = Move{
      n.loc, "consumed by its use as a value", false, &n, false, loopDepth_};
}

// A field of a local read as a value, `x.b`, where the field is @linear
// or has a drop: it moves the field out of `x`, as a use of a local as
// a value moves the local, so a second use of `x.b`, or of `x` whole,
// is refused (#1225). `unconsume` takes the move back when the read
// turns out to be a borrow.
void Gen::consumeField(const Node &n, Type ft) {
  if (contract_ || ghost_ || specPlace_ || writingBack_)
    return;
  if (!hasOneOwner(ft) || isRefType(ft))
    return;
  std::vector<std::string> path;
  BindingPtr b = placeOf(n, path);
  if (!b || path.empty() || !b->refMode.empty())
    return;
  moved_[part(b, path)] = Move{
      n.loc, "moved out by its use as a value", false, &n, false, loopDepth_};
}

// `n`, a read through a loan a record field holds, as a value: it would
// move the lender's value out when its type owns something, unless it
// turns out to be a borrow (ADR 0105).
void Gen::noteLentRead(const Node &n, Type ft) {
  if (contract_ || ghost_ || specPlace_ || writingBack_)
    return;
  if (!owning(ft) || isRefType(ft))
    return;
  lentMoves_[&n] = {n.loc, cat("'", spelled(n), "'")};
}

// A field chain as written, `v.src.inner`, for a message.
std::string Gen::spelled(const Node &n) {
  if (n.kind == NodeKind::Name)
    return n.text;
  if (n.kind == NodeKind::Field && !n.kids.empty())
    return cat(spelled(*n.kids[0]), ".", n.text);
  return "the value";
}

// The field marked `borrowed` (ADR 0105) that the place `n`, a chain of
// field reads and element reads from a local, reaches through, as
// `v.src` in `v.src.xs.[i]`; empty when it reaches through none. So is what
// a lambda that writes another capture only borrows, `captured`.
std::string Gen::loanIn(const Node &n, bool *captured) {
  std::vector<const Node *> chain;
  const Node *at = &n;
  while ((at->kind == NodeKind::Field || at->kind == NodeKind::Index) &&
         !at->kids.empty()) {
    chain.push_back(at);
    at = at->kids[0].get();
  }
  if (at->kind != NodeKind::Name || !at->flags.empty())
    return "";
  BindingPtr b = lookup(at->text);
  if (!b)
    return "";
  Type t = b->type;
  for (auto it = chain.rbegin(); it != chain.rend() && t; ++it) {
    const Node &k = **it;
    if (k.kind == NodeKind::Index) {
      t = k.kids.size() > 1 && k.kids[1]->kind == NodeKind::Range
              ? t
              : elementType(t);
      continue;
    }
    auto rt = mlir::dyn_cast<RecordType>(t);
    if (!rt)
      return "";
    std::optional<unsigned> i = rt.fieldIndex(k.text);
    if (!i)
      return "";
    if (readCapture(rt, k.text)) {
      if (captured)
        *captured = true;
      return k.text;
    }
    if (rt.isLentField(*i))
      return spelled(k);
    t = rt.getFieldTypes()[*i];
  }
  return "";
}

// Whether `closure` is a lambda's that only borrows the capture `field`, though
// it writes another and so is `inout` itself (#2622).
bool Gen::readCapture(Type closure, llvm::StringRef field) {
  auto it = readCaptures_.find(closure.getAsOpaquePointer());
  return it != readCaptures_.end() && it->second.contains(field.str());
}

// An error at `n` when the place it names reaches through a loan a
// record field holds: a loan is read-only, so the lent value cannot be
// assigned, written in place or passed to be written (ADR 0105).
bool Gen::notThroughLoan(const Node &n, const std::string &how) {
  if (contract_ || ghost_ || specPlace_)
    return true;
  bool captured = false;
  std::string field = loanIn(n, &captured);
  if (field.empty())
    return true;
  if (captured) {
    fail(n, cat("'", field, "' is borrowed by this lambda, so ", how,
                "; capture it as '[inout ", field, "]' to write it"));
    return false;
  }
  fail(n, cat("'", field,
              "' holds a read-only loan of a value its record "
              "does not own, so ",
              how,
              " (ADR 0105); write the lender "
              "itself once the record's last use is past"));
  return false;
}

// `n` was only borrowed: a field read, `len`, or an argument of a
// borrowed parameter.
void Gen::unconsume(const Node &n) {
  if (n.kind == NodeKind::Field)
    lentMoves_.erase(&n);
  if (n.kind == NodeKind::Index)
    keepElement(n);
  if (n.kind == NodeKind::Field && !parts_.empty()) {
    std::vector<std::string> path;
    BindingPtr b = placeOf(n, path);
    if (!b || path.empty())
      return;
    auto it = parts_.find({b.get(), llvm::join(path, ".")});
    if (it == parts_.end())
      return;
    auto m = moved_.find(it->second);
    if (m != moved_.end() && m->second.node == &n)
      moved_.erase(m);
    return;
  }
  if (n.kind != NodeKind::Name || !n.flags.empty())
    return;
  BindingPtr b = lookup(n.text);
  if (!b)
    return;
  auto m = moved_.find(b);
  if (m != moved_.end() && m->second.node == &n)
    moved_.erase(m);
}

// At the end of `b`'s scope: a linear value must have been consumed on
// every path.
bool Gen::consumed(const BindingPtr &b, syntax::SourceLoc at) {
  // Contracts and ghost code describe values; they consume nothing.
  if (contract_ || ghost_ || internalName(b->name))
    return true;
  if (ownerArray(b->type)) {
    auto m = moved_.find(b);
    if (m == moved_.end() &&
        !(b->isParam && sema::hasModifier(b->modifiers, "moved")))
      return true;
    diags_.error(m == moved_.end() ? at : m->second.at,
                 ownerArrayMessage(b->type));
    return false;
  }
  // A ref binder refers to its lender's element, which the lender still
  // owns.
  if (!b->refMode.empty()) {
    auto m = moved_.find(b);
    if (m == moved_.end())
      return true;
    diags_.error(m->second.at,
                 cat("'", b->name, "' is bound '", b->refMode,
                     "', a ref to an element its lender still owns, so it "
                     "cannot be ",
                     m->second.what,
                     "; bind the element by value or 'moved' to own it"));
    return false;
  }
  // A payload a match binds out of a value this function only borrows
  // is a loan too (#1241): the caller still owns it and consumes it, so
  // an arm that reads it consumes nothing (#1279).
  if (b->borrowedPart && owning(b->type)) {
    auto m = moved_.find(b);
    if (m == moved_.end())
      return true;
    diags_.error(m->second.at,
                 cat("'", b->name,
                     "' is part of a value this function only "
                     "borrows, so it cannot be ",
                     m->second.what,
                     "; take the value as 'moved' to own its parts"));
    return false;
  }
  if (!isLinear(b->type))
    return true;
  auto m = moved_.find(b);
  if (m != moved_.end() && !m->second.maybe)
    return true;
  if (m == moved_.end() && partsConsumed(b, b->type, {}))
    return true;
  diags_.error(at,
               cat("'", b->name, "' has the @linear type ", typeName(b->type),
                   ", so it must be consumed on "
                   "every path out of its scope, by passing it as "
                   "'moved' or returning it",
                   (m != moved_.end() ? "; it is consumed on only some paths"
                                      : "; nothing consumes it")));
  return false;
}

// After a loop body: nothing bound outside the loop was moved in it.
bool Gen::checkLoopMoves() {
  for (auto &[b, m] : moved_)
    if (b->loopDepth < loopDepth_ &&
        (m.depth == ~0u || m.depth >= loopDepth_)) {
      diags_.error(m.at, cat("'", b->name,
                             "' is moved inside a loop, so the "
                             "next iteration would use it after the move; "
                             "bind it inside the loop, or move it after the "
                             "loop"));
      return false;
    }
  return true;
}

// After an `if`: a local moved on either branch is moved, or maybe
// moved, after it. `moved_` holds the else branch's moves.
// A linear local moved whole on one branch and destructured on the
// other, with every linear part moved out, is consumed on both.
void Gen::mergeMoves(const std::map<BindingPtr, Move> &thenMoves) {
  std::map<BindingPtr, Move> elseMoves = std::move(moved_);
  auto partsGone = [&](const BindingPtr &b,
                       const std::map<BindingPtr, Move> &moves) {
    if (!isLinear(b->type))
      return false;
    moved_ = moves;
    bool gone = partsConsumed(b, b->type, {});
    moved_.clear();
    return gone;
  };
  std::map<BindingPtr, Move> out;
  for (auto &[b, m] : thenMoves) {
    auto e = elseMoves.find(b);
    Move merged = m;
    merged.maybe = m.maybe || e == elseMoves.end() || e->second.maybe;
    if (e == elseMoves.end() && !m.maybe && partsGone(b, elseMoves))
      merged.maybe = false;
    merged.emptied = m.emptied && (e == elseMoves.end() || e->second.emptied);
    out[b] = merged;
  }
  for (auto &[b, m] : elseMoves)
    if (!thenMoves.count(b)) {
      Move merged = m;
      merged.maybe = m.maybe || !partsGone(b, thenMoves);
      out[b] = merged;
    }
  moved_ = std::move(out);
}

} // namespace pia::irgen
