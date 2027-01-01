// Gen's methods for moves and linear values.
#include "irgen/Gen.h"
#include "irgen/Generators.h"
#include "syntax/NamedStates.h"
#include "syntax/Sides.h"

namespace pia::irgen {

// A store of a whole element that owns its slices must find the element
// empty, so that no box is lost by writing over it (ADR 0048, section
// 6), and so must one that is linear or has a drop, whose slot must
// have been moved out of (#1227). The verifier proves it from the mark.
// The launch's first store of a state fills a slot that starts empty, which
// only a slot state says (#2053).
void Gen::fillElement(StoreOp store, Type elem) {
  if (contract_ || ghost_ || (launchItem_ && !stateHasSlot(elem)) ||
      !(ownsSlices(elem) || hasOneOwner(elem) || standIns_.contains(elem)))
    return;
  store->setAttr("pia.fills", b_.getUnitAttr());
}

R Gen::failAt(syntax::SourceLoc at, const std::string &message) {
  diags_.error(at, message);
  return std::nullopt;
}

// `p.0.at`, the path `{_0, at}` from `p` as a reader writes it.
bool Gen::isElement(const std::string &f) {
  return f.size() > 1 && f[0] == '_' &&
         std::all_of(f.begin() + 1, f.end(),
                     [](char c) { return c >= '0' && c <= '9'; });
}

std::string Gen::spellPath(const std::string &root,
                           const std::vector<std::string> &path) {
  std::string out = root;
  for (const std::string &f : path)
    out += cat(".", (isElement(f) ? f.substr(1) : f));
  return out;
}

bool Gen::isPrefix(const std::vector<std::string> &a,
                   const std::vector<std::string> &b) {
  return a.size() <= b.size() && std::equal(a.begin(), a.end(), b.begin());
}

// The binding that stands for the part of `b` at `path` in `moved_`.
BindingPtr Gen::part(const BindingPtr &b,
                     const std::vector<std::string> &path) {
  std::string key = llvm::join(path, ".");
  auto it = parts_.find({b.get(), key});
  if (it != parts_.end())
    return it->second;
  auto x = std::make_shared<Binding>();
  x->name = spellPath(b->name, path);
  x->loopDepth = b->loopDepth;
  parts_[{b.get(), key}] = x;
  // `parts_` is keyed by address, so `b` must outlive it: a binding
  // freed at the end of its scope could give its address to a later
  // one, which would inherit its moved parts (#1481).
  partOwners_.insert(b);
  return x;
}

// The part of `b` moved out where `path` is read: the part itself or
// one that holds it, or, when `inside`, one inside it too.
std::optional<std::pair<BindingPtr, Gen::Move>>
Gen::movedPart(const BindingPtr &b, const std::vector<std::string> &path,
               bool inside) {
  for (auto it = parts_.lower_bound({b.get(), ""});
       it != parts_.end() && it->first.first == b.get(); ++it) {
    auto m = moved_.find(it->second);
    if (m == moved_.end())
      continue;
    std::vector<std::string> moved;
    if (!it->first.second.empty()) {
      llvm::SmallVector<llvm::StringRef> fs;
      llvm::StringRef(it->first.second).split(fs, '.');
      for (llvm::StringRef f : fs)
        moved.push_back(f.str());
    }
    if (isPrefix(moved, path) || (inside && isPrefix(path, moved)))
      return std::make_pair(it->second, m->second);
  }
  return std::nullopt;
}

// Whether `path` of `b` may be read whole at `n`: no part of it, and
// nothing that holds it, was moved out by a pattern.
bool Gen::wholeUsable(const BindingPtr &b, const std::vector<std::string> &path,
                      const Node &n) {
  auto m = movedPart(b, path, !matchSource_);
  if (!m)
    return true;
  std::string whole = spellPath(b->name, path);
  bool inside = m->first->name.size() > whole.size();
  fail(n, cat("'", m->first->name, "' ",
              (m->second.maybe ? "may have been" : "was"), " ", m->second.what,
              " at ", m->second.at.line, ":", m->second.at.column, ", so ",
              (inside ? cat("'", whole,
                            "' can no longer be used whole; its "
                            "other parts can still be read")
                      : "it can no longer be used here"),
              (m->second.maybe ? " (it is moved on some paths to here)" : "")));
  return false;
}

// Whether every @linear part of `b` at `path`, of type `t`, has been
// moved out by patterns.
bool Gen::partsConsumed(const BindingPtr &b, Type t,
                        const std::vector<std::string> &path) {
  if (!isLinear(t))
    return true;
  if (!path.empty()) {
    auto it = parts_.find({b.get(), llvm::join(path, ".")});
    if (it != parts_.end())
      if (auto m = moved_.find(it->second); m != moved_.end())
        return !m->second.maybe;
  }
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || types_.isVariant(rt) || markedLinear(t))
    return false;
  for (auto [j, f] : llvm::enumerate(rt.getFieldNames())) {
    if (rt.isLentField(j))
      continue;
    std::vector<std::string> sub = path;
    sub.push_back(f.getValue().str());
    if (!partsConsumed(b, rt.getFieldTypes()[j], sub))
      return false;
  }
  return true;
}

// Whether a `t` owns something that copying it would duplicate: it is
// @linear, has a `drop`, or holds a field that does.
bool Gen::owning(Type t) {
  if (!t || copied(t))
    return false;
  if (isLinear(t) || hasDrop(t))
    return true;
  // A variant's fields are its tag and its constructors' payloads.
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt)
    return false;
  for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
    if (!rt.isLentField(i) && owning(f))
      return true;
  return false;
}

// Whether `t` is itself marked `@linear`, rather than holding a field
// that is: matching it releases it whole.
bool Gen::markedLinear(Type t) {
  if (linear_.count(t.getAsOpaquePointer()))
    return true;
  if (auto rt = mlir::dyn_cast<RecordType>(t)) {
    llvm::StringRef name = rt.getName();
    if (size_t lt = name.find('<'); lt != llvm::StringRef::npos)
      if (linearGenerics_.count(name.substr(0, lt).str()))
        return true;
  }
  return false;
}

// The local or parameter `n` names, with the field path read from it,
// as `p` and `{_0, at}` for `p.0.at`; null for any other expression.
BindingPtr Gen::placeOf(const Node &n, std::vector<std::string> &path) {
  if (n.kind == NodeKind::Name) {
    if (!n.flags.empty() || internalName(n.text))
      return nullptr;
    return lookup(n.text);
  }
  if (n.kind != NodeKind::Field || n.kids.empty())
    return nullptr;
  BindingPtr r = placeOf(*n.kids[0], path);
  if (r)
    path.push_back(n.text);
  return r;
}

// Values of scalar types are copied, so passing one as `moved` leaves
// the caller's copy alive.
bool Gen::copied(Type t) {
  return mlir::isa<IntType>(t) || isBool(t) || mlir::isa<mlir::FloatType>(t) ||
         isUnit(t);
}

// Whether `b` may be used at `n`: not after it was moved. Contracts and
// ghost code may still name it, since they describe values, not use them.
bool Gen::usable(const BindingPtr &b, const Node &n) {
  if (contract_ || ghost_)
    return true;
  auto m = moved_.find(b);
  if (m == moved_.end())
    return true;
  if (m->second.unset) {
    fail(n, cat("'", n.text,
                "' is 'out', so it holds no value until it is assigned",
                (m->second.maybe ? "; it is assigned on only some paths to here"
                                 : "")));
    return false;
  }
  fail(n, cat("'", n.text, "' ", (m->second.maybe ? "may have been" : "was"),
              " ", m->second.what, " at ", m->second.at.line, ":",
              m->second.at.column, ", so it can no longer be used here",
              (m->second.maybe ? " (it is moved on some paths to here)" : "")));
  return false;
}

// The argument `arg` passed as the `moved` parameter `p` of `sig`: a
// local is dead after the call.
bool Gen::moveArgument(const Node &arg, Type t, const sema::FuncSig &sig,
                       const sema::Param &p) {
  if (contract_ || ghost_ || copied(t))
    return true;
  // A loan a record field holds is not the record's to give (ADR 0105).
  if (lentReads_.count(&arg) && owning(t)) {
    lentMoves_.erase(&arg);
    fail(arg, cat("'", spelled(arg),
                  "' holds a loan of a value its record does not own, so "
                  "it cannot be moved to '",
                  p.name, "' of '", sig.name,
                  "' (ADR 0105); pass it to a 'borrowed' parameter, or "
                  "move the lender itself once the record's last use is "
                  "past"));
    return false;
  }
  if (arg.kind != NodeKind::Name || !arg.flags.empty())
    return true;
  BindingPtr b = lookup(arg.text);
  if (!b)
    return true;
  if (!b->refMode.empty()) {
    fail(arg,
         cat("'", arg.text, "' is bound '", b->refMode,
             "', a ref to "
             "an element its lender still owns, so it cannot be moved to '",
             p.name, "' of '", sig.name,
             "'; bind the element by value "
             "or 'moved' to own it"));
    return false;
  }
  if (b->isParam && !sema::hasModifier(b->modifiers, "moved")) {
    fail(arg, cat("'", arg.text,
                  "' is borrowed by this function, so it "
                  "cannot be moved to '",
                  p.name, "' of '", sig.name, "'; take it as 'moved', as in '(",
                  arg.text, " : moved ", typeName(t), ")'"));
    return false;
  }
  // A local bound outside a loop and moved inside it is checked when the
  // body ends (checkLoopMoves), not here: `t <- bump t` assigns it again
  // on every path before the next iteration, and the assignment clears
  // the move. One still moved, or maybe moved, at the end is rejected.
  moved_[b] =
      Move{arg.loc,   cat("moved to '", movedTo(sig), "'"), false, &arg, false,
           loopDepth_};
  return true;
}

// `full v` for a box over a concept (ADR 0046, a box's state), assumed
// or asserted with the claim `claim`; nothing for any other value, or in
// a contract.
bool Gen::boxFull(const Node &at, Value v, Type t, bool assume,
                  const std::string &claim) {
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (contract_ || ghost_ || !rt || !isConceptBox(rt.getName().str()))
    return true;
  const std::string hidden = "pia$box";
  NodePtr call = syntax::makeNode(NodeKind::Apply, at.loc);
  call->add(syntax::makeNode(NodeKind::Name, at.loc, "full"));
  call->add(syntax::makeNode(NodeKind::Name, at.loc, hidden));
  scopes_.emplace_back();
  auto binding = std::make_shared<Binding>();
  binding->name = hidden;
  binding->value = v;
  binding->type = t;
  scopes_.back()[hidden] = std::move(binding);
  R p = genPredicate(*call);
  scopes_.pop_back();
  if (!p)
    return false;
  Location l = loc(at);
  if (assume) {
    derivedAssume(l, p->value);
    return true;
  }
  auto a = create<contract::AssertOp>(l, p->value);
  a->setAttr("pia.claim", b_.getStringAttr(claim));
  return true;
}

// A box read from a field or a payload is full until the amendment's
// step 3 states them: only a local or a `moved` parameter can be left
// empty, and the move checker keeps a box so left from being stored
// anywhere, so no empty box is there. A slice's boxes are each their own
// (Dean, 2026-11-28): their states are stated in contracts, element by
// element, and never assumed.
R Gen::stored(const Node &at, R r) {
  if (r && !boxFull(at, r->value, r->type, /*assume=*/true, ""))
    return std::nullopt;
  return r;
}

// A box passed to a generic function as a value of its type parameter
// must be full: the box meets its concept only then, and generic code
// states no box's state.
bool Gen::fullForGeneric(const Node &arg, const TV &v, const sema::FuncSig &sig,
                         size_t i) {
  if (sig.typeArgs.empty() || !sig.item)
    return true;
  std::vector<const Node *> ps = valueParamsOf(sig);
  if (i >= ps.size() || ps[i]->kids.empty() ||
      ps[i]->kids[0]->kind != NodeKind::Annot)
    return true;
  const Node &type = *ps[i]->kids[0]->kids[1];
  if (type.kind != NodeKind::TypeName || !sig.typeArgs.count(type.text))
    return true;
  return boxFull(arg, v.value, v.type, /*assume=*/false,
                 cat("the box passed as '", type.text, "' to '", sig.source(),
                     "' is full"));
}

bool Gen::emptyBox(const Node &arg, Type t, const sema::FuncSig &sig,
                   const sema::Param &p) {
  if (contract_ || ghost_ || !sig.item)
    return true;
  // The overloads and instances have names of their own; the source
  // name is the one written.
  const std::string &name = sig.source();
  if (name != "take" && name != "consume")
    return true;
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || !rt.getName().starts_with("box_") ||
      !sema::hasModifier(p.modifiers, "inout"))
    return true;
  if (arg.kind != NodeKind::Name || !arg.flags.empty()) {
    fail(arg, cat("'", name,
                  "' leaves the box it takes from empty, so "
                  "pass a local box by name"));
    return false;
  }
  BindingPtr b = lookup(arg.text);
  if (!b)
    return true;
  if (b->isParam && !sema::hasModifier(b->modifiers, "moved")) {
    fail(arg, cat("'", name, "' leaves '", arg.text,
                  "' empty, and this "
                  "function's caller would still see it full; take it as "
                  "'moved', or copy it into a local first"));
    return false;
  }
  if (b->loopDepth < loopDepth_) {
    fail(arg, cat("'", name, "' empties '", arg.text,
                  "' inside a loop, "
                  "so the next iteration would use it empty; refill it in the "
                  "loop, or bind it inside the loop"));
    return false;
  }
  moved_[b] = Move{arg.loc,   cat("emptied by '", name, "'"), false, &arg, true,
                   loopDepth_};
  lastEmptied_ = {b, &arg};
  return true;
}

// The types marked `@linear`: a value of one must be consumed, passed as
// `moved` or used as a value, on every path out of its scope.
void Gen::collectLinear(const Node &program) {
  for (const syntax::NodePtr &item : program.kids) {
    // A generic type marked `@linear` makes each instance linear, as
    // `box t r` is: `box<u16>`.
    if (sema::isGenericTypeItem(*item)) {
      const Node &tv = *item->kids[3]->kids.back();
      if (tv.kids.size() >= 2)
        for (const syntax::NodePtr &a : tv.kids[1]->kids) {
          if (a->text == "linear")
            linearGenerics_.insert(item->text);
          if (a->text == "concurrent")
            concurrentGenerics_.insert(item->text);
          if (a->text == "migrates")
            diags_.error(a->loc, "@migrates is for a type with no parameters");
          if (a->text == "waits")
            diags_.error(a->loc, "@waits is for a type with no parameters");
        }
      continue;
    }
    if (!sema::isTypeItem(*item))
      continue;
    const Node &tv = *item->kids[3];
    if (tv.kids.size() < 2)
      continue;
    for (const syntax::NodePtr &a : tv.kids[1]->kids)
      if (a->text == "linear")
        if (Type t = types_.named(item->text))
          linear_.insert(t.getAsOpaquePointer());
    for (const syntax::NodePtr &a : tv.kids[1]->kids)
      if (a->text == "concurrent")
        if (Type t = types_.named(item->text))
          concurrent_.insert(t.getAsOpaquePointer());
    for (const syntax::NodePtr &a : tv.kids[1]->kids)
      if (a->text == "migrates")
        if (Type t = types_.named(item->text))
          migrates_.insert(t.getAsOpaquePointer());
    // One that lets a task come back on another thread lets it wait.
    for (const syntax::NodePtr &a : tv.kids[1]->kids)
      if (a->text == "waits" || a->text == "migrates")
        if (Type t = types_.named(item->text))
          waits_.insert(t.getAsOpaquePointer());
  }
}

// Whether a `t` is, or holds, a value of a type marked `@concurrent`: code
// that reads what it borrows runs beside whoever holds it, so nobody writes
// that until the value is consumed (#75).
bool Gen::isConcurrent(Type t, unsigned depth) {
  if (!t || depth > 8 || (concurrent_.empty() && concurrentGenerics_.empty()))
    return false;
  if (concurrent_.count(t.getAsOpaquePointer()))
    return true;
  if (Type e = elementType(t))
    return isConcurrent(e, depth + 1);
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt)
    return false;
  llvm::StringRef name = rt.getName();
  if (size_t lt = name.find('<'); lt != llvm::StringRef::npos)
    if (concurrentGenerics_.count(name.substr(0, lt).str()))
      return true;
  for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
    if (!rt.isSpecField(i) && isConcurrent(f, depth + 1))
      return true;
  return false;
}

void Gen::collectSealed(const Node &program) {
  for (const syntax::NodePtr &item : program.kids) {
    const Node *tv = nullptr;
    if (sema::isGenericTypeItem(*item))
      tv = item->kids[3]->kids.back().get();
    else if (sema::isTypeItem(*item))
      tv = item->kids[3].get();
    if (!tv || tv->kids.size() < 2)
      continue;
    for (const syntax::NodePtr &a : tv->kids[1]->kids) {
      if (a->text != "sealed")
        continue;
      // An imported type is named through its module, `Tokens.token`.
      Sealed s;
      auto [module, rest] = llvm::StringRef(item->text).rsplit('.');
      s.module = rest.empty() ? moduleName_ : module.str();
      for (const syntax::NodePtr &k : a->kids)
        if (k->kind == NodeKind::StringLit) {
          llvm::StringRef b = k->text;
          if (b.size() >= 2 && b.front() == '"' && b.back() == '"')
            b = b.drop_front().drop_back();
          s.builders.push_back(b.str());
        } else
          diags_.error(k->loc, "@sealed takes the names of the modules "
                               "that may build the type, as strings: "
                               "@sealed(\"Pia.Mem.Slab\")");
      if (rest.empty() && !moduleName_.empty())
        sealed_[cat(moduleName_, ".", item->text)] = s;
      sealed_[item->text] = std::move(s);
    }
  }
}

// Records the types that say so, by name. An integer in a type of a
// `@trusted` module may be the address of what another task writes, so such
// a type is neither unless it says it is; its interface marks it `@local`.
void Gen::collectCrossing(const Node &program) {
  for (const syntax::NodePtr &item : program.kids) {
    const Node *tv = nullptr;
    if (sema::isGenericTypeItem(*item))
      tv = item->kids[3]->kids.back().get();
    else if (sema::isTypeItem(*item))
      tv = item->kids[3].get();
    if (!tv || tv->kids.size() < 2 || tv->flags == "alias")
      continue;
    const bool imported = item->text.find('.') != std::string::npos;
    // What a field borrows to read, others may read too. What it borrows
    // `mutable`, nobody else reaches.
    if (tv->kids[0]->kind == NodeKind::RecordType)
      for (const syntax::NodePtr &f : tv->kids[0]->kids) {
        const Node &node = *f->kids[0]->kids[0];
        const std::string &mods = node.text;
        if (!sema::hasModifier(mods, "borrowed") ||
            sema::hasModifier(mods, "mutable") || node.flags == kOwnedField)
          continue;
        readFields_.insert(cat(item->text, ".", f->text));
        if (!imported && !moduleName_.empty())
          readFields_.insert(cat(moduleName_, ".", item->text, ".", f->text));
      }
    Crossing c;
    const Node *claim = nullptr;
    const Node *local = nullptr;
    bool one = false; // a side of a state that one value holds
    for (const syntax::NodePtr &a : tv->kids[1]->kids) {
      one |= a->text == "side" && a->flags != "many";
      c.sendable |= a->text == "sendable";
      c.shareable |= a->text == "shareable";
      if (a->text == "sendable" || a->text == "shareable")
        claim = a.get();
      if (a->text == "local")
        local = a.get();
    }
    if (claim && local)
      diags_.error(local->loc,
                   cat("@local says that a value stays with the task that "
                       "made it, and @",
                       claim->text, " that it need not; keep one"));
    if (claim && !imported && !trusted_)
      diags_.error(claim->loc,
                   cat("@", claim->text,
                       " is for a type of a @trusted module, whose integers "
                       "may hide addresses; here the type's fields decide, "
                       "so remove it"));
    // Two tasks that borrow it would both take the side's steps.
    if (one && !claim && !local && (imported || !trusted_))
      c.sendable = true;
    else if (!claim && !local && (imported || !trusted_))
      continue;
    crossing_[item->text] = c;
    if (!imported && !moduleName_.empty())
      crossing_[cat(moduleName_, ".", item->text)] = c;
  }
}

// Why values of type `t` stay with one task, or nothing when they may be
// moved to another (`Sendable`) or borrowed by several (`Shareable`). The
// type's fields decide, since a value reached by a `borrowed` parameter is
// only read. A field that borrows to read is one of several borrows, so what
// it borrows must be `Shareable` for either. `inside` holds the types being
// decided, so recursion ends.
std::optional<std::string> Gen::whyStays(Type t, bool Crossing::*may,
                                         std::set<const void *> inside) {
  const bool send = may == &Crossing::sendable;
  if (archetypes_.count(t)) {
    if (promised_.count(
            cat(send ? "Sendable<" : "Shareable<", spellTypes({t}), ">")))
      return std::nullopt;
    return cat("the type parameter '", archetypes_.at(t).name,
               "' is not promised to be, as 'where ",
               send ? "Sendable " : "Shareable ", archetypes_.at(t).name,
               "' would");
  }
  if (Type e = elementType(t))
    return whyStays(e, may, inside);
  if (!inside.insert(t.getAsOpaquePointer()).second)
    return std::nullopt;
  auto named = [&](llvm::StringRef name) -> std::optional<std::string> {
    auto it = crossing_.find(name.split('<').first.str());
    if (it == crossing_.end() || it->second.*may)
      return std::nullopt;
    return cat("a value of '", sema::typeName(t), "' ",
               send ? "stays with the task that made it"
                    : "is for one task at a time",
               ", since its module does not mark the type @",
               send ? "sendable" : "shareable");
  };
  if (auto rec = mlir::dyn_cast<RecType>(t)) {
    if (auto why = named(rec.getName()))
      return why;
    for (const sema::Ctor *c : types_.ctorsOf(rec))
      if (c->payload)
        if (auto why = whyStays(c->payload, may, inside))
          return why;
    return std::nullopt;
  }
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt)
    return std::nullopt;
  if (isConceptBox(rt.getName().str()))
    return cat("'", sema::typeName(t),
               "' may hold an object of any type that meets its concept");
  if (auto why = named(rt.getName()))
    return why;
  const std::string base = rt.getName().split('<').first.str();
  for (auto [i, f] : llvm::enumerate(rt.getFieldTypes())) {
    if (rt.isSpecField(i))
      continue;
    const std::string field = cat(base, ".", rt.getFieldNames()[i].str());
    const bool read =
        readFields_.count(field) || regionInfo_.readFields.count(field);
    if (auto why = read ? whyStays(f, &Crossing::shareable, {})
                        : whyStays(f, may, inside))
      return why;
  }
  return std::nullopt;
}

// Whether `t` is a named type marked both @sealed and @shareable.
bool Gen::isHandle(Type t) const {
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt)
    return false;
  const std::string name = rt.getName().split('<').first.str();
  auto it = crossing_.find(name);
  return it != crossing_.end() && it->second.shareable &&
         sealed_.contains(name);
}

// Whether `op` reads a field that only a proof asks for, so that no iteration
// reads anything.
static bool readsForProof(mlir::Operation *op) {
  auto f = mlir::dyn_cast<FieldOp>(op);
  if (!f)
    return false;
  if (auto rt = mlir::dyn_cast<RecordType>(f.getInput().getType()))
    if (rt.isSpecField(f.getIndex()))
      return true;
  return !op->use_empty() && llvm::all_of(op->getUsers(), readsForProof);
}

// The iterations of a spread run at once, and each may read what the code
// around it owns, so that must be `Shareable`.
void Gen::checkShared(const Node &program) {
  module_.walk([&](mlir::scf::ForOp loop) {
    if (!loop->hasAttr("pia.spread"))
      return;
    std::set<const void *> said;
    loop.getBody()->walk([&](mlir::Operation *op) {
      if (op->hasAttr("pia.in_contract") || readsForProof(op))
        return;
      for (Value v : op->getOperands()) {
        if (loop.getRegion().isAncestor(v.getParentRegion()) ||
            archetypes_.count(v.getType()))
          continue;
        std::optional<std::string> why =
            whyStays(v.getType(), &Crossing::shareable);
        if (why && said.insert(v.getAsOpaquePointer()).second)
          failAt(program, op->getLoc(),
                 cat("the iterations of a spread run at the same time and "
                     "cannot share this: ",
                     *why));
      }
    });
  });
}

// Whether a `t` is, or holds, a value of one of the types in `marked`.
bool Gen::holdsOne(const std::set<const void *> &marked, Type t,
                   unsigned depth) {
  if (marked.empty() || !t || depth > 8)
    return false;
  if (Type e = elementType(t))
    return holdsOne(marked, e, depth + 1);
  if (marked.contains(t.getAsOpaquePointer()))
    return true;
  if (auto rt = mlir::dyn_cast<RecordType>(t))
    return llvm::any_of(rt.getFieldTypes(),
                        [&](Type f) { return holdsOne(marked, f, depth + 1); });
  if (auto rec = mlir::dyn_cast<RecType>(t))
    return llvm::any_of(types_.ctorsOf(rec), [&](const sema::Ctor *c) {
      return c->payload && holdsOne(marked, c->payload, depth + 1);
    });
  return false;
}

// A call lent a value of a type marked `@migrates` to write may come back on
// another thread (#986).
bool Gen::migrates(Type t) { return holdsOne(migrates_, t); }

// Who is lent a value of a type marked `@waits` runs as a task that shares its
// thread with others.
bool Gen::sharesThread(mlir::func::FuncOp f) {
  return f->hasAttr("pia.suspends") ||
         llvm::any_of(f.getArgumentTypes(),
                      [&](Type t) { return holdsOne(waits_, t); });
}

// What a function uses after a call that may come back on another thread goes
// to that thread, so it must be `Sendable`. The check is local: a caller that
// uses more after its own call lent the same value, so it is asked there.
void Gen::checkMigrates(const Node &within, mlir::func::FuncOp f) {
  if (migrates_.empty())
    return;
  // Whether `op` gives the call a value of such a type to write.
  auto mayMove = [&](mlir::Operation *op) {
    if (op->hasAttr("pia.in_contract"))
      return false;
    auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
    if (!call)
      return mlir::isa<mlir::func::CallIndirectOp, BoxCallOp>(op) &&
             llvm::any_of(op->getOperandTypes(),
                          [&](Type t) { return migrates(t); });
    // By its signature, since a generic is checked before the functions that it
    // calls are made.
    auto sig = sigs_.find(call.getCallee().str());
    const std::vector<size_t> back =
        sig == sigs_.end() ? std::vector<size_t>() : threaded(sig->second);
    for (auto [i, v] : llvm::enumerate(call.getOperands()))
      if (migrates(v.getType()) &&
          (sig == sigs_.end() || llvm::is_contained(back, i) ||
           elementType(v.getType())))
        return true;
    return false;
  };
  // Why `v` cannot go along. A state is no value of the task's, since each
  // use finds its thread's own.
  auto stays = [&](Value v) -> std::optional<std::string> {
    auto arg = mlir::dyn_cast<mlir::BlockArgument>(v);
    if (arg && arg.getOwner() == &f.getBody().front() &&
        f.getArgAttr(arg.getArgNumber(), "pia.static"))
      return std::nullopt;
    return migrates(v.getType()) ? std::nullopt
                                 : whyStays(v.getType(), &Crossing::sendable);
  };
  // Whether only a loop's invariant reads what `op` makes, so no code does.
  std::function<bool(mlir::Operation *)> onlySaid = [&](mlir::Operation *op) {
    return mlir::isa<contract::InvariantOp>(op) ||
           (mlir::isa<FieldOp, NamesAtOp>(op) && !op->use_empty() &&
            llvm::all_of(op->getUsers(), onlySaid));
  };
  // Why something that `user` or an op in it reads stays, of what `before`
  // says was there before the call.
  auto reads = [&](mlir::Operation *user,
                   llvm::function_ref<bool(Value)> before)
      -> std::optional<std::string> {
    std::optional<std::string> why;
    user->walk([&](mlir::Operation *op) {
      if (!op->hasAttr("pia.in_contract") && !onlySaid(op))
        for (Value v : op->getOperands())
          if (before(v) && (why = stays(v)))
            return mlir::WalkResult::interrupt();
      return mlir::WalkResult::advance();
    });
    return why;
  };
  f.walk([&](mlir::Operation *call) {
    if (!mayMove(call))
      return;
    std::optional<std::string> why;
    // The call, and then each op around it.
    for (mlir::Operation *at = call; at != f && !why; at = at->getParentOp()) {
      // A later turn of a loop reads again what is from outside it.
      if (mlir::isa<mlir::LoopLikeOpInterface>(at))
        why = reads(at, [&](Value v) {
          return !at->isAncestor(v.getParentRegion()->getParentOp());
        });
      auto before = [&](Value v) {
        if (!v.getParentRegion()->isAncestor(at->getParentRegion()))
          return false;
        mlir::Operation *def = v.getDefiningOp();
        return !def || def->getBlock() != at->getBlock() ||
               def->isBeforeInBlock(at);
      };
      for (mlir::Operation *next = at->getNextNode(); next && !why;
           next = next->getNextNode())
        why = reads(next, before);
    }
    if (why)
      failAt(within, call->getLoc(),
             cat("this call may come back on another thread, and what it finds "
                 "there again must be Sendable: ",
                 *why));
  });
}

// How `rt` is sealed, if this module may not build or change one.
const Gen::Sealed *Gen::sealedElsewhere(RecordType rt) {
  if (sealed_.empty())
    return nullptr;
  auto it = sealed_.find(llvm::StringRef(rt.getName()).split('<').first.str());
  if (it == sealed_.end())
    return nullptr;
  const Sealed &s = it->second;
  // An imported generic's body is its own module's code (ADR 0043).
  const std::string &here = adlModule_.empty() ? moduleName_ : adlModule_;
  return s.module == here || llvm::is_contained(s.builders, here) ? nullptr
                                                                  : &s;
}

// Whether this module may build or change a value of `rt`; if not, an
// error at `at` says so. `what` is "built" or "changed".
bool Gen::mayBuild(RecordType rt, const Node &at, llvm::StringRef what) {
  const Sealed *sealed = sealedElsewhere(rt);
  if (const Side *side = sideOf(rt);
      side && !sealed && what == "changed" && at.text == side->field) {
    fail(at, cat("'", side->field, "' says of which name of '", side->state,
                 "' a ", typeName(rt),
                 " holds a side, so it stays as it was "
                 "made"));
    return false;
  }
  if (!sealed)
    return true;
  const Sealed &s = *sealed;
  std::string name = llvm::StringRef(rt.getName()).split('<').first.str();
  std::string who = s.module;
  for (size_t i = 0; i < s.builders.size(); ++i)
    who += (i + 1 == s.builders.size() ? " and " : ", ") + s.builders[i];
  fail(at, cat(name, " is sealed: only ", who,
               " can make one or replace "
               "its fields, so it cannot be ",
               what.str(),
               " here; use the "
               "functions ",
               s.module, " exports"));
  return false;
}

// What syntax::Sides left in the types marked `@side`.
void Gen::collectSides(const Node &program) {
  for (const syntax::NodePtr &item : program.kids) {
    const Node *tv = nullptr;
    if (sema::isGenericTypeItem(*item))
      tv = item->kids[3]->kids.back().get();
    else if (sema::isTypeItem(*item))
      tv = item->kids[3].get();
    if (!tv || tv->kids.size() < 2)
      continue;
    for (const syntax::NodePtr &a : tv->kids[1]->kids)
      if (a->text == "side" && a->kids.size() == 2) {
        Side s{a->kids[0]->text, a->kids[1]->text, a->flags == "many"};
        if (item->text.find('.') == std::string::npos && !moduleName_.empty())
          sides_[cat(moduleName_, ".", item->text)] = s;
        sides_[item->text] = std::move(s);
      }
  }
}

const Gen::Side *Gen::sideOf(Type t) const {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (sides_.empty() || !rt)
    return nullptr;
  auto it = sides_.find(rt.getName().split('<').first.str());
  return it == sides_.end() ? nullptr : &it->second;
}

void Gen::sidesIn(Type t, llvm::SmallVectorImpl<const Side *> &out,
                  unsigned depth) {
  const unsigned deepest = 8;
  if (sides_.empty() || !t || depth > deepest)
    return;
  if (Type e = elementType(t)) {
    sidesIn(e, out, depth + 1);
    return;
  }
  if (const Side *s = sideOf(t)) {
    out.push_back(s);
    return;
  }
  if (auto rt = mlir::dyn_cast<RecordType>(t))
    for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
      if (!rt.isSpecField(i) && !rt.isLentField(i))
        sidesIn(f, out, depth + 1);
  if (auto rec = mlir::dyn_cast<RecType>(t))
    for (const sema::Ctor *c : types_.ctorsOf(rec))
      if (c->payload)
        sidesIn(c->payload, out, depth + 1);
}

bool Gen::holdsSide(Type t) {
  llvm::SmallVector<const Side *> held;
  sidesIn(t, held);
  return !held.empty();
}

// The states that a call of `sig` may change because it takes over a side of
// them and does not name them: whoever has the side then may take its steps.
std::set<std::string> Gen::sidesTaken(const sema::FuncSig &sig) {
  std::set<std::string> out;
  if (sides_.empty())
    return out;
  std::vector<std::string> named;
  if (sig.item)
    named = sema::statesTaken(*sig.item);
  for (const sema::Param &p : sig.params) {
    if (p.spec || p.isStatic ||
        (sema::hasModifier(p.modifiers, "borrowed") &&
         !sema::hasModifier(p.modifiers, "inout")))
      continue;
    llvm::SmallVector<const Side *> held;
    sidesIn(p.type, held);
    for (const Side *side : held)
      if (!llvm::is_contained(named, side->state)) {
        out.insert(side->state);
        out.insert(side->state + syntax::kUsedSuffix);
      }
  }
  return out;
}

// The record literal `n` makes a value that holds a side of the name `id`.
// Nobody else may hold one of that name: the function that makes it is the
// first to use the name, and makes one. Where any number may hold the side,
// the name is one that was used.
bool Gen::sideMade(RecordType rt, const Node &n, const Node &id) {
  const Side &side = *sideOf(rt);
  const std::string used = side.state + syntax::kUsedSuffix;
  if (!lookup(used)) {
    fail(n, cat("a ", typeName(rt), " holds a side of '", side.state,
                "', so it is made by a function that gives '", side.state,
                "' a value for its name, as in 'let spec i : int = fresh ",
                side.state, " in ", side.state, " i <- ...'"));
    return false;
  }
  // What another module's code makes, that module has checked.
  if (!side.many && adlModule_.empty()) {
    llvm::StringRef site = n.flags;
    if (!site.consume_front(syntax::kSiteFlag)) {
      fail(n, cat("one ", typeName(rt),
                  " may be made for each name, and a "
                  "loop or a lambda may run more than "
                  "once; make it in a function that "
                  "the loop calls"));
      return false;
    }
    auto [fn, which] = site.rsplit(':');
    auto [first, isNew] = sideSites_.try_emplace(
        {fn.str(), rt.getName().split('<').first.str()}, which.str());
    if (!isNew && first->second != which) {
      fail(n, cat("one ", typeName(rt),
                  " may be made for each name, and this "
                  "function makes another; make each in "
                  "a call of its own"));
      return false;
    }
  }
  auto name = [&](const std::string &text) {
    return syntax::makeNode(NodeKind::Name, n.loc, text);
  };
  // Whether the name is used, now or before the function.
  auto isUsed = [&](bool before) {
    auto state = syntax::makeNode(NodeKind::Index, n.loc);
    state->add(name(used));
    state->add(syntax::makeNode(NodeKind::IntLit, n.loc, "0"));
    if (before) {
      auto old = syntax::makeNode(NodeKind::Apply, n.loc);
      old->add(name("old"));
      old->add(std::move(state));
      state = std::move(old);
    }
    auto at = syntax::makeNode(NodeKind::Apply, n.loc);
    at->add(name(syntax::kNamesAt));
    at->add(std::move(state));
    at->add(syntax::clone(id));
    auto is = syntax::makeNode(NodeKind::Binary, n.loc, "=");
    is->add(std::move(at));
    is->add(
        syntax::makeNode(NodeKind::BoolLit, n.loc, before ? "false" : "true"));
    return is;
  };
  auto ask = syntax::makeNode(
      NodeKind::Assert, n.loc,
      side.many ? "the name that this holds a side of was given"
                : "no other value holds this side of the name, as it was "
                  "unused before");
  syntax::NodePtr what = isUsed(false);
  if (!side.many) {
    auto both = syntax::makeNode(NodeKind::Binary, n.loc, "&&");
    both->add(isUsed(true));
    both->add(std::move(what));
    what = std::move(both);
  }
  ask->add(std::move(what));
  return genExpr(*ask, Type()).has_value();
}

// A loop that may change a state with sides keeps that the names of the sides
// this function holds were given: a name that was given stays given.
void Gen::keepSides() {
  if (sides_.empty() || ghost_ || contract_)
    return;
  std::set<std::string> hidden, said;
  std::vector<BindingPtr> held;
  for (const auto &scope : llvm::reverse(scopes_))
    for (const auto &[name, b] : scope)
      if (hidden.insert(name).second && b->value && holdsSide(b->type) &&
          !moved_.contains(b))
        held.push_back(b);
  for (const BindingPtr &b : held)
    eachSide(b->value, b->type, said, 0, [&](const Side &, Value given) {
      if (given)
        create<contract::InvariantOp>(given.getLoc(), given);
    });
}

// Asks that the names of the sides that `v` holds were given, where `n` hands
// it to a lambda, which `how` says.
bool Gen::handSides(const Node &n, Value v, Type t, const std::string &how) {
  bool fine = true;
  std::set<std::string> said;
  eachSide(v, t, said, 0, [&](const Side &side, Value given) {
    if (!given) {
      if (fine)
        fail(n, cat("this lambda ", how, " a side of '", side.state,
                    "', and nothing here says that its name was given; use "
                    "the side in a function that takes it as a parameter"));
      fine = false;
      return;
    }
    auto o = create<contract::ObligationOp>(
        given.getLoc(), contract::ObligationKind::assert_, given);
    o->setAttr("pia.claim",
               b_.getStringAttr(cat("the name of the side of '", side.state,
                                    "' that a lambda ", how, " was given")));
  });
  return fine;
}

// A lambda runs after it is made, and a name that was given stays given: so
// where it is made, the names of the sides it captures were given, and in it
// they were too (lambdaSides).
bool Gen::captureSides(const Node &lam, const Captures &caps) {
  if (sides_.empty() || ghost_ || contract_)
    return true;
  return llvm::all_of(caps, [&](const Capture &c) {
    return handSides(lam, c.binding->value, c.binding->type, "captures");
  });
}

static bool isLambda(const sema::FuncSig &sig) {
  llvm::StringRef name = sig.name;
  name.consume_front("apply[");
  return name.starts_with("lambda@");
}

// Nor does a lambda say what a call of it has to meet, so who calls it is asked
// here for the names of the sides it passes.
bool Gen::passSides(const Node &n, const sema::FuncSig &sig,
                    llvm::ArrayRef<Value> operands) {
  if (sides_.empty() || ghost_ || contract_ || !isLambda(sig))
    return true;
  for (auto [p, v] : llvm::zip(sig.params, operands))
    if (p.name != kSelf && !p.spec && !p.isStatic &&
        !handSides(n, v, v.getType(), "takes"))
      return false;
  return true;
}

// What captureSides and passSides asked, in the lambda.
void Gen::lambdaSides(const sema::FuncSig &sig) {
  if (sides_.empty() || ghost_ || !isLambda(sig))
    return;
  std::set<std::string> said;
  auto known = [&](const Side &, Value given) {
    if (given)
      derivedAssume(given.getLoc(), given);
  };
  for (const sema::Param &p : sig.params) {
    BindingPtr b = lookup(p.name);
    if (p.spec || p.isStatic || !b || !b->value)
      continue;
    auto closure = mlir::dyn_cast<RecordType>(b->type);
    if (p.name != kSelf || !closure) {
      eachSide(b->value, b->type, said, 0, known);
      continue;
    }
    // The ones it borrows too, unlike what a record lends.
    for (const auto &[name, t] :
         llvm::zip(closure.getFieldNames(), closure.getFieldTypes())) {
      if (!holdsSide(t))
        continue;
      auto part = create<FieldOp>(b->value.getLoc(), t, b->value, name);
      eachSide(part, t, said, 0, known);
      if (part->use_empty())
        part->erase();
    }
  }
}

// Calls `each` with every side that `v` holds and with whether its name was
// given, or null where this function does not have the state. `said` has the
// handles that are done, each by the value it is a part of and the fields that
// lead to it.
void Gen::eachSide(Value v, Type t, std::set<std::string> &said, unsigned depth,
                   llvm::function_ref<void(const Side &, Value)> each) {
  const unsigned deepest = 4;
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || depth > deepest || types_.isVariant(rt))
    return;
  Location l = v.getLoc();
  const Side *side = sideOf(rt);
  for (const auto &[i, name, ft] :
       llvm::enumerate(rt.getFieldNames(), rt.getFieldTypes())) {
    if (!side) {
      if (!rt.isSpecField(i) && !rt.isLentField(i) && holdsSide(ft)) {
        auto part = create<FieldOp>(l, ft, v, name);
        eachSide(part, ft, said, depth + 1, each);
        if (part->use_empty())
          part->erase();
      }
      continue;
    }
    if (name.getValue() != side->field)
      continue;
    std::string path;
    Value whole = v;
    while (auto f = whole.getDefiningOp<FieldOp>()) {
      path += cat(".", f.getField().str());
      whole = f.getInput();
    }
    path +=
        cat(" of ", reinterpret_cast<uintptr_t>(whole.getAsOpaquePointer()));
    BindingPtr used = lookup(side->state + syntax::kUsedSuffix);
    auto arr = used ? mlir::dyn_cast<ArrayType>(used->type) : ArrayType();
    auto names =
        arr ? mlir::dyn_cast<NamesType>(arr.getElementType()) : NamesType();
    if (!said.insert(path).second)
      return;
    if (!names) {
      each(*side, Value());
      return;
    }
    Value zero = create<mlir::arith::ConstantIndexOp>(l, 0);
    Value all = create<LoadOp>(l, names, used->value, zero);
    each(*side, create<NamesAtOp>(l, names.getValueType(), all,
                                  create<FieldOp>(l, ft, v, name)));
    return;
  }
}

// A call takes over a side only where piac knows which function it is of
// (sidesTaken): of any other, nobody could say who holds the side then, and so
// who may change the state.
void Gen::checkSides(const Node &within, mlir::func::FuncOp f) {
  if (sides_.empty())
    return;
  f.walk([&](mlir::Operation *op) {
    if (op->hasAttr("pia.in_contract") ||
        !mlir::isa<mlir::func::CallIndirectOp, BoxCallOp>(op))
      return;
    for (Value v : op->getOperands()) {
      llvm::SmallVector<const Side *> held;
      sidesIn(v.getType(), held);
      if (held.empty())
        continue;
      const std::string &state = held.front()->state;
      failAt(within, op->getLoc(),
             cat("this call, of a function known only when it runs, is given a "
                 "value that holds a side of '",
                 state, "', so nobody can say who may change '", state,
                 "' after it; call the function by its name"));
      return;
    }
  });
}

// A `@linear` type, or a record, variant or instance holding one.
// Whether a value of type `t` owns the slices it holds: it is
// `@linear` or has a `drop`, so it is never copied (ADR 0048).
// It owns only the slices it holds itself, or in a part that owns
// them, as a vec's lease does: a slice reached through a plain record,
// such as the slabs of a `@linear` heap, is its region's, since nothing
// gives that record's memory back.
bool Gen::ownsSlices(Type t, unsigned depth) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt || depth > 8 || !hasOneOwner(t))
    return false;
  for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
    if (!rt.isLentField(i) &&
        (mlir::isa<SliceType>(f) || ownsSlices(f, depth + 1)))
      return true;
  return false;
}

// Whether `t` holds a slice that no part of it owns.
bool Gen::viewsSlices(Type t, unsigned depth) {
  if (mlir::isa<SliceType>(t))
    return true;
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return depth <= 8 && viewsSlices(a.getElementType(), depth + 1);
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || depth > 8)
    return false;
  bool owner = isLinear(t) || hasDrop(t);
  return llvm::any_of(rt.getFieldTypes(), [&](Type f) {
    return !(owner && mlir::isa<SliceType>(f)) && viewsSlices(f, depth + 1);
  });
}

// Whether a record owns slices, as ownsSlices says, or is linear or has
// a drop and holds slices in a record of its own, such as a slab built
// from leases: being linear, it holds them alone (apartOwned).
bool Gen::ownsSlicesWithin(Type t) {
  if (ownsSlices(t))
    return true;
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt || !hasOneOwner(t))
    return false;
  for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
    if (!rt.isLentField(i) && holdsSlices(f))
      return true;
  return false;
}

// Track loans of every slice type a `t` holds, in itself or in a field,
// as `mayBorrow` asks: a read-only parameter's slices are lent (#1456).
void Gen::markSlicesLent(Type t, unsigned depth) {
  if (mlir::isa_and_nonnull<SliceType>(t))
    lentTypes_.insert(t.getAsOpaquePointer());
  if (Type e = t && depth <= 8 ? elementType(t) : Type()) {
    if (!ownsSlicesWithin(e))
      markSlicesLent(e, depth + 1);
    return;
  }
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt || depth > 8)
    return;
  for (Type f : rt.getFieldTypes())
    markSlicesLent(f, depth + 1);
}

// Track loans of every function reference a `t` holds: the code of one in
// a value that a call lent ends with the lender, wherever a `match`, a
// field or a call takes it (ADR 0139).
void Gen::markReferencesLent(Type t) {
  anyReference(t, [&](Type f) {
    lentTypes_.insert(f.getAsOpaquePointer());
    return false;
  });
}

// Whether a `t` can hold a function reference that a call lent.
bool Gen::holdsLentReferences(Type t) {
  return anyReference(
      t, [&](Type f) { return lentTypes_.count(f.getAsOpaquePointer()) > 0; });
}

// Whether a `t` can hold what a call lent, though it holds no slice: such a
// function reference, or a field that is a loan (ADR 0105), as in the frame
// of a task that borrows a lock.
bool Gen::holdsLoans(Type t, unsigned depth) {
  if (!t || depth > 8)
    return false;
  if (depth == 0 && holdsLentReferences(t))
    return true;
  if (Type e = elementType(t))
    return holdsLoans(e, depth + 1);
  auto rt = mlir::dyn_cast<RecordType>(t);
  return rt && (!rt.getLentFields().empty() ||
                llvm::any_of(rt.getFieldTypes(),
                             [&](Type f) { return holdsLoans(f, depth + 1); }));
}

// Whether a value of type t holds a slice, in itself or in a field.
bool Gen::holdsSlices(Type t, unsigned depth) {
  if (mlir::isa<SliceType>(t))
    return true;
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return depth <= 8 && holdsSlices(a.getElementType(), depth + 1);
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt || depth > 8)
    return false;
  return llvm::any_of(rt.getFieldTypes(),
                      [&](Type f) { return holdsSlices(f, depth + 1); });
}

bool Gen::isLinear(Type t) {
  if (!t || (linear_.empty() && linearGenerics_.empty()))
    return false;
  if (linear_.count(t.getAsOpaquePointer()))
    return true;
  if (auto rt = mlir::dyn_cast<RecordType>(t)) {
    llvm::StringRef name = rt.getName();
    if (size_t lt = name.find('<'); lt != llvm::StringRef::npos)
      if (linearGenerics_.count(name.substr(0, lt).str()))
        return true;
  }
  // One with a `drop` need not be consumed: that takes the fields over.
  if (hasDrop(t))
    return false;
  // A field that holds a loan (ADR 0105) is its lender's to consume.
  if (auto rt = mlir::dyn_cast<RecordType>(t))
    for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
      if (!rt.isLentField(i) && isLinear(f))
        return true;
  return false;
}

} // namespace pia::irgen
