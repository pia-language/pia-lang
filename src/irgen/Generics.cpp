// Gen's methods for generic functions, proved once, and instances.
#include "irgen/Gen.h"

namespace pia::irgen {

// A type of this program that `type` names and no interface lists. A
// qualified name, `M.t`, is a type imported from another module's
// interface, so it is already public there (ADR 0039).
std::optional<std::string>
Gen::privateType(const Node &type, const std::set<std::string> &shown) {
  if ((type.kind == NodeKind::TypeName || type.kind == NodeKind::TypeInst) &&
      typeItem(type.text) && !shown.count(type.text) &&
      type.text.find('.') == std::string::npos) {
    // A generator's frame has no name to list, but what it yields does.
    if (llvm::StringRef(type.text).ends_with("'gen"))
      return privateType(*typeItem(type.text)->kids[3]->kids[0]->kids[1],
                         shown);
    return type.text;
  }
  for (const syntax::NodePtr &k : type.kids)
    if (std::optional<std::string> name = privateType(*k, shown))
      return name;
  return std::nullopt;
}

// The top-level `let t = type ...` named `name`, if any.
const Node *Gen::typeItem(const std::string &name) const {
  for (const auto &[n, item] : typeItems_)
    if (n == name)
      return item;
  return nullptr;
}

// Whether a type item's name starts with `prefix`, as a theory's sorts
// start with `T.`.
bool Gen::typeItemWithPrefix(const std::string &prefix) const {
  for (const auto &[n, item] : typeItems_)
    if (llvm::StringRef(n).starts_with(prefix))
      return true;
  return false;
}

// Whether two trees are the same apart from locations and comments.
// Whether the type item `own` has the definition `shown`, as an
// interface writes it. A distinct type's definition was rewritten to the
// record that holds its value (meta/Expand.cpp, makeDistinct), so its
// one field's type is what the interface shows.
bool Gen::sameDefinition(const Node &own, const Node &shown) {
  const Node &value = *own.kids[3];
  if (own.flags.find("distinct") == std::string::npos || value.kids.empty() ||
      value.kids[0]->kind != NodeKind::RecordType ||
      value.kids[0]->kids.size() != 1 ||
      !llvm::StringRef(value.kids[0]->kids[0]->text).starts_with("raw#") ||
      shown.kids.size() != value.kids.size())
    return sameTree(value, shown);
  const Node &under = *value.kids[0]->kids[0]->kids[0]->kids[1];
  if (!sameTree(under, *shown.kids[0]))
    return false;
  for (size_t i = 1; i < value.kids.size(); ++i)
    if (!sameTree(*value.kids[i], *shown.kids[i]))
      return false;
  return true;
}

bool Gen::sameTree(const Node &a0, const Node &b0) {
  auto code = [](const Node &n) {
    std::vector<const Node *> out;
    for (const syntax::NodePtr &k : n.kids)
      if (k->kind != NodeKind::Comment)
        out.push_back(k.get());
    return out;
  };
  // Its own stack of pairs to compare (#642).
  std::vector<std::pair<const Node *, const Node *>> todo{{&a0, &b0}};
  while (!todo.empty()) {
    auto [a, b] = todo.back();
    todo.pop_back();
    // A lender a region pass has marked "region" is the same name, as
    // written, as one it has not reached yet: a generic definition is
    // kept as written for its instances (#1469).
    auto flags = [](const Node &n) {
      return n.flags == "region" ? llvm::StringRef() : llvm::StringRef(n.flags);
    };
    if (a->kind != b->kind || a->text != b->text || flags(*a) != flags(*b))
      return false;
    std::vector<const Node *> x = code(*a), y = code(*b);
    if (x.size() != y.size())
      return false;
    for (size_t i = x.size(); i-- > 0;)
      todo.emplace_back(x[i], y[i]);
  }
  return true;
}

// Whether `piac --verify-only` may select a goal of `generic`'s proof or
// of one of its instances. An imported generic is proved by its own
// module, and its check here only lets its instances be discharged by
// that proof; an instance's goals are at its ops, which are where the
// generic was written, in its module's file. So the check, which for a
// library such as the B+ tree map is most of a partial run (#1423), is
// needed only when a selection names another file than this one, or
// the generic.
bool Gen::mayBeSelected(const sema::FuncSig &generic) const {
  if (options_.verifyOnly.empty() || !generic.item ||
      fromModule(*generic.item).empty() ||
      !syntax::sourceOrigin(generic.item->loc.origin))
    return true;
  llvm::StringRef here = llvm::sys::path::filename(file_.getValue());
  llvm::StringRef name(generic.name);
  for (llvm::StringRef spec : options_.verifyOnly) {
    bool file = spec.ends_with(".pia") || spec.ends_with(".pia.md");
    if (file || spec.contains(':')) {
      llvm::StringRef path = file ? spec : spec.split(':').first;
      if (llvm::sys::path::filename(path) != here)
        return true;
      continue;
    }
    if (name.starts_with(spec) || spec.starts_with(name))
      return true;
  }
  return false;
}

// What `generic` promises of each of its type parameters, as text: two
// generics whose parameters have the same name and the same text can share
// a stand-in for it.
//
// What is made at some stand-ins, `max<t>`, can tell apart only the
// promises that speak of those stand-ins alone: a concept is looked up by
// its arguments, and a promised function is called with arguments of its
// parameters' types. So each promise is part of the text of one parameter
// it speaks of, and is part of every parameter's when it speaks of none.
// It names the other parameters of its concept too, so their texts join
// that parameter's. `Freeing a k` is then a promise of `a`, and a generic
// without it still shares a stand-in for `k`.
const std::map<std::string, std::string> &
Gen::promisesOf(const sema::FuncSig &generic) {
  std::ostringstream os;
  os << fromModule(*generic.item) << ": "
     << llvm::join(generic.typeParams, " ");
  for (const syntax::NodePtr &p : generic.item->kids[0]->kids)
    if (const Node *pred = wherePredicate(*p)) {
      os << "; " << p->text << ": ";
      syntax::dump(os, *pred);
    }
  auto [it, made] = promisesOf_.try_emplace(os.str());
  std::map<std::string, std::string> &out = it->second;
  if (!made)
    return out;

  PromisesAside aside(*this);
  AdlScope adl(adlModule_, fromModule(*generic.item));
  const std::vector<std::string> &params = generic.typeParams;
  std::map<std::string, Type> bound;
  for (const std::string &t : params) {
    bound[t] = RecordType::get(&ctx_, t, {}, {});
    standIns_.insert(bound[t]);
    archetypes_[bound[t]] = {t, {}, {}};
  }
  // A constraint that names no type is reported by the check itself.
  size_t errors = diags_.count();
  promiseConstraints(generic, bound);
  diags_.truncate(errors);

  std::map<std::string, std::set<std::string>> own, joins;
  auto add = [&](llvm::ArrayRef<Type> speaksOf, const std::string &text) {
    std::vector<std::string> to;
    for (Type t : speaksOf)
      for (const std::string &p : params)
        if (to.empty() && builtFrom(t, bound[p]))
          to.push_back(p);
    if (to.empty())
      to = params;
    for (const std::string &p : to) {
      own[p].insert(text);
      for (llvm::StringRef rest = text; !rest.empty();) {
        llvm::StringRef word = rest.take_while(inName);
        if (llvm::is_contained(params, word))
          joins[p].insert(word.str());
        rest = rest.drop_front(std::max<size_t>(word.size(), 1));
      }
    }
  };
  for (auto &[key, ca] : promisedArgs_)
    add(ca.second, key);
  for (const sema::FuncSig &r : promisedSigs_) {
    std::vector<Type> takes;
    takes.reserve(r.params.size());
    for (const sema::Param &p : r.params)
      takes.push_back(p.type);
    add(takes,
        cat(r.name, " : ", spellTypes(takes), " -> ", typeName(r.result)));
  }
  for (const std::string &t : params) {
    std::set<std::string> joined = {t};
    std::vector<std::string> todo = {t};
    while (!todo.empty()) {
      std::string p = std::move(todo.back());
      todo.pop_back();
      for (const std::string &q : joins[p])
        if (joined.insert(q).second)
          todo.push_back(q);
    }
    std::string &text = out[t];
    for (const std::string &p : joined)
      text += cat(p, ": ", llvm::join(own[p], ", "), "\n");
  }
  return out;
}

// Whether `t` is `part`, or a buffer or a record of it.
bool Gen::builtFrom(Type t, Type part) {
  if (t == part)
    return true;
  if (auto r = mlir::dyn_cast_or_null<RecordType>(t))
    return llvm::any_of(r.getFieldTypes(),
                        [&](Type f) { return builtFrom(f, part); });
  if (auto a = mlir::dyn_cast_or_null<ArrayType>(t))
    return builtFrom(a.getElementType(), part);
  if (auto sl = mlir::dyn_cast_or_null<SliceType>(t))
    return builtFrom(sl.getElementType(), part);
  return false;
}

// Gives the stand-ins named as the type parameters are written, `t`, to
// the promises that most of the program's generics make of a `t`, so that
// few proofs are over a `t'`, and which ones does not depend on what is
// being proved.
void Gen::nameStandIns(llvm::ArrayRef<const sema::FuncSig *> generics) {
  std::map<std::string, std::map<std::string, unsigned>> uses;
  for (const sema::FuncSig *g : generics)
    if (g->valueParams.empty())
      for (const auto &[t, promises] : promisesOf(*g))
        ++uses[t][promises];
  for (const auto &[t, by] : uses) {
    auto most = std::max_element(
        by.begin(), by.end(),
        [](const auto &a, const auto &b) { return a.second < b.second; });
    standInOf_[{t, most->first}] = t;
    standInNames_.insert(t);
  }
}

// The name of the stand-in for the type parameter `t` of a generic that
// promises `promises` of it: one for each `t` and `promises`.
const std::string &Gen::standInName(const std::string &t,
                                    const std::string &promises) {
  std::string &name = standInOf_[{t, promises}];
  if (name.empty()) {
    name = t;
    while (!standInNames_.insert(name).second)
      name += '\'';
    if (name != t)
      standInFor_[name] = t;
  }
  return name;
}

// Generates the body of `symbol`, a generic, once with each type
// parameter standing for an unknown type: a record named after it with
// no fields. A call with an argument of such a type resolves against the
// requirements of the concepts its constraints promise, and nothing else
// it can do with a value of that type than pass it on. The generated
// function, and every instance it made, is thrown away.
//
// What a proof keeps is named after the stand-ins, `Same<t>.symmetric` or
// `max<t>`, and is shared by the generics whose parameters have the same
// names. That holds only while the same is promised of them, since which
// function a call or a concept finds at `t` depends on it: a generic that
// promises something else of its `t` has a stand-in of its own for it,
// `t'` (#1725, promisesOf).
void Gen::checkDefinition(const std::string &symbol) {
  const sema::FuncSig &generic = sigs_.at(symbol);
  // A value parameter has no stand-in: `vec u8 n` is a type only for a
  // known n, so each instance is checked and proved on its own. `run`
  // notes it for the report once it knows which instances were made.
  if (!generic.valueParams.empty())
    return;
  AdlScope adl(adlModule_, scopeModule(*generic.item));
  std::map<std::string, Type> bound;
  for (const std::string &t : generic.typeParams) {
    std::string name = standInName(t, promisesOf(generic).at(t));
    Type a = RecordType::get(&ctx_, name, {}, {});
    bound[t] = a;
    archetypes_[a] = {t, {}, {}};
    standIns_.insert(a);
  }
  if (!promiseConstraints(generic, bound)) {
    archetypes_.clear();
    promised_.clear();
    promisedArgs_.clear();
    promisedFns_.clear();
    return;
  }
  std::string key = cat("definition of ", generic.name);
  sema::FuncSig check = generic;
  check.name = key;
  check.typeArgs = bound;
  check.result = Type();
  std::map<std::string, std::optional<std::string>> savedMet = met_;
  size_t pending = pendingInstances_.size();
  // The signatures that were here before the check, in sigs_'s order, so
  // telling them apart below is one merge walk rather than a tree of every
  // name built for every generic checked.
  std::vector<std::string> before;
  before.reserve(sigs_.size());
  for (auto &[k, v] : sigs_)
    before.push_back(k);
  checking_ = true;
  opaqueStandIn_ = false;
  sized_ = false;
  perInstance_.clear();
  // A signature that applies a type-level metaprogram to a type
  // parameter, as in `: widen t`, has a type that is only known for
  // each instance, so its body is checked in each instance instead
  // (ADR 0035).
  size_t errors = diags_.count();
  bool generated = false;
  if (sema::resolveSignature(check, types_, diags_) && !opaqueStandIn_) {
    sigs_.emplace(key, std::move(check));
    {
      llvm::SaveAndRestore<bool> definition(defining_, true);
      genFunction(key);
    }
    generated = true;
    // While the type parameters and what they promise are known.
    if (auto f = module_.lookupSymbol<mlir::func::FuncOp>(key)) {
      checkMigrates(*generic.item, f);
      checkSides(*generic.item, f);
    }
  }
  // A body that passed the check is proved once, over its type
  // parameters as uninterpreted sorts, when it is parametric (ADR 0043,
  // step 1). Otherwise only its instances are proved, and the report
  // says why.
  std::set<std::string> kept;
  std::vector<std::string> concrete;
  if (isTheoryFact(*generic.item))
    diags_.truncate(errors); // nothing to prove: see checkCompares
  else if (generated && diags_.count() == errors && !perInstance_.empty())
    notParametric(generic, perInstance_);
  else if (generated && diags_.count() == errors)
    keepGenericProof(generic, key, bound, pending, kept, concrete);
  else if (generated || opaqueStandIn_)
    notParametric(generic, "its signature applies a type-level "
                           "metaprogram to a type parameter");
  checking_ = false;
  // An error names a type parameter as it is written, not its stand-in.
  if (diags_.count() > errors && !standInFor_.empty()) {
    std::vector<syntax::Diagnostic> made(diags_.errors().begin() + errors,
                                         diags_.errors().end());
    diags_.truncate(errors);
    for (syntax::Diagnostic &d : made)
      diags_.error(d.loc, sema::asWritten(d.message, standInFor_));
  }
  // Nothing else the check made survives it.
  if (!kept.count(key))
    if (auto f = module_.lookupSymbol<mlir::func::FuncOp>(key))
      f.erase();
  auto was = before.begin();
  for (auto it = sigs_.begin(); it != sigs_.end();) {
    while (was != before.end() && *was < it->first)
      ++was;
    bool existed = was != before.end() && *was == it->first;
    if (existed || kept.count(it->first)) {
      ++it;
      continue;
    }
    it = sigs_.erase(it);
  }
  pendingInstances_.resize(pending);
  // The instances at concrete types that the kept proof calls are made
  // as ordinary instances, outside the check (#815).
  for (const std::string &k : concrete)
    pendingInstances_.push_back(k);
  met_ = std::move(savedMet);
  promised_.clear();
  promisedArgs_.clear();
  promisedFns_.clear();
  promisedSigs_.clear();
  archetypes_.clear();
}

// `a = b` for values of the stand-in type `t`: a call of `pia.eq<t>`,
// which the verifier encodes as equality in t's sort (ADR 0043).
Value Gen::standInEq(Location l, Value a, Value b, Type t) {
  std::string name = cat("pia.eq<", typeName(t), ">");
  if (!module_.lookupSymbol<mlir::func::FuncOp>(name)) {
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToEnd(module_.getBody());
    auto f = create<mlir::func::FuncOp>(
        l, name, b_.getFunctionType({t, t}, {b_.getI1Type()}));
    f.setPrivate();
    f->setAttr(PiaDialect::getSpecAttrName(), b_.getUnitAttr());
    f->setAttr("pia.generic_eq", b_.getUnitAttr());
    f->setAttr("pia.generic_proof", b_.getStringAttr("="));
  }
  return create<mlir::func::CallOp>(l, name, mlir::TypeRange{b_.getI1Type()},
                                    mlir::ValueRange{a, b})
      .getResult(0);
}

// `size_of t` for a type that is or holds a stand-in, in a proof over
// sorts: a call of `pia.size_of<t>`, a constant of t's theory that the
// verifier leaves unknown, so what is proved holds for every size an
// instance can have (#1513). It is taken to be at least a byte. A type that
// has none, such as unit, is no instance of that proof: a function that asks
// for the size of one is marked `pia.no_bytes`, and proved on its own (#2447).
Value Gen::standInSize(Location l, Type t) {
  mlir::Operation *before = lastMade();
  Value s = sizeSymbol(l, t);
  if (!contract_ && !ghost_)
    derivedAssume(l, cmp(l, CmpPredicate::ge, s, counterConst(l, 1)));
  markSizeFacts(s.getDefiningOp(), before);
  return s;
}

// Notes that `v`, a number in an instance, is the bytes of a `t`, for which
// the generic's proof has a call of `pia.size_of` (verify::wholeInstances).
Value Gen::saySize(Value v, Type t) {
  if (auto c = v.getDefiningOp<ConstantOp>(); c && inInstance_ && !checking_)
    c->setAttr("pia.size_says", b_.getStringAttr(typeName(t)));
  return v;
}

// Whether `t` is or holds a type that this instance has for a type parameter,
// so that the generic's proof knows no size of it.
bool Gen::ofInstance(Type t) {
  if (checking_ || !t)
    return false;
  return t
      .walk([&](Type e) {
        return llvm::is_contained(instanceTypes_, e)
                   ? mlir::WalkResult::interrupt()
                   : mlir::WalkResult::advance();
      })
      .wasInterrupted();
}

// The operation made last in the block that is being written, or null.
mlir::Operation *Gen::lastMade() {
  mlir::Block *block = b_.getInsertionBlock();
  if (block->empty())
    return nullptr;
  auto at = b_.getInsertionPoint();
  return at == block->begin() ? nullptr : &*std::prev(at);
}

// Marks what was made after `before`, but for `size`, a type's size, as what
// the proof is told of that size.
void Gen::markSizeFacts(mlir::Operation *size, mlir::Operation *before) {
  mlir::Block *block = b_.getInsertionBlock();
  auto at = before ? std::next(before->getIterator()) : block->begin();
  for (; at != b_.getInsertionPoint(); ++at)
    if (&*at != size)
      at->setAttr("pia.size_fact", b_.getUnitAttr());
}

// That constant, with nothing said about it.
Value Gen::sizeSymbol(Location l, Type t) {
  std::string name = cat("pia.size_of<", typeName(t), ">");
  Type usize = types_.usize();
  if (!module_.lookupSymbol<mlir::func::FuncOp>(name)) {
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToEnd(module_.getBody());
    auto f =
        create<mlir::func::FuncOp>(l, name, b_.getFunctionType({}, {usize}));
    f.setPrivate();
    f->setAttr(PiaDialect::getSpecAttrName(), b_.getUnitAttr());
    f->setAttr(PiaDialect::getAbstractAttrName(), b_.getUnitAttr());
    f->setAttr("pia.theory", b_.getStringAttr("size_of"));
    f->setAttr("pia.generic_proof", b_.getStringAttr("size_of"));
    f->setAttr("pia.generic_size", b_.getUnitAttr());
  }
  sized_ = true;
  return create<mlir::func::CallOp>(l, name, mlir::TypeRange{usize},
                                    mlir::ValueRange{})
      .getResult(0);
}

// Why a generic with a value parameter is proved only at its instances.
std::string Gen::onlyInstanceKnows(const sema::FuncSig &generic) {
  for (const std::string &name : generic.valueParams)
    if (!sema::isLiteralParam(name))
      return cat("only an instance knows its value parameter '", name, "'");
  return "it takes a literal";
}

// Records why `generic` is proved only at its instances, for the report.
void Gen::notParametric(const sema::FuncSig &generic, const std::string &why) {
  for (const NotParametric &n : notParametric_)
    if (n.generic == generic.name)
      return;
  syntax::SourceLoc at = generic.item->loc;
  notParametric_.push_back(
      {cat(file_.str(), ":", at.line, ":", at.column), generic.name, why});
}

// A proof at stand-ins keeps which slots of its stand-in buffers are
// full only when it says so, testing `moved xs.[i]` in a contract or
// assertion: then it is proved once for every instance, linear ones
// included (#1141). One that never tests a slot is proved as if its
// elements were copied, and an instance whose stores move elements is
// proved on its own (dischargedByGeneric, #1333).
void Gen::unmarkStandInSlots(mlir::func::FuncOp f) {
  // The element types whose slots it tests, itself or through a spec
  // function it calls, as a map's `valid` does (#1141). Stores of the
  // other stand-ins, a map's values, stay copies.
  llvm::DenseSet<Type> tested;
  llvm::DenseSet<mlir::Operation *> seen;
  // The module's functions by name, once: lookupSymbol scans the module,
  // and the walk below meets every call of every spec function reached,
  // for every generic kept, which made it most of generating a large
  // module such as BtreeMap.
  llvm::DenseMap<mlir::StringAttr, mlir::func::FuncOp> functions;
  for (auto g : module_.getOps<mlir::func::FuncOp>())
    functions.try_emplace(g.getSymNameAttr(), g);
  std::function<void(mlir::func::FuncOp)> collect = [&](mlir::func::FuncOp g) {
    if (!g || !seen.insert(g).second)
      return;
    g.walk([&](mlir::Operation *op) {
      if (auto m = mlir::dyn_cast<MovedOp>(op)) {
        Type t = m.getBuffer().getType();
        if (auto sl = mlir::dyn_cast<SliceType>(t))
          tested.insert(sl.getElementType());
        else if (auto a = mlir::dyn_cast<ArrayType>(t))
          tested.insert(a.getElementType());
        return;
      }
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
        if (auto callee = functions.lookup(call.getCalleeAttr().getAttr()))
          if (callee->hasAttr("pia.spec"))
            collect(callee);
    });
  };
  collect(f);
  llvm::SmallVector<StoreOp> gone;
  f.walk([&](StoreOp s) {
    Type t = s.getValue().getType();
    if (!standIns_.contains(t) || tested.contains(t))
      return;
    // The store that marks a move puts back the value read, so without
    // its mark it says nothing.
    if (s->hasAttr("pia.moved_out"))
      gone.push_back(s);
    s->removeAttr("pia.fills");
  });
  for (StoreOp s : gone)
    s.erase();
}

// Why the function `f`, made at stand-in types, is not one the verifier
// can prove over sorts, or empty. Values of a type parameter may only be
// passed on, stored in and loaded from buffers and records, chosen
// between by `if`, and given to the concepts' functions. A record, or a
// variant, is its fields in the proof as anywhere else, those of a type
// parameter over its sort (#770); only a record with no fields, which
// has no leaves, cannot stand beside the stand-ins, which are records
// with no fields too.
std::string Gen::notAbstract(mlir::func::FuncOp f) {
  // Each type's answer is kept: a body asks of the same few types at
  // every operation, and a large record is many fields deep (#1803).
  llvm::DenseMap<Type, bool> plainOf, touchesOf;
  std::function<bool(Type)> plain = [&](Type t) -> bool {
    if (!t)
      return true;
    if (auto k = plainOf.find(t); k != plainOf.end())
      return k->second;
    bool is = true;
    if (standIns_.contains(t))
      is = true;
    else if (auto r = mlir::dyn_cast<RecordType>(t))
      is = !r.getFieldTypes().empty() && llvm::all_of(r.getFieldTypes(), plain);
    else if (auto a = mlir::dyn_cast<ArrayType>(t))
      is = plain(a.getElementType());
    else if (auto sl = mlir::dyn_cast<SliceType>(t))
      is = plain(sl.getElementType());
    plainOf[t] = is;
    return is;
  };
  std::function<bool(Type)> touches = [&](Type t) -> bool {
    if (auto k = touchesOf.find(t); k != touchesOf.end())
      return k->second;
    bool does = false;
    if (standIns_.contains(t))
      does = true;
    else if (auto r = mlir::dyn_cast<RecordType>(t))
      does = llvm::any_of(r.getFieldTypes(), touches);
    else if (auto a = mlir::dyn_cast<ArrayType>(t))
      does = touches(a.getElementType());
    else if (auto sl = mlir::dyn_cast<SliceType>(t))
      does = touches(sl.getElementType());
    touchesOf[t] = does;
    return does;
  };
  std::string why;
  for (Type t : f.getArgumentTypes())
    if (!plain(t))
      why = cat("it takes a value of ", typeName(t));
  for (Type t : f.getResultTypes())
    if (!plain(t))
      why = cat("it returns a value of ", typeName(t));
  if (!why.empty())
    return why;
  f.walk([&](mlir::Operation *op) {
    if (!why.empty())
      return;
    for (Type t : op->getResultTypes())
      if (!plain(t))
        why = cat("it makes a value of ", typeName(t));
    for (Type t : op->getOperandTypes())
      if (!plain(t))
        why = cat("it uses a value of ", typeName(t));
    if (!why.empty())
      return;
    bool abstract = llvm::any_of(op->getOperandTypes(), touches) ||
                    llvm::any_of(op->getResultTypes(), touches);
    if (!abstract)
      return;
    if (mlir::isa<mlir::func::CallOp, mlir::func::ReturnOp, mlir::scf::IfOp,
                  mlir::scf::YieldOp, mlir::scf::WhileOp,
                  mlir::scf::ConditionOp, mlir::scf::ForOp, LoadOp, StoreOp,
                  SliceOp, LenOp, RecordOp, FieldOp, ArbitraryOp, EmptyOp,
                  MovedOp, ViewOp, LoanOp, AddressOp, GeneratorOp, ClosureEnvOp,
                  ClosureUnpackOp, ClosureStoreOp, DebugLocalOp, MarkOp>(op))
      return;
    if (op->getDialect() && op->getDialect()->getNamespace() == "pia_contract")
      return;
    why = cat("it applies '", op->getName().getStringRef().str(),
              "' to a value of a type parameter");
  });
  return why;
}

// Whether `t` is a stand-in or is made of one.
bool Gen::mentionsStandIn(Type t) {
  if (!t)
    return false;
  if (standIns_.contains(t))
    return true;
  if (auto r = mlir::dyn_cast<RecordType>(t))
    return llvm::any_of(r.getFieldTypes(),
                        [&](Type f) { return mentionsStandIn(f); });
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return mentionsStandIn(a.getElementType());
  if (auto sl = mlir::dyn_cast<SliceType>(t))
    return mentionsStandIn(sl.getElementType());
  return false;
}

// Why a cost the proof `f` counts cannot be bounded over sorts, or
// empty: a call, perhaps through others, of a requirement that writes or
// returns a record (#770), whose cost the concept does not bound, is
// known only at each instance's own function (ADR 0062).
// `symbols` is the module's table, which nothing here changes.
std::string Gen::unboundedCost(mlir::func::FuncOp f,
                               const mlir::SymbolTable &symbols) {
  std::string why;
  // A callee is asked of once per counter, however many costs name it.
  std::set<std::pair<std::string, std::string>> asked;
  f.walk([&](ConstantOp c) {
    auto callee = c->getAttrOfType<mlir::StringAttr>("pia.cost_of");
    auto counter = c->getAttrOfType<mlir::StringAttr>("pia.cost_counter");
    if (!why.empty() || !callee || !counter ||
        !asked.emplace(callee.str(), counter.str()).second)
      return;
    std::set<std::string> seen;
    if (std::string r =
            unboundedRequirement(callee.str(), counter.str(), seen, symbols);
        !r.empty())
      why = cat("the requirement '", r, "' has no bound on ", counter.str());
  });
  return why;
}

// The requirement on contract that `symbol` calls, perhaps through other
// functions, with no bound on `counter`, or empty.
std::string Gen::unboundedRequirement(const std::string &symbol,
                                      const std::string &counter,
                                      std::set<std::string> &seen,
                                      const mlir::SymbolTable &symbols) {
  auto f = symbols.lookup<mlir::func::FuncOp>(symbol);
  if (!f || !seen.insert(symbol).second)
    return "";
  if (f->hasAttr("pia.requirement")) {
    auto sig = sigs_.find(symbol);
    return sig == sigs_.end() || !costClause(sig->second, counter) ? symbol
                                                                   : "";
  }
  std::string found;
  f.walk([&](mlir::func::CallOp c) {
    if (found.empty())
      found = unboundedRequirement(c.getCallee().str(), counter, seen, symbols);
  });
  return found;
}

// Keeps the check's body of `generic`, made at the stand-ins `bound`, as
// its generic proof: the instances it made at the stand-ins, each
// requirement of its constraints as an uninterpreted function, and each
// requirement's contract as an axiom about it. The use check proves
// every requirement contract at every type that meets the concept, so
// the axioms hold of every instance. Laws wait for step 3. `pending` is
// where the check's queued instances start; `kept` gets the symbols that
// survive.
void Gen::keepGenericProof(const sema::FuncSig &generic, const std::string &key,
                           const std::map<std::string, Type> &bound,
                           size_t pending, std::set<std::string> &kept,
                           std::vector<std::string> &concrete) {

  for (const syntax::NodePtr &p : generic.item->kids[0]->kids)
    if (const Node *pred = wherePredicate(*p)) {
      std::vector<const Node *> cs, preds;
      constraintsOf(*pred, cs, &preds);
      if (!preds.empty()) {
        notParametric(generic, cat("a 'where' predicate that is not a concept "
                                   "constrains '",
                                   p->text, "'"));
        return;
      }
    }
  for (const sema::FuncSig &r : promisedSigs_)
    if (!r.result) {
      notParametric(generic,
                    cat("the requirement '", r.name, "' has no result type"));
      return;
    }
  std::vector<std::string> made = {key};
  // An instance the body made at concrete types, `first<u32>` for a call
  // `first ys` with `ys : [u32]`, is not part of the proof: it is the
  // instance every caller at those types needs, under the same name. Made
  // here as a stand-in, it would shadow that instance and never be code
  // (#815). It is made later as an ordinary instance instead.
  std::vector<std::string> atConcrete;
  // The ordinary instances made below, at concrete types with parameters
  // that name a stand-in, belong to the proof as its callees. A dropped
  // proof takes them with it: the generic is then made at each instance,
  // which makes its own, and a kept one would call what the drop erased
  // or what was never made (#1292).
  std::vector<std::string> ordinary;
  struct Settle {
    Gen &gen;
    const std::vector<std::string> &at, &ordinary;
    std::set<std::string> &kept;
    std::vector<std::string> &concrete;
    bool proved = false;
    ~Settle() {
      if (proved) {
        for (const std::string &k : at) {
          kept.insert(k);
          concrete.push_back(k);
        }
        return;
      }
      for (const std::string &k : ordinary) {
        kept.erase(k);
        if (auto f = gen.module_.lookupSymbol<mlir::func::FuncOp>(k))
          f.erase();
      }
    }
  } settle{*this, atConcrete, ordinary, kept, concrete};
  // The instances the body made at the stand-ins are part of its proof;
  // the laws and contracts queued for the stand-ins are not proved, they
  // are what the proof assumes.
  size_t next = pending;
  auto makePending = [&]() -> bool {
    for (; next < pendingInstances_.size(); ++next) {
      std::string k = pendingInstances_[next];
      auto it = sigs_.find(k);
      if (it == sigs_.end())
        continue;
      // A concept's law or requirement contract at the stand-ins, such as
      // `Ord<t>.irreflexive`, is assumed, not proved; a generic lemma's
      // instance at them is part of the proof.
      if (hasFlag(*it->second.item, "lemma") &&
          promised_.count(llvm::StringRef(k).split('.').first.str()))
        continue;
      if (module_.lookupSymbol<mlir::func::FuncOp>(k))
        continue;
      if (isConcreteInstance(it->second)) {
        atConcrete.push_back(k);
        continue;
      }
      // An instance at concrete type arguments whose parameters still name
      // a stand-in, such as a higher-order copy at a function parameter's,
      // is an ordinary instance too: made outside the proof and kept, it is
      // discharged by its generic's proof like any other (#770).
      if (!it->second.typeArgs.empty() &&
          llvm::none_of(it->second.typeArgs, [&](const auto &a) {
            return mentionsStandIn(a.second);
          })) {
        size_t errors = diags_.count();
        bool saved = std::exchange(checking_, false);
        genFunction(k);
        checking_ = saved;
        ordinary.push_back(k);
        if (diags_.count() != errors) {
          dropProof(generic, made, errors);
          return false;
        }
        // Nothing that runs passes it a stand-in, and it calls the
        // stand-in's `apply`, which has no code: codegen erases it with
        // the proofs that call it (#1694).
        if (llvm::any_of(it->second.params, [&](const sema::Param &p) {
              return mentionsStandIn(p.type);
            }))
          if (auto f = module_.lookupSymbol<mlir::func::FuncOp>(k))
            f->setAttr("pia.at_stand_ins", b_.getUnitAttr());
        kept.insert(k);
        continue;
      }
      size_t errors = diags_.count();
      genFunction(k);
      made.push_back(k);
      if (diags_.count() != errors) {
        dropProof(generic, made, errors);
        return false;
      }
      // A callee made at the stand-ins that is itself proved only at each
      // instance, as one that takes `size_of` a type parameter is, has no
      // body that holds over sorts: the stand-in copy has a made-up size
      // (#1292). The caller is proved at each instance too.
      if (!perInstance_.empty()) {
        std::string why = cat("it calls '", k, "', and ", perInstance_);
        for (size_t i = 1; i < made.size(); ++i)
          if (auto g = module_.lookupSymbol<mlir::func::FuncOp>(made[i]))
            g.erase();
        notParametric(generic, why);
        return false;
      }
      // Another generic at the stand-ins is that generic's own proof over
      // sorts with the sorts renamed: the verifier takes it as proved by
      // that proof when there is one, and does not prove its body again
      // in each generic that calls it, nor in every importer when the
      // generic is imported (#714).
      if (auto f = module_.lookupSymbol<mlir::func::FuncOp>(k))
        if (!f->hasAttr("pia.proved_by"))
          f->setAttr("pia.stand_in_of",
                     b_.getStringAttr(llvm::StringRef(k).split('<').first));
    }
    return true;
  };
  if (!makePending())
    return;
  // Each requirement: an uninterpreted function of the concept's theory,
  // `Ord<t>.less`, and its contract as that theory's axiom.
  std::vector<std::string> &decls = made;
  for (const sema::FuncSig &r : promisedSigs_) {
    // The concept at the stand-ins, `Pia.Core.Order.Ord<t>`: the name
    // up to its requirement.
    std::string theory = llvm::StringRef(r.name).rsplit('.').first.str();
    // A requirement that writes a parameter, such as Freeing's `take (m
    // : inout mutable a)`, or returns a record, such as its lease, is not
    // a function of the theory: the proof calls it as it calls an
    // imported function, on its contract, which the use check proves of
    // every function that meets it (#770).
    if (effectful(r)) {
      if (module_.lookupSymbol<mlir::func::FuncOp>(r.name))
        continue;
      size_t errors = diags_.count();
      if (!queueRequirementImport(r, requirementScope(theory, bound))) {
        made.push_back(r.name);
        dropProof(generic, made, errors);
        return;
      }
      genFunction(r.name);
      made.push_back(r.name);
      if (diags_.count() != errors) {
        dropProof(generic, made, errors);
        return;
      }
      auto f = module_.lookupSymbol<mlir::func::FuncOp>(r.name);
      if (!f) {
        dropProof(generic, made, errors);
        return;
      }
      f->setAttr("pia.requirement", b_.getUnitAttr());
      continue;
    }
    if (!module_.lookupSymbol<mlir::func::FuncOp>(r.name)) {
      llvm::SmallVector<Type> ins;
      for (const sema::Param &p : r.params)
        ins.push_back(p.type);
      llvm::SmallVector<Type> outs;
      if (!isUnit(r.result))
        outs.push_back(r.result);
      b_.setInsertionPointToEnd(module_.getBody());
      auto f = create<mlir::func::FuncOp>(loc(*r.item), r.name,
                                          b_.getFunctionType(ins, outs));
      f.setPrivate();
      f->setAttr(PiaDialect::getSpecAttrName(), b_.getUnitAttr());
      f->setAttr(PiaDialect::getAbstractAttrName(), b_.getUnitAttr());
      f->setAttr("pia.theory", b_.getStringAttr(theory));
      f->setAttr("pia.generic_proof", b_.getStringAttr(generic.name));
      decls.push_back(r.name);
    } else if (!llvm::is_contained(decls, r.name)) {
      // Another generic's proof declared it: shared, and kept by it.
    }
    std::string axiom = cat(r.name, ".contract");
    // A requirement with only a precondition has no fact to assume: its
    // precondition is a goal at each call.
    bool ensures = false;
    for (const syntax::NodePtr &c : r.item->kids[2]->kids)
      ensures |= c->kind == NodeKind::Ensures;
    if (!ensures || sigs_.count(axiom))
      continue;
    size_t errors = diags_.count();
    std::map<std::string, Type> scope = requirementScope(theory, bound);
    if (!queueRequirementAxiom(r, axiom, scope)) {
      made.push_back(axiom);
      dropProof(generic, made, errors);
      return;
    }
    genFunction(axiom);
    made.push_back(axiom);
    if (diags_.count() != errors) {
      dropProof(generic, made, errors);
      return;
    }
  }
  // Each law of each concept the constraints promise, as an axiom of the
  // concept's theory (ADR 0043, step 3): the use check proves every law
  // at every type that meets the concept.
  for (auto &[key, ca] : promisedArgs_) {
    auto c = concepts_.find(ca.first);
    if (c == concepts_.end())
      continue;
    const Node &item = *c->second;
    std::map<std::string, Type> scope;
    size_t i = 0;
    for (const syntax::NodePtr &p : item.kids[0]->kids)
      if (sema::isTypeParam(*p) && i < ca.second.size())
        scope[p->text] = ca.second[i++];
    for (const syntax::NodePtr &r : item.kids[3]->kids) {
      if (r->kind != NodeKind::SigLemma)
        continue;
      std::string axiom = cat(key, ".", r->text, ".law");
      if (sigs_.count(axiom) || module_.lookupSymbol<mlir::func::FuncOp>(axiom))
        continue;
      size_t errors = diags_.count();
      if (!queueLawAxiom(axiom, *r, scope)) {
        made.push_back(axiom);
        dropProof(generic, made, errors);
        return;
      }
      genFunction(axiom);
      if (diags_.count() != errors) {
        made.push_back(axiom);
        dropProof(generic, made, errors);
        return;
      }
      // A law the solver could not instantiate is left out: the proof
      // then assumes less, which is sound.
      if (auto f = module_.lookupSymbol<mlir::func::FuncOp>(axiom)) {
        verify::AxiomTriggers t = verify::axiomTriggers(module_, f);
        if (t.triggers.empty()) {
          f.erase();
          continue;
        }
      }
      made.push_back(axiom);
    }
  }
  // What the laws and contracts call, such as a generic `helper x` that a
  // requirement ensures, is part of the proof too.
  if (!makePending())
    return;
  // Nothing below adds a function or takes one away until the proof is
  // dropped, so one table answers every lookup: each lookupSymbol on the
  // module walks all of its functions (#1803).
  std::optional<mlir::SymbolTable> symbols(std::in_place, module_);
  for (const std::string &m : made) {
    auto f = symbols->lookup<mlir::func::FuncOp>(m);
    if (!f)
      return;
    if (f.isExternal())
      continue;
    unmarkStandInSlots(f);
    std::string why = notAbstract(f);
    if (why.empty())
      why = unboundedCost(f, *symbols);
    if (!why.empty()) {
      symbols.reset();
      for (const std::string &k : made)
        if (k != key)
          if (auto g = module_.lookupSymbol<mlir::func::FuncOp>(k))
            g.erase();
      notParametric(generic, why);
      return;
    }
  }
  // An imported generic was proved over sorts by its own module, which a
  // build of it requires (ADR 0039: an exported generic is checked once,
  // in its module). Its proof is kept here only so that instances can be
  // matched against it; it is not proved again.
  bool imported = llvm::StringRef(generic.item->flags).contains("from:");
  // The theories a proof may use: the concepts its constraints promise.
  llvm::SmallVector<mlir::Attribute> concepts;
  for (auto &[key, ca] : promisedArgs_)
    concepts.push_back(b_.getStringAttr(key));
  for (const std::string &m : made) {
    auto f = symbols->lookup<mlir::func::FuncOp>(m);
    if (!f->hasAttr("pia.generic_proof"))
      f->setAttr("pia.generic_proof", b_.getStringAttr(generic.name));
    // A proof over an unknown size may fail where every instance holds,
    // as a cast of 64 bytes to `[t]` does at sizes that divide 64: the
    // verifier then proves the instances of a generic no interface
    // exports, as it did before sizes were unknowns (#1513).
    if (sized_ && !f.isExternal())
      f->setAttr("pia.sized", b_.getUnitAttr());
    if (imported && !f.isExternal() &&
        !f->hasAttr(PiaDialect::getAxiomAttrName()))
      f->setAttr("pia.generic_imported", b_.getUnitAttr());
    // An axiom belongs to its concept's theory, named in full.
    if (f->hasAttr(PiaDialect::getAxiomAttrName()) &&
        !f->hasAttr("pia.theory_over_types")) {
      llvm::StringRef n = f.getSymName();
      // `Pia.Core.Order.Ord<t>.less.contract`, `...Ord<t>.irreflexive.law`.
      llvm::StringRef theory = n.rsplit('.').first.rsplit('.').first;
      f->setAttr("pia.theory", b_.getStringAttr(theory));
    } else if (!f.isExternal()) {
      f->setAttr("pia.concepts", b_.getArrayAttr(concepts));
    }
    kept.insert(m);
  }
  settle.proved = true;
}

// Whether `sig`, made for the body of a generic, says nothing of the
// generic's type parameters, so that each of its instances calls this same
// function: what a function reference calls, a lambda, or a higher-order
// function or a wrapper given only such functions (#1937).
bool Gen::isPlainCode(const sema::FuncSig &sig) {
  // A lambda's copy for a proof over stand-ins, or what is made of one.
  auto over = [&](Type t) {
    auto r = mlir::dyn_cast_or_null<RecordType>(t);
    return mentionsStandIn(t) || (r && r.getName().contains("#over"));
  };
  if (sig.isGeneric() || llvm::StringRef(sig.name).contains("#over") ||
      over(sig.result) ||
      llvm::any_of(sig.params,
                   [&](const sema::Param &p) { return over(p.type); }) ||
      llvm::any_of(promisedSigs_,
                   [&](const sema::FuncSig &r) { return r.name == sig.name; }))
    return false;
  if (!sig.typeArgs.empty())
    return isConcreteInstance(sig);
  auto given = givenFunctions_.find(sig.name);
  return given == givenFunctions_.end() ||
         llvm::all_of(given->second, [&](const std::string &name) {
           auto it = sigs_.find(name);
           return it != sigs_.end() && isPlainCode(it->second);
         });
}

// Whether no type argument or parameter type of the instance `sig` is,
// or is built from, a stand-in. A type whose parts are not looked into counts
// as not concrete, which keeps the instance in the proof.
bool Gen::isConcreteInstance(const sema::FuncSig &sig) {
  if (sig.typeArgs.empty())
    return isPlainCode(sig);
  std::function<bool(Type)> concrete = [&](Type t) -> bool {
    if (!t)
      return false;
    if (standIns_.contains(t) || valueStandIns_.contains(t))
      return false;
    if (auto a = mlir::dyn_cast<ArrayType>(t))
      return concrete(a.getElementType());
    if (auto sl = mlir::dyn_cast<SliceType>(t))
      return concrete(sl.getElementType());
    // A record with no fields may be a stand-in's own, or one a
    // metaprogram made of it.
    if (auto r = mlir::dyn_cast<RecordType>(t))
      return !r.getFieldTypes().empty() &&
             llvm::all_of(r.getFieldTypes(), concrete);
    return mlir::isa<IntType, UnboundedIntType, RealType, mlir::IntegerType,
                     mlir::FloatType>(t);
  };
  for (auto &[n, t] : sig.typeArgs)
    if (!concrete(t))
      return false;
  // A function parameter's type in a higher-order specialisation, such
  // as `find_from#p#type`, stands for the caller's argument (ADR 0044).
  for (const sema::Param &p : sig.params)
    if (p.type && !concrete(p.type))
      return false;
  return true;
}

// Gives up the generic proof of `generic`: erases what it made but its
// definition body, which the caller erases, and drops the errors after
// the first `errors`, which only meant the proof cannot be made.
void Gen::dropProof(const sema::FuncSig &generic,
                    const std::vector<std::string> &made, size_t errors) {
  std::string why = "it cannot be generated over its type parameters";
  if (diags_.count() > errors)
    why += cat(": ", diags_.errors()[errors].message);
  diags_.truncate(errors);
  for (size_t i = 1; i < made.size(); ++i)
    if (auto g = module_.lookupSymbol<mlir::func::FuncOp>(made[i]))
      g.erase();
  notParametric(generic, why);
}

// The law `r` of a concept, `let lemma name (params) requires ...
// ensures ...`, as the axiom `name` at the stand-ins `scope`.
bool Gen::queueLawAxiom(const std::string &name, const Node &r,
                        const std::map<std::string, Type> &scope) {
  syntax::SourceLoc at = r.loc;
  auto item = syntax::makeNode(NodeKind::LetItem, at, name);
  item->flags = "axiom theory";
  item->add(syntax::clone(*r.kids[0]));
  Node *ret = item->add(syntax::makeNode(NodeKind::RetAnnot, at));
  Node *annot = ret->add(syntax::makeNode(NodeKind::Annot, at));
  annot->add(syntax::makeNode(NodeKind::Modifiers, at));
  annot->add(syntax::makeNode(NodeKind::TypeName, at, "unit"));
  annot->add(syntax::makeNode(NodeKind::None, at));
  Node *attrs = ret->add(syntax::makeNode(NodeKind::Attrs, at));
  // A law whose hypotheses chain calls, such as transitivity's `less a b`
  // and `less b c`, is triggered by all of them together: one pattern of
  // the calls its `requires` makes (ADR 0036, "Triggers").
  std::vector<const Node *> calls;
  auto collect = [&](const Node &root) {
    syntax::preorder(root, [&](const Node &n) {
      if (n.kind == NodeKind::Apply && !n.kids.empty() &&
          n.kids[0]->kind == NodeKind::Name &&
          promisedFns_.contains(
              std::string(sema::behindWrapper(n.kids[0]->text)))) {
        calls.push_back(&n);
        return false;
      }
      return true;
    });
  };
  for (const syntax::NodePtr &c : r.kids[1]->kids)
    if (c->kind == NodeKind::Requires)
      collect(*c);
  // A parameter the hypotheses never name, such as z in `requires
  // matches x w ensures same x z = matches z w`, leaves every pattern of
  // them short of a variable; the conclusion's calls join the pattern
  // then, or the law gets no trigger and is never a fact (#1324).
  std::set<std::string> named;
  for (const Node *c : calls)
    syntax::preorder(*c, [&](const Node &n) {
      if (n.kind == NodeKind::Name)
        named.insert(n.text);
      return true;
    });
  bool uncovered = false;
  for (const syntax::NodePtr &p : r.kids[0]->kids)
    if (!sema::isTypeParam(*p) && !p->text.empty() && !named.count(p->text))
      uncovered = true;
  if (!calls.empty() && uncovered)
    for (const syntax::NodePtr &c : r.kids[1]->kids)
      if (c->kind == NodeKind::Ensures)
        collect(*c);
  if (calls.size() > 1) {
    Node *trig =
        attrs->add(syntax::makeNode(NodeKind::Attribute, at, "trigger"));
    for (const Node *c : calls)
      trig->add(syntax::clone(*c));
  }
  item->add(syntax::clone(*r.kids[1]));
  item->add(syntax::makeNode(NodeKind::Unit, at));
  sema::FuncSig sig;
  sig.name = name;
  sig.item = item.get();
  sig.typeArgs = scope;
  for (auto &[n, t] : scope)
    sig.typeParams.push_back(n);
  synthesized_.push_back(std::move(item));
  if (!sema::resolveSignature(sig, types_, diags_))
    return false;
  sigs_.emplace(name, std::move(sig));
  return true;
}

// The axiom `name` about the requirement `r` at the stand-ins `scope`:
// `forall params. requires ==> ensures`, with `result` as the call.
// The types a requirement of `theory` may name: the generic's stand-ins
// `bound`, and the concept's own parameters, `t` in `Ord (t : type)`,
// which an imported concept's syntax still spells, bound to the
// concept's arguments (#714).
std::map<std::string, Type>
Gen::requirementScope(const std::string &theory,
                      const std::map<std::string, Type> &bound) {
  std::map<std::string, Type> scope = bound;
  if (auto pa = promisedArgs_.find(theory); pa != promisedArgs_.end())
    if (auto c = concepts_.find(pa->second.first); c != concepts_.end()) {
      size_t i = 0;
      for (const syntax::NodePtr &p : c->second->kids[0]->kids)
        if (sema::isTypeParam(*p) && i < pa->second.second.size())
          scope[p->text] = pa->second.second[i++];
    }
  return scope;
}

// Whether the requirement `r` writes a parameter or returns a record
// other than a stand-in: then it is no uninterpreted function. Nor is one
// that may tell of a secret, which each call of it has to answer for, or that
// says which states it changes (ADR 0144, section 2).
bool Gen::effectful(const sema::FuncSig &r) {
  if (shownByCall(*r.item) || sema::speaksOfStates(*r.item))
    return true;
  if (mlir::isa<RecordType>(r.result) && !standIns_.contains(r.result))
    return true;
  for (const sema::Param &p : r.params)
    if (sema::hasModifier(p.modifiers, "out") ||
        sema::hasModifier(p.modifiers, "inout"))
      return true;
  return false;
}

// The requirement `r` as a function the proof calls on its contract,
// like an imported one (genImport): `r`'s parameters, modifiers and all,
// its result, and its `requires` and `ensures`, at the stand-ins `scope`.
bool Gen::queueRequirementImport(const sema::FuncSig &r,
                                 const std::map<std::string, Type> &scope) {
  const Node &req = *r.item;
  syntax::SourceLoc at = req.loc;
  auto item = syntax::makeNode(NodeKind::LetItem, at, r.name);
  item->flags = "import";
  Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
  // The states it takes (sema::rewriteState).
  params->flags = req.kids[0]->flags;
  const Node *cur = req.kids[0]->kids[1].get();
  for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get()) {
    const Node &d = *cur->kids[0];
    if (d.text.empty())
      return false;
    Node *p = params->add(syntax::makeNode(NodeKind::Param, at, d.text));
    Node *annot = p->add(syntax::makeNode(NodeKind::Annot, at));
    annot->add(syntax::clone(*d.kids[0]));
    annot->add(syntax::clone(*d.kids[1]));
    annot->add(syntax::makeNode(NodeKind::None, at));
  }
  Node *ret = item->add(syntax::makeNode(NodeKind::RetAnnot, at));
  Node *annot = ret->add(syntax::makeNode(NodeKind::Annot, at));
  annot->add(syntax::makeNode(NodeKind::Modifiers, at));
  annot->add(syntax::clone(*cur));
  annot->add(syntax::makeNode(NodeKind::None, at));
  Node *attrs = ret->add(syntax::makeNode(NodeKind::Attrs, at));
  if (const Node *mark = sema::changesMark(req))
    attrs->add(syntax::clone(*mark));
  item->add(syntax::clone(*req.kids[2]));
  item->add(syntax::makeNode(NodeKind::Unit, at));
  sema::FuncSig sig;
  sig.name = r.name;
  sig.item = item.get();
  sig.typeArgs = scope;
  for (auto &[n, t] : scope)
    sig.typeParams.push_back(n);
  synthesized_.push_back(std::move(item));
  if (!sema::resolveSignature(sig, types_, diags_))
    return false;
  sigs_.insert_or_assign(r.name, std::move(sig));
  return true;
}

bool Gen::queueRequirementAxiom(const sema::FuncSig &r, const std::string &name,
                                const std::map<std::string, Type> &scope) {
  const Node &req = *r.item;
  syntax::SourceLoc at = req.loc;
  auto item = syntax::makeNode(NodeKind::LetItem, at, name);
  item->flags = "axiom theory";
  Node *params = item->add(syntax::makeNode(NodeKind::Params, at));
  auto call = syntax::makeNode(NodeKind::Apply, at);
  call->flags = kAppliesObject;
  call->add(syntax::makeNode(NodeKind::Name, at, req.text));
  const Node *cur = req.kids[0]->kids[1].get();
  std::vector<std::string> names;
  for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get()) {
    const Node &d = *cur->kids[0];
    if (d.text.empty())
      return false;
    names.push_back(d.text);
    Node *p = params->add(syntax::makeNode(NodeKind::Param, at, d.text));
    Node *annot = p->add(syntax::makeNode(NodeKind::Annot, at));
    annot->add(syntax::makeNode(NodeKind::Modifiers, at));
    annot->add(syntax::clone(*d.kids[1]));
    annot->add(syntax::makeNode(NodeKind::None, at));
    call->add(syntax::makeNode(NodeKind::Name, at, d.text));
  }
  Node *ret = item->add(syntax::makeNode(NodeKind::RetAnnot, at));
  Node *annot = ret->add(syntax::makeNode(NodeKind::Annot, at));
  annot->add(syntax::makeNode(NodeKind::Modifiers, at));
  annot->add(syntax::makeNode(NodeKind::TypeName, at, "unit"));
  annot->add(syntax::makeNode(NodeKind::None, at));
  ret->add(syntax::makeNode(NodeKind::Attrs, at));
  auto contracts = syntax::makeNode(NodeKind::Contracts, at);
  for (const syntax::NodePtr &c : req.kids[2]->kids) {
    // A cost bound is no fact about the result: calls read it from the
    // requirement itself, so the axiom leaves it out.
    if (c->kind == NodeKind::Costs || c->kind == NodeKind::Tells)
      continue;
    NodePtr copy = syntax::clone(*c);
    renameNames(*copy, {}, c->kind == NodeKind::Ensures ? call.get() : nullptr);
    contracts->add(std::move(copy));
  }
  item->add(std::move(contracts));
  item->add(syntax::makeNode(NodeKind::Unit, at));
  sema::FuncSig sig;
  sig.name = name;
  sig.item = item.get();
  sig.typeArgs = scope;
  for (auto &[n, t] : scope)
    sig.typeParams.push_back(n);
  synthesized_.push_back(std::move(item));
  if (!sema::resolveSignature(sig, types_, diags_))
    return false;
  sigs_.emplace(name, std::move(sig));
  return true;
}

// Records what the constraints of `generic` promise when its type
// parameters are the stand-in types `bound`. False when a type in them
// cannot be formed.
bool Gen::promiseConstraints(const sema::FuncSig &generic,
                             const std::map<std::string, Type> &bound) {
  for (const syntax::NodePtr &p : generic.item->kids[0]->kids) {
    const Node *pred = wherePredicate(*p);
    if (!pred)
      continue;
    std::vector<const Node *> cs, preds;
    constraintsOf(*pred, cs, &preds);
    archetypes_[bound.at(p->text)].constraints = cs;
    archetypes_[bound.at(p->text)].predicates = preds;
    for (const Node *c : cs) {
      std::vector<Type> args;
      if (!constraintArgs(*c, bound, args))
        return false;
      promise(c->kids[0]->text, args);
    }
  }
  return true;
}

// The types a constraint `C t u8` names, with `bound` for the type
// parameters. False when one cannot be formed.
bool Gen::constraintArgs(const Node &c,
                         const std::map<std::string, Type> &bound,
                         std::vector<Type> &args) {
  for (size_t i = 1; i < c.kids.size(); ++i) {
    Type ty = conceptArgType(*c.kids[i], bound);
    if (!ty)
      return false;
    args.push_back(ty);
  }
  return true;
}

// A concept's argument as written in a `where`, which is an expression
// there, as type syntax: a name, `C a b` as a generic type's
// application, or `(a, b)` as the tuple type it spells (ADR 0112).
// Null when it is none of these.
syntax::NodePtr Gen::conceptArgNode(const Node &a) {
  if (a.kind == NodeKind::TypeName || a.kind == NodeKind::TypeApp)
    return syntax::clone(a);
  // An imported name, `Pia.Mem.Pool.lease`, parses as fields of a name.
  if (std::string name = dottedName(a); !name.empty())
    return syntax::makeNode(NodeKind::TypeName, a.loc, name);
  if (a.kind == NodeKind::RecordLit && a.flags == "tuple") {
    syntax::NodePtr app = syntax::makeNode(NodeKind::TypeApp, a.loc);
    app->add(syntax::makeNode(NodeKind::TypeName, a.loc,
                              cat("__pia_tuple", a.kids.size())));
    for (const syntax::NodePtr &f : a.kids) {
      if (f->kind != NodeKind::FieldInit || f->kids.size() != 1)
        return nullptr;
      syntax::NodePtr e = conceptArgNode(*f->kids[0]);
      if (!e)
        return nullptr;
      app->add(std::move(e));
    }
    return app;
  }
  if (a.kind == NodeKind::Apply && !a.kids.empty() &&
      !dottedName(*a.kids[0]).empty()) {
    syntax::NodePtr app = syntax::makeNode(NodeKind::TypeApp, a.loc);
    app->add(
        syntax::makeNode(NodeKind::TypeName, a.loc, dottedName(*a.kids[0])));
    for (size_t i = 1; i < a.kids.size(); ++i) {
      syntax::NodePtr e = conceptArgNode(*a.kids[i]);
      if (!e)
        return nullptr;
      app->add(std::move(e));
    }
    return app;
  }
  return nullptr;
}

// The type a concept's argument names, with `bound` for the type
// parameters; null when it names none.
Type Gen::conceptArgType(const Node &a,
                         const std::map<std::string, Type> &bound) {
  if (a.kind == NodeKind::Name) {
    if (auto b = bound.find(a.text); b != bound.end())
      return b->second;
    Node asType;
    asType.kind = NodeKind::TypeName;
    asType.text = a.text;
    asType.loc = a.loc;
    return types_.resolve(asType);
  }
  syntax::NodePtr t = conceptArgNode(a);
  if (!t)
    return Type();
  dropRegionArgs(*t, bound);
  return resolveUnder(*t, bound);
}

// Leaves out of a type application the arguments that name no type and
// no type parameter: its regions, as `r` in `Pia.Text.String.string r`.
// The region pass strips them from a module's own signatures, but an
// imported signature's `where` keeps them (#1517).
void Gen::dropRegionArgs(Node &t, const std::map<std::string, Type> &bound) {
  if (t.kind != NodeKind::TypeApp)
    return;
  std::vector<syntax::NodePtr> kept;
  for (size_t i = 0; i < t.kids.size(); ++i) {
    Node &k = *t.kids[i];
    if (i > 0 && k.kind == NodeKind::TypeName && !bound.count(k.text)) {
      size_t errors = diags_.count();
      bool type = static_cast<bool>(types_.resolve(k));
      diags_.truncate(errors);
      if (!type)
        continue;
    }
    dropRegionArgs(k, bound);
    kept.push_back(std::move(t.kids[i]));
  }
  // A type whose only arguments were regions is its name alone.
  if (kept.size() == 1) {
    syntax::NodePtr head = std::move(kept[0]);
    t = std::move(*head);
    return;
  }
  t.kids = std::move(kept);
}

// Stand-in types for the type parameters of `sig`.
std::map<std::string, Type> Gen::standIns(const sema::FuncSig &sig) {
  std::map<std::string, Type> bound;
  unsigned values = 0;
  for (const std::string &t : sig.typeParams) {
    // A value parameter, `k` in `simd f32 k`, stands for a value, one
    // per parameter, so `simd f32 k` is not an instance of `simd u8 k`.
    // 2^32 and up: no program spells such an extent, and a type that
    // lowers to it is still within MLIR's limits.
    if (llvm::is_contained(sig.valueParams, t)) {
      llvm::APInt v(kWidth, (uint64_t(1) << 32) + values++);
      bound[t] = IntType::get(&ctx_, v, v);
      valueStandIns_.insert(bound[t]);
      continue;
    }
    bound[t] = RecordType::get(&ctx_, t, {}, {});
    standIns_.insert(bound[t]);
  }
  return bound;
}

// Whether the parameter types of the generic `a` are an instance of
// those of `b`: `[u8]` of `[t]`, `pair t t` of `pair a b`. `mapB` binds
// b's type parameters to a's stand-ins.
bool Gen::instanceOf(const sema::FuncSig &a, const sema::FuncSig &b,
                     std::map<std::string, Type> &mapB) {
  sema::FuncSig ai = a;
  ai.typeArgs = standIns(a);
  ai.result = Type();
  if (!sema::resolveSignature(ai, types_, diags_))
    return false;
  std::vector<const Node *> vb = valueParamsOf(b);
  if (vb.size() != ai.params.size())
    return false;
  for (size_t i = 0; i < vb.size(); ++i)
    if (vb[i]->kids.empty() || vb[i]->kids[0]->kind != NodeKind::Annot ||
        !types_.unify(*vb[i]->kids[0], ai.params[i].type, b.typeParams, mapB))
      return false;
  // Deduction only binds b's type parameters; the types must also be
  // the same once they are bound.
  for (const std::string &t : b.typeParams)
    if (!mapB.count(t))
      return false;
  sema::FuncSig bi = b;
  bi.typeArgs = mapB;
  bi.result = Type();
  if (!sema::resolveSignature(bi, types_, diags_))
    return false;
  for (size_t i = 0; i < bi.params.size(); ++i)
    if (bi.params[i].type != ai.params[i].type)
      return false;
  return true;
}

// Whether the constraints of `a` entail those of `b`, with `mapB`
// binding b's type parameters to a's stand-ins: each concept b names is
// promised by a's constraints, through `include`, or else a's promised
// requirements have every one of its requirements, and it states no law
// or contract, which would need a proof.
bool Gen::entails(const sema::FuncSig &a, const sema::FuncSig &b,
                  const std::map<std::string, Type> &mapB) {
  // Those of a definition check this may be made in are put away: its
  // proof would otherwise take a's promises as its own (keepGenericProof).
  PromisesAside aside(*this);
  std::map<std::string, Type> boundA = standIns(a);
  for (auto &[t, ty] : boundA)
    archetypes_[ty] = {t, {}, {}};
  bool ok = promiseConstraints(a, boundA);
  for (const syntax::NodePtr &p : b.item->kids[0]->kids) {
    const Node *pred = wherePredicate(*p);
    if (!pred || !ok)
      continue;
    std::vector<const Node *> cs, preds;
    constraintsOf(*pred, cs, &preds);
    for (const Node *c : cs) {
      std::vector<Type> args;
      ok = ok && constraintArgs(*c, mapB, args) &&
           entailed(c->kids[0]->text, args, 0);
    }
    // A predicate is entailed when a states it too (ADR 0035).
    for (const Node *q : preds)
      ok = ok && !predicateUnmet(*q, mapB);
  }
  return ok;
}

bool Gen::entailed(const std::string &cname, const std::vector<Type> &args,
                   int depth) {
  std::string key = cat(cname, "<", spellTypes(args), ">");
  if (promised_.count(key))
    return true;
  auto c = concepts_.find(cname);
  if (c == concepts_.end() || depth > 16)
    return false;
  const Node &item = *c->second;
  std::map<std::string, Type> scope;
  size_t i = 0;
  for (const syntax::NodePtr &p : item.kids[0]->kids)
    if (sema::isTypeParam(*p) && i < args.size())
      scope[p->text] = args[i++];
  std::vector<std::map<std::string, Type>> saved =
      types_.replaceTypeScopes({scope});
  bool ok = true;
  for (const syntax::NodePtr &r : item.kids[3]->kids) {
    if (!ok)
      break;
    if (r->kind == NodeKind::SigLemma) {
      ok = false;
    } else if (r->kind == NodeKind::SigInclude) {
      std::vector<Type> inner;
      for (const syntax::NodePtr &a : r->kids)
        if (Type t = types_.resolve(*a))
          inner.push_back(t);
      types_.replaceTypeScopes(std::move(saved));
      ok =
          inner.size() == r->kids.size() && entailed(r->text, inner, depth + 1);
      saved = types_.replaceTypeScopes({scope});
    } else if (r->kind == NodeKind::SigVal) {
      if (!r->kids[2]->kids.empty()) {
        ok = false;
        continue;
      }
      std::vector<Type> ptypes;
      const Node *cur = r->kids[0]->kids[1].get();
      for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get())
        if (!ptypes.empty() || !takesNothing(*cur))
          ptypes.push_back(types_.resolve(*cur->kids[0]->kids[1]));
      Type result = types_.resolve(*cur);
      bool found = false;
      for (const sema::FuncSig *f : promisedFns_[r->text]) {
        bool same = f->params.size() == ptypes.size() && f->result == result;
        for (size_t k = 0; same && k < ptypes.size(); ++k)
          same = f->params[k].type == ptypes[k];
        found = found || same;
      }
      ok = found;
    }
  }
  types_.replaceTypeScopes(std::move(saved));
  return ok;
}

// 1 when the generic `a` is more specific than `b`, -1 when `b` is, and
// 0 when neither is: first by parameter patterns, then by constraints.
int Gen::moreSpecific(const sema::FuncSig &a, const sema::FuncSig &b) {
  std::string key = cat(a.name, "|", b.name);
  if (auto it = specificity_.find(key); it != specificity_.end())
    return it->second;
  std::map<std::string, Type> mapB, mapA;
  bool aInB = instanceOf(a, b, mapB), bInA = instanceOf(b, a, mapA);
  int result = 0;
  if (aInB && !bInA) {
    result = 1;
  } else if (bInA && !aInB) {
    result = -1;
  } else if (aInB && bInA) {
    bool ab = entails(a, b, mapB), ba = entails(b, a, mapA);
    result = ab && !ba ? 1 : ba && !ab ? -1 : 0;
  }
  specificity_[key] = result;
  specificity_[cat(b.name, "|", a.name)] = -result;
  return result;
}

// Two generic overloads with the same parameter patterns and constraints
// that entail each other could never be told apart: an error at the
// second.
void Gen::checkGenericOverloads() {
  for (auto &[name, symbols] : overloads_) {
    std::vector<const sema::FuncSig *> gs;
    for (const std::string &sym : symbols)
      if (const sema::FuncSig &f = sigs_.at(sym); f.isGeneric())
        gs.push_back(&f);
    std::sort(gs.begin(), gs.end(), [](auto *x, auto *y) {
      return std::make_pair(x->item->loc.line, x->item->loc.column) <
             std::make_pair(y->item->loc.line, y->item->loc.column);
    });
    for (size_t i = 0; i < gs.size(); ++i)
      for (size_t j = 0; j < i; ++j) {
        std::map<std::string, Type> m1, m2;
        if (instanceOf(*gs[i], *gs[j], m1) && instanceOf(*gs[j], *gs[i], m2) &&
            entails(*gs[i], *gs[j], m1) && entails(*gs[j], *gs[i], m2)) {
          diags_.error(gs[i]->item->loc,
                       cat("'", name,
                           "' already has a generic overload "
                           "with these parameter types and constraints that "
                           "say the same, at line ",
                           gs[j]->item->loc.line,
                           ", so no call could choose between them"));
          break;
        }
      }
  }
}

// The `requires` clauses of `sig`, with its parameters renamed by
// position, as text: two overloads' clauses compare equal when they say
// the same of the same arguments.
std::set<std::string> Gen::requiresOf(const sema::FuncSig &sig) {
  std::map<std::string, std::string> rename;
  for (size_t i = 0; i < sig.params.size(); ++i)
    rename[sig.params[i].name] = cat("#", i);
  std::set<std::string> out;
  for (const syntax::NodePtr &c : sig.item->kids[2]->kids) {
    if (c->kind != NodeKind::Requires)
      continue;
    NodePtr copy = syntax::clone(*c->kids[0]);
    renameNames(*copy, rename, nullptr);
    if (copy->kind == NodeKind::Name)
      if (auto it = rename.find(copy->text); it != rename.end())
        copy->text = it->second;
    std::ostringstream os;
    syntax::dump(os, *copy);
    out.insert(os.str());
  }
  return out;
}

// Overloads with the same parameter types must be ordered by their
// preconditions: each one's `requires` clauses include every clause of
// the next. That is a proof that each precondition implies the next,
// so the most specific proved at a call is well defined. They must also
// return the same type.
void Gen::checkPreconditionOverloads() {
  for (auto &[name, symbols] : overloads_) {
    // Grouped in the order the overloads are visited: mlir::Type has no
    // ordering, and pointer order would make the diagnostics' order vary.
    std::vector<
        std::pair<std::vector<Type>, std::vector<const sema::FuncSig *>>>
        byTypes;
    for (const std::string &sym : symbols) {
      const sema::FuncSig &f = sigs_.at(sym);
      if (f.isGeneric())
        continue;
      // Values are told apart by their types instead (Sema).
      if (f.item && f.item->kids[0]->kids.empty())
        continue;
      std::vector<Type> ts;
      ts.reserve(f.params.size());
      for (const sema::Param &p : f.params)
        ts.push_back(p.type);
      // A type boxed as two concepts has a `widen` for each, told apart by
      // the box the call's context expects (ADR 0046, #2312).
      if (f.item && hasFlag(*f.item, "box_widen"))
        ts.push_back(f.result);
      auto it = std::find_if(byTypes.begin(), byTypes.end(),
                             [&](const auto &e) { return e.first == ts; });
      if (it == byTypes.end()) {
        byTypes.emplace_back(ts, std::vector<const sema::FuncSig *>{});
        it = std::prev(byTypes.end());
      }
      it->second.push_back(&f);
    }
    for (auto &[ts, group] : byTypes) {
      if (group.size() < 2)
        continue;
      std::sort(group.begin(), group.end(), [](auto *x, auto *y) {
        return std::make_pair(x->item->loc.line, x->item->loc.column) <
               std::make_pair(y->item->loc.line, y->item->loc.column);
      });
      std::vector<std::pair<std::set<std::string>, const sema::FuncSig *>>
          ranked;
      bool ok = true;
      for (const sema::FuncSig *f : group) {
        std::set<std::string> req = requiresOf(*f);
        for (auto &[other, g] : ranked) {
          std::string at = cat(" at line ", g->item->loc.line);
          if (f->result != g->result) {
            diags_.error(f->item->loc,
                         cat("'", name,
                             "' has an overload with these "
                             "parameter types",
                             at, " that returns ", typeName(g->result),
                             "; overloads told apart by "
                             "their preconditions return the same type"));
            ok = false;
          } else if (req == other) {
            diags_.error(f->item->loc, cat("'", name,
                                           "' already has an overload with "
                                           "these parameter types and the same "
                                           "preconditions",
                                           at,
                                           ", so no call could "
                                           "choose between them"));
            ok = false;
          } else if (!std::includes(req.begin(), req.end(), other.begin(),
                                    other.end()) &&
                     !std::includes(other.begin(), other.end(), req.begin(),
                                    req.end()) &&
                     // A box's direct overloads, one per type, are not
                     // ordered among themselves: their preconditions,
                     // `holds_t`, exclude each other by the box's theory,
                     // so at most one is proved at a call.
                     !(hasFlag(*f->item, "box_direct") &&
                       hasFlag(*g->item, "box_direct"))) {
            diags_.error(f->item->loc,
                         cat("the preconditions of this overload of '", name,
                             "' and the one", at,
                             " are not ordered: the "
                             "'requires' of one must include each 'requires' "
                             "of the other"));
            ok = false;
          }
          if (!ok)
            break;
        }
        if (!ok)
          break;
        ranked.emplace_back(std::move(req), f);
      }
      if (!ok)
        continue;
      // Most specific first: the most clauses.
      std::stable_sort(ranked.begin(), ranked.end(), [](auto &x, auto &y) {
        return x.first.size() > y.first.size();
      });
      std::vector<std::string> order;
      order.reserve(ranked.size());
      for (auto &[req, f] : ranked)
        order.push_back(f->name);
      for (const std::string &sym : order)
        preconditionOrder_[sym] = order;
    }
  }
}

// Records that the constraints promise `cname` for `args`, with what it
// includes, and the requirement functions they promise.
void Gen::promise(const std::string &cname, const std::vector<Type> &args) {
  auto c = concepts_.find(cname);
  if (c == concepts_.end())
    return;
  std::string key = cat(cname, "<", spellTypes(args), ">");
  if (!promised_.insert(key).second)
    return;
  promisedArgs_[key] = {cname, args};
  const Node &item = *c->second;
  std::map<std::string, Type> scope;
  size_t i = 0;
  for (const syntax::NodePtr &p : item.kids[0]->kids)
    if (sema::isTypeParam(*p) && i < args.size())
      scope[p->text] = args[i++];
  std::vector<std::map<std::string, Type>> saved =
      types_.replaceTypeScopes({scope});
  for (const syntax::NodePtr &r : item.kids[3]->kids) {
    if (r->kind == NodeKind::SigInclude) {
      std::vector<Type> inner;
      for (const syntax::NodePtr &a : r->kids)
        if (Type t = types_.resolve(*a))
          inner.push_back(t);
      if (inner.size() == r->kids.size()) {
        types_.replaceTypeScopes(std::move(saved));
        promise(r->text, inner);
        saved = types_.replaceTypeScopes({scope});
      }
      continue;
    }
    if (r->kind != NodeKind::SigVal)
      continue;
    sema::FuncSig sig;
    sig.name = cat(key, ".", r->text);
    sig.item = r.get();
    bool ok = true;
    const Node *cur = r->kids[0]->kids[1].get();
    for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get()) {
      const Node &d = *cur->kids[0];
      if (sig.params.empty() && takesNothing(*cur))
        continue;
      sema::Param param;
      param.name = d.text.empty() ? "_" : d.text;
      param.modifiers = d.kids[0]->text;
      param.loc = d.loc;
      param.type = types_.resolve(*d.kids[1]);
      param.regions = regionsOfFlags(d.flags);
      const Node *lender = sema::findLender(d);
      param.inRegion = lender && lender->flags == "region";
      ok = ok && param.type;
      sig.params.push_back(std::move(param));
    }
    sig.result = types_.resolve(*cur);
    if (!ok || !sig.result)
      continue;
    // `borrowed(r)` of the concept's region r (ADR 0042, step 2).
    if (const Node *l = sema::findLender(*cur); l && l->flags == "region") {
      const Node &lent = *sema::findLentAnnot(*cur);
      sig.lentType = types_.resolveAnnot(lent);
      sig.lentModifiers = lent.kids[0]->text;
      sig.lentFromRegion = true;
      sig.resultRegions = {l->text};
    }
    // Two concepts may promise the same function.
    bool dup = false;
    for (const sema::FuncSig *other : promisedFns_[r->text]) {
      bool same = other->params.size() == sig.params.size() &&
                  other->result == sig.result;
      for (size_t k = 0; same && k < sig.params.size(); ++k)
        same = other->params[k].type == sig.params[k].type;
      dup = dup || same;
    }
    if (dup)
      continue;
    promisedSigs_.push_back(std::move(sig));
    promisedFns_[r->text].push_back(&promisedSigs_.back());
  }
  types_.replaceTypeScopes(std::move(saved));
}

// `Ord t`, as written, for each constraint of the type parameter `t`.
std::string Gen::constraintsText(Type archetype) {
  const Archetype &a = archetypes_.at(archetype);
  if (a.constraints.empty())
    return cat("'", a.name, "', which has no constraints");
  std::string out;
  for (size_t i = 0; i < a.constraints.size(); ++i) {
    const Node &c = *a.constraints[i];
    std::string one = c.kids[0]->text;
    for (size_t k = 1; k < c.kids.size(); ++k)
      one += cat(" ", c.kids[k]->text);
    out += (i ? " && " : "") + one;
  }
  return cat("'", out, "'");
}

// Why a generic body cannot call `name` with arguments of the type
// parameters' types `abstract`, with a concept that would promise it.
// Empty when no argument has such a type and no concept requires `name`.
std::string Gen::notPromised(const std::string &name,
                             const std::vector<Type> &abstract) {
  std::string suggestion;
  for (auto &[cname, item] : concepts_) {
    for (const syntax::NodePtr &r : item->kids[3]->kids)
      if (r->kind == NodeKind::SigVal && r->text == name) {
        suggestion = cname;
        break;
      }
    if (!suggestion.empty())
      break;
  }
  if (abstract.empty() && suggestion.empty())
    return "";
  std::string what = abstract.empty()
                         ? std::string("the constraints of this generic")
                         : constraintsText(abstract[0]);
  std::string out = cat("'", name, "' is not promised by ", what);
  if (!suggestion.empty()) {
    std::string t = abstract.empty() ? "t" : archetypes_.at(abstract[0]).name;
    out += cat("; constrain '", t,
               "' by a concept that requires it, such "
               "as '",
               suggestion, " ", t, "'");
  }
  return out;
}

// A theory's abstract function or axiom, which has nothing to prove: a
// theory over types' (#1404) is generic, but needs no definition check.
bool Gen::isTheoryFact(const Node &item) {
  return hasFlag(item, "theory") &&
         (hasFlag(item, "abstract") || hasFlag(item, "axiom"));
}

// Before the instance `key` of a fact of a theory over types is generated:
// goes over the fact once at stand-ins, as every other generic's definition
// check does, to find which of its `=` compare values of a type parameter
// (meansSame). The theory's model met it with those as one value.
void Gen::checkCompares(const std::string &key) {
  const sema::FuncSig &inst = sigs_.at(key);
  if (!inst.item || inst.typeArgs.empty() || !isTheoryFact(*inst.item))
    return;
  const std::string generic = genericNameOf(inst);
  if (sigs_.contains(generic) && comparesChecked_.insert(generic).second)
    checkDefinition(generic);
}

// The generic an instance `f<u32>` was made from, `f`; a function that
// is no instance is its own.
std::string Gen::genericNameOf(const sema::FuncSig &sig) {
  if (sig.typeArgs.empty())
    return sig.name;
  return sig.name.substr(0, sig.name.find('<'));
}

// The item `sig` was made from: an instance's generic, or the generic a
// definition check proves (`definition of f`).
std::string Gen::itemNameOf(const sema::FuncSig &sig) {
  std::string name = genericNameOf(sig);
  llvm::StringRef rest(name);
  rest.consume_front("definition of ");
  return rest.str();
}

// The instance of a generic function for `bound`, made and queued on
// first use. Null after an error.
sema::FuncSig *Gen::genericInstance(const sema::FuncSig &generic,
                                    std::map<std::string, Type> bound,
                                    const Choice &choice) {
  const std::vector<std::string> &params = generic.typeParams;
  std::string key = cat(generic.name, "<");
  for (size_t i = 0; i < params.size(); ++i) {
    // A value parameter's argument, int{8..8}, is spelled 8.
    auto single = mlir::dyn_cast_or_null<IntType>(bound[params[i]]);
    bool value = single && single.getLo() == single.getHi() &&
                 llvm::is_contained(generic.valueParams, params[i]);
    key +=
        (i ? ", " : "") +
        (sema::isLiteralParam(params[i]) ? literalKey(textOf(bound[params[i]]))
         : value ? llvm::toString(single.getLo().sextOrTrunc(kWidth), 10, true)
                 : typeName(bound[params[i]]));
  }
  // An instance made through adapters is its own instance.
  for (auto &[concept_key, adapter] : choice.adapterFor)
    key +=
        cat(", ", concept_key.substr(0, concept_key.find('<')), " = ", adapter);
  key += ">";
  auto it = sigs_.find(key);
  if (it == sigs_.end()) {
    sema::FuncSig inst = generic;
    inst.name = key;
    inst.typeArgs = bound;
    inst.result = Type();
    inst.adapted = choice.adapted;
    inst.adapterFor = choice.adapterFor;
    if (!sema::resolveSignature(inst, types_, diags_))
      return nullptr;
    // A generic lambda's instance infers what it returns.
    // So does a function that is generic only over its literals.
    if (!inst.result && !retAnnotOf(generic) &&
        llvm::all_of(params, sema::isLiteralParam)) {
      inst.result = tryBody(inst, *generic.item, /*asParams=*/true,
                            /*report=*/true)
                        .first;
      if (!inst.result)
        return nullptr;
    }
    if (!inst.result && !retAnnotOf(generic) &&
        llvm::StringRef(generic.name).starts_with("lambda@") &&
        !inferResult(inst, *generic.item))
      return nullptr;
    // So does one whose result is `: borrowed(m) view`.
    if (!inst.result && inst.viewResult &&
        (!inferResult(inst, *generic.item) ||
         !settleViewResult(inst, *generic.item)))
      return nullptr;
    if (!inst.result && !retAnnotOf(generic)) {
      fail(*generic.item, cat("a generic function needs its return type for "
                              "now, as in 'let ",
                              generic.name,
                              " ... : T = "
                              "...'"));
      return nullptr;
    }
    it = sigs_.emplace(key, std::move(inst)).first;
    pendingInstances_.push_back(key);
    // A member of a theory over types (#1404) brings its theory's axioms
    // at the same arguments, so the verifier has them wherever the
    // member is used, at an instance or at a generic's stand-ins.
    if (auto g = theoryInfo_.genericMemberOf.find(generic.name);
        g != theoryInfo_.genericMemberOf.end())
      if (auto a = theoryInfo_.genericAxioms.find(g->second);
          a != theoryInfo_.genericAxioms.end())
        for (const std::string &axiom : a->second)
          if (auto s = sigs_.find(axiom); s != sigs_.end())
            if (!genericInstance(s->second, bound))
              return nullptr;
    it = sigs_.find(key);
  }
  return &it->second;
}

// Binds the type arguments `f<u8, t = u16>` gives. False after an error.
bool Gen::bindTypeArgs(const sema::FuncSig &generic, const Node *targs,
                       std::map<std::string, Type> &bound,
                       std::map<std::string, std::string> *named) {
  const std::vector<std::string> &params = generic.typeParams;
  if (targs) {
    size_t next = 0;
    for (size_t i = 1; i < targs->kids.size(); ++i) {
      const Node &t = *targs->kids[i];
      std::string name;
      const Node *typeNode = &t;
      if (t.kind == NodeKind::NamedArg) {
        name = t.text;
        typeNode = t.kids[0].get();
        // `f<Eq = bitwise_eq>` names the adapter for a constraint.
        if (named && concepts_.count(name) &&
            typeNode->kind == NodeKind::Name) {
          (*named)[name] = typeNode->text;
          continue;
        }
        if (!llvm::is_contained(params, name)) {
          fail(t,
               cat("'", generic.name, "' has no type parameter '", name, "'"));
          return false;
        }
      } else {
        if (next >= params.size()) {
          fail(t, cat("'", generic.name, "' takes ",
                      plural(params.size(), "type argument"), ", given more"));
          return false;
        }
        name = params[next++];
      }
      // `t = u8` parses its value as an expression: a bare name is a
      // type name there.
      Node asType;
      if (typeNode->kind == NodeKind::Name) {
        asType.kind = NodeKind::TypeName;
        asType.text = typeNode->text;
        asType.loc = typeNode->loc;
        typeNode = &asType;
      }
      Type ty = types_.resolve(*typeNode);
      if (!ty)
        return false;
      if (!bound.emplace(name, ty).second) {
        fail(t, cat("the type parameter '", name, "' is given twice"));
        return false;
      }
    }
  }
  return true;
}

// Whether a written type mentions a type parameter that is not bound.
bool Gen::mentionsUnbound(const Node &type,
                          const std::vector<std::string> &params,
                          const std::map<std::string, Type> &bound) {
  if (type.kind == NodeKind::TypeName && llvm::is_contained(params, type.text))
    return !bound.count(type.text);
  for (const syntax::NodePtr &k : type.kids)
    if (k && mentionsUnbound(*k, params, bound))
      return true;
  return false;
}

// Why an argument's type does not match its parameter's written type.
std::string Gen::clashMessage(const Node &annot, Type actual,
                              const std::map<std::string, Type> &bound) {
  std::map<std::string, Type> alone;
  std::vector<std::string> names;
  names.reserve(bound.size());
  for (auto &[name, t] : bound)
    names.push_back(name);
  if (types_.unify(annot, actual, names, alone))
    for (auto &[name, t] : alone)
      if (bound.count(name) && bound.at(name) != t)
        return cat("'", name, "' is already ", typeName(bound.at(name)),
                   ", but this makes it ", typeName(t));
  return "it does not match its parameter's type";
}

} // namespace pia::irgen
