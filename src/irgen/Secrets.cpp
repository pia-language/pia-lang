// Gen's methods for `@secret` records (ADR 0104).
//
// Code of other modules may not read a secret's fields, which is a rule about
// types (mayRead). In its own module's code a field that was read has a plain
// type, so checkSecrets follows such values through each function's ops: one
// may not leave as a plain value but through a function that `@secret(f)`
// names. It leaves a `pia.mark` at each place where a function gets one, and
// the check of the object starts from those (src/codegen/SecretCheck.h).
#include "irgen/Gen.h"

#include "mlir/Interfaces/ControlFlowInterfaces.h"
#include "mlir/Transforms/RegionUtils.h"

namespace pia::irgen {

namespace {

bool isProofOp(mlir::Operation *op) {
  return op->hasAttr("pia.in_contract") ||
         llvm::isa_and_nonnull<contract::ContractDialect>(op->getDialect()) ||
         mlir::isa<DebugLocalOp, MarkOp>(op);
}

bool isBuffer(Type t) { return mlir::isa<ArrayType, SliceType>(t); }

} // namespace

// `@secret`, or `@secret(reveal)` with the functions of the type's module
// that make its values public.
void Gen::collectSecret(const Node &program) {
  for (const syntax::NodePtr &item : program.kids) {
    const Node *tv = nullptr;
    if (sema::isGenericTypeItem(*item))
      tv = item->kids[3]->kids.back().get();
    else if (sema::isTypeItem(*item))
      tv = item->kids[3].get();
    if (!tv || tv->kids.size() < 2)
      continue;
    const Node *a = attributeOf(*tv->kids[1], "secret");
    if (!a)
      continue;
    if (tv->kids[0]->kind != NodeKind::RecordType) {
      diags_.error(a->loc, "@secret is for a record, whose fields code of "
                           "other modules may not read, as in 'type { raw : "
                           "u32 } @secret'");
      continue;
    }
    Secret s;
    auto [module, rest] = llvm::StringRef(item->text).rsplit('.');
    s.module = rest.empty() ? moduleName_ : module.str();
    for (const syntax::NodePtr &k : a->kids)
      if (k->kind == NodeKind::Name)
        // An import names a function through its module.
        s.releases.push_back(
            llvm::StringRef(k->text).rsplit('.').second.empty()
                ? k->text
                : llvm::StringRef(k->text).rsplit('.').second.str());
      else
        diags_.error(k->loc, "@secret takes the names of this module's "
                             "functions that make a secret public, as in "
                             "@secret(reveal)");
    if (rest.empty() && !moduleName_.empty())
      secret_[cat(moduleName_, ".", item->text)] = s;
    secret_[item->text] = std::move(s);
  }
  // The trust report looks for values of them.
  llvm::SmallVector<mlir::Attribute> names;
  for (const auto &[name, s] : secret_)
    names.push_back(mlir::StringAttr::get(&ctx_, name));
  if (!names.empty())
    module_->setAttr("pia.secret_types", mlir::ArrayAttr::get(&ctx_, names));
}

// Whether `t` is a record marked `@secret`, in whichever module.
bool Gen::isSecret(Type t) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  return rt && secret_.contains(rt.getName().split('<').first.str());
}

// How `t` is secret, if this module may not read its fields.
const Gen::Secret *Gen::secretElsewhere(Type t) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (secret_.empty() || !rt)
    return nullptr;
  auto it = secret_.find(rt.getName().split('<').first.str());
  if (it == secret_.end())
    return nullptr;
  // An imported generic's body is its own module's code (ADR 0043).
  const std::string &here = adlModule_.empty() ? moduleName_ : adlModule_;
  return it->second.module == here ? nullptr : &it->second;
}

// Whether a value of type `t` is or holds a secret of another module.
bool Gen::holdsSecret(Type t, unsigned depth) {
  if (secret_.empty() || !t || depth > 8)
    return false;
  if (Type e = elementType(t))
    return holdsSecret(e, depth + 1);
  if (secretElsewhere(t))
    return true;
  if (auto rt = mlir::dyn_cast<RecordType>(t)) {
    for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
      if (!rt.isSpecField(i) && holdsSecret(f, depth + 1))
        return true;
    return false;
  }
  if (auto rec = mlir::dyn_cast<RecType>(t))
    return llvm::any_of(types_.ctorsOf(rec), [&](const sema::Ctor *c) {
      return c->payload && holdsSecret(c->payload, depth + 1);
    });
  return false;
}

// Whether `t` is a secret of one plain value, such as `secret u8`, whose
// every bit pattern is a value: a cast to a buffer of them keeps the bytes.
bool Gen::secretOfPlain(Type t) {
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt || rt.getFieldTypes().size() != 1 ||
      plainBytes(rt.getFieldTypes()[0]) == 0)
    return false;
  return secret_.contains(rt.getName().split('<').first.str()) &&
         !types_.refinements(rt.getName().str());
}

// Whether code here may read the fields of an `rt`; if not, an error at
// `at` says so.
bool Gen::mayRead(RecordType rt, const Node &at) {
  if (contract_ || ghost_ || specPlace_)
    return true;
  const Secret *s = secretElsewhere(rt);
  if (!s)
    return true;
  std::string release;
  for (const std::string &r : s->releases)
    release += cat(release.empty() ? "" : " or ", "'", s->module, ".", r, "'");
  fail(at, cat("a ", typeName(rt),
               " is secret, so code cannot read it: a "
               "branch, an index or a division would take a time that tells "
               "it. Compute with the functions ",
               s->module, " exports",
               release.empty() ? std::string()
                               : cat(", or make it public with ", release)));
  return false;
}

// An operator that a secret type's module does not define, as one whose
// answer is public or whose time depends on its operands.
R Gen::noSecretOp(const Node &n, const std::string &op, Type t) {
  const std::string &module = secretElsewhere(t)->module;
  return fail(n, cat("'", op, "' is not defined on ", typeName(t),
                     ", which is secret: ",
                     op == "/" || op == "%"
                         ? "a division takes a time that depends on its "
                           "operands; "
                     : isComparison(op) ? "its answer would be public; "
                                        : "",
                     module, " exports the operations that keep a secret"));
}

// Whether `callee` is a function that some `@secret(...)` names as one that
// makes the type's values public.
bool Gen::isRelease(llvm::StringRef callee) {
  auto [module, name] = callee.split('<').first.rsplit('.');
  if (name.empty())
    std::swap(module, name);
  return llvm::any_of(secret_, [&, module = module, name = name](auto &s) {
    return (module.empty() ? s.second.module == moduleName_
                           : s.second.module == module) &&
           llvm::is_contained(s.second.releases, name);
  });
}

// `tells e` (ADR 0104, section 2): a value that a run of the function may
// tell of its secrets, read at entry.
bool Gen::genTells(const Node &clause) {
  const Node &e = *clause.kids[0];
  if (ghost_) {
    fail(clause, "a spec function or a lemma never runs, so it tells nothing; "
                 "a 'tells' clause belongs on code");
    return false;
  }
  if (e.kind == NodeKind::ArrayFor)
    return genTellsEach(clause);
  R v = genContractExpr(e, Type());
  if (!v)
    return false;
  if (!v->value) {
    fail(e, "'tells' names a value, and this has none");
    return false;
  }
  bool views = v->type
                   .walk([](Type t) {
                     return isBuffer(t) ? mlir::WalkResult::interrupt()
                                        : mlir::WalkResult::advance();
                   })
                   .wasInterrupted();
  BindingPtr named = e.kind == NodeKind::Name ? lookup(e.text) : BindingPtr();
  if (views && !(named && named->isParam)) {
    fail(e, "'tells' names a buffer by the parameter that lends it, and tells "
            "all of its elements; for a part of one, say what is told of it, "
            "as in 'tells xs.[0]' or 'tells [xs.[i] for i < 4]'");
    return false;
  }
  auto op = create<contract::TellsOp>(loc(clause), mlir::ValueRange{v->value});
  op->setAttr("pia.text", b_.getStringAttr(syntax::show(e)));
  return true;
}

// `tells [e for i < n]`: `e` for each `i` below `n`, which needs no literal
// length here, since nothing holds the array. The clause has a buffer that
// only it names, how many elements are told, and that they are `e`.
bool Gen::genTellsEach(const Node &clause) {
  const Node &e = *clause.kids[0];
  syntax::SourceLoc at = e.loc;
  auto node = [&](NodeKind k, std::string text, std::vector<NodePtr> kids) {
    NodePtr n = syntax::makeNode(k, at, std::move(text));
    for (NodePtr &c : kids)
      n->add(std::move(c));
    return n;
  };
  // `forall (i in 0 .. n). body`.
  auto each = [&](NodePtr body) {
    std::vector<NodePtr> ends, range, all;
    ends.push_back(node(NodeKind::IntLit, "0", {}));
    ends.push_back(syntax::clone(*e.kids[1]));
    range.push_back(node(NodeKind::Range, "", std::move(ends)));
    all.push_back(node(NodeKind::RangeBinder, e.text, std::move(range)));
    all.push_back(std::move(body));
    return node(NodeKind::Quantifier, "forall", std::move(all));
  };
  auto equal = [&](NodePtr a, NodePtr b) {
    std::vector<NodePtr> kids;
    kids.push_back(node(NodeKind::Name, "eq", {}));
    kids[0]->flags = "prelude";
    kids.push_back(std::move(a));
    kids.push_back(std::move(b));
    return node(NodeKind::Apply, "", std::move(kids));
  };
  R n = genContractExpr(*e.kids[1], types_.usize());
  if (!n)
    return false;
  // The element's type is that of `e` where `i` is an index.
  Type elem;
  {
    auto q = create<contract::ForallOp>(loc(e), b_.getI1Type());
    OpBuilder::InsertionGuard guard(b_);
    Block *block =
        b_.createBlock(&q->getRegion(0), {}, {types_.usize()}, {loc(e)});
    if (!checkFresh(e.text, at))
      return false;
    pushScope();
    bind(e.text, block->getArgument(0), types_.usize(), false);
    ++quantifierDepth_;
    R one = genContractExpr(*e.kids[0], Type());
    --quantifierDepth_;
    popScope();
    q->erase();
    if (!one)
      return false;
    elem = one->type;
  }
  if (!mlir::isa<IntType>(elem) && !elem.isInteger(1)) {
    fail(*e.kids[0],
         cat("each element that '[... for ", e.text,
             " < n]' tells is an integer or a bool, not a ", typeName(elem),
             "; name the field, as in 'xs.[", e.text, "].raw'"));
    return false;
  }
  Type all = SliceType::get(&ctx_, elem);
  Value told = create<ArbitraryOp>(loc(e), all);
  const std::string name = "told'each";
  pushScope();
  bind(name, told, all, false);
  std::vector<NodePtr> kids;
  kids.push_back(node(NodeKind::Name, name, {}));
  kids.push_back(node(NodeKind::Name, e.text, {}));
  NodePtr says = each(equal(node(NodeKind::Index, "", std::move(kids)),
                            syntax::clone(*e.kids[0])));
  R holds = genContractExpr(*says, b_.getI1Type());
  popScope();
  generated_.push_back(std::move(says));
  if (!holds)
    return false;
  auto op = create<contract::TellsOp>(
      loc(clause), mlir::ValueRange{told, n->value, holds->value});
  op->setAttr("pia.text", b_.getStringAttr(syntax::show(e)));
  op->setAttr("pia.each", b_.getUnitAttr());
  return true;
}

// Whether every value of type `t` is public: it has no secret in it, and
// nothing that may hide one, as a box and a type parameter may.
bool Gen::isPublic(Type t, unsigned depth) {
  if (depth > 8)
    return false;
  if (mlir::isa<IntType, mlir::FloatType>(t) || t.isInteger(1))
    return true;
  if (Type e = elementType(t))
    return isPublic(e, depth + 1);
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || isSecret(rt) || standIns_.contains(t) ||
      isConceptBox(rt.getName().str()))
    return false;
  for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
    if (rt.isSpecField(i) || !isPublic(f, depth + 1))
      return false;
  return true;
}

// Marks what of `f` is the same in two runs that are told the same: the
// parameters, the buffers it makes, what its loops carry and the results of
// calls that are public, by their types and by what `held` says of values read
// from a secret. The verifier's second run has them in common with the first
// (Encoder::secondRun).
void Gen::markPublic(mlir::func::FuncOp f,
                     llvm::function_ref<bool(Value)> held) {
  mlir::Block &entry = f.getBody().front();
  for (mlir::BlockArgument a : entry.getArguments())
    if (isPublic(a.getType()) && !held(a) &&
        !f.getArgAttr(a.getArgNumber(), PiaDialect::getSpecStateAttrName()))
      f.setArgAttr(a.getArgNumber(), "pia.public", b_.getUnitAttr());
  auto mark = [&](mlir::Operation *op, llvm::StringRef as,
                  mlir::ValueRange vs) {
    llvm::SmallVector<bool> marks;
    for (Value v : vs)
      marks.push_back(isPublic(v.getType()) && !held(v));
    if (llvm::is_contained(marks, true))
      op->setAttr(as, b_.getDenseBoolArrayAttr(marks));
  };
  f.walk<mlir::WalkOrder::PreOrder>([&](mlir::Operation *op) {
    if (isProofOp(op))
      return mlir::WalkResult::skip();
    if (auto r = mlir::dyn_cast<RegionOp>(op)) {
      if (isPublic(r.getType()) && !held(r))
        r->setAttr("pia.public", b_.getUnitAttr());
    } else if (auto l = mlir::dyn_cast<mlir::scf::ForOp>(op)) {
      mark(op, "pia.public_carried", l.getRegionIterArgs());
    } else if (auto w = mlir::dyn_cast<mlir::scf::WhileOp>(op)) {
      mark(op, "pia.public_carried", w.getBeforeArguments());
    }
    auto c = mlir::dyn_cast<mlir::func::CallOp>(op);
    if (!c || c.getNumResults() == 0 || c->hasAttr("pia.in_ghost"))
      return mlir::WalkResult::advance();
    auto g = module_.lookupSymbol<mlir::func::FuncOp>(c.getCallee());
    // Nothing checks what C code does with a secret it is passed.
    if (!g || isErasedCallee(g) ||
        (g->hasAttr("pia.extern") &&
         llvm::any_of(c.getOperandTypes(),
                      [&](Type t) { return isOrHoldsSecret(t); })))
      return mlir::WalkResult::advance();
    mark(op, "pia.public_results", c.getResults());
    return mlir::WalkResult::advance();
  });
}

// Notes a read of the field of a `rt` in code, where checkSecrets starts, if
// `rt` is secret. False, with an error at `at`, for a field whose contents
// are read later and elsewhere, as a slice's are.
bool Gen::markSecretRead(RecordType rt, const Node &at, mlir::Operation *read) {
  if (secret_.empty() || contract_ || ghost_ || specPlace_ || !isSecret(rt))
    return true;
  Type t = read->getResult(0).getType();
  // A generic's own proof, over a type it does not know, makes no code.
  if (standIns_.contains(t))
    return true;
  if (!mlir::isa<IntType>(t) && !t.isInteger(1) &&
      !mlir::isa<mlir::FloatType>(t)) {
    fail(at, cat("the field '", at.text, "' of ", typeName(rt),
                 ", which is @secret, is a ", typeName(t),
                 ": such a record's fields are integers, bools and floats, "
                 "and many secrets are a buffer of such records"));
    return false;
  }
  read->setAttr("pia.reads_secret", b_.getUnitAttr());
  return true;
}

bool Gen::isOrHoldsSecret(Type t) {
  if (secret_.empty() || !t)
    return false;
  return holdsSecret(t) || t.walk([&](RecordType r) {
                              return isSecret(r) ? mlir::WalkResult::interrupt()
                                                 : mlir::WalkResult::advance();
                            }).wasInterrupted();
}

// Whether a value of type `t` has a secret in its own bytes, not in memory it
// is a view of. A box keeps such an object in a block of its own, never in the
// words that other code passes around, so that ending the box erases it.
bool Gen::keepsSecret(Type t, unsigned depth) {
  auto buffer = mlir::dyn_cast_or_null<mlir::MemRefType>(t);
  if (buffer && !buffer.hasStaticShape())
    return false;
  auto rt = mlir::dyn_cast_or_null<RecordType>(t);
  if (!rt || depth > 8)
    return holdsSecret(t, depth);
  if (isSecret(rt) || secretElsewhere(t))
    return true;
  for (auto [i, f] : llvm::enumerate(rt.getFieldTypes()))
    if (!rt.isSpecField(i) && !rt.isLentField(i) && keepsSecret(f, depth + 1))
      return true;
  return false;
}

// Such a function clears its registers and its frame before it returns
// (src/codegen/Erase.h). One that `@secret(f)` names makes a buffer public by
// a cast, so its casts keep what is there.
void Gen::markSecretHolders() {
  if (secret_.empty())
    return;
  llvm::DenseMap<Type, bool> known;
  auto holds = [&](Type t) {
    auto it = known.find(t);
    if (it == known.end())
      it = known.try_emplace(t, isOrHoldsSecret(t)).first;
    return it->second;
  };
  for (auto f : module_.getOps<mlir::func::FuncOp>()) {
    if (f->hasAttr("pia.spec") || isErasedCallee(f))
      continue;
    const bool release = isRelease(sourceName(f.getSymName().str()));
    bool any = llvm::any_of(f.getArgumentTypes(), holds) ||
               llvm::any_of(f.getResultTypes(), holds);
    f.walk([&](mlir::Operation *op) {
      // What was read from one is marked (checkSecrets).
      any = any || mlir::isa<MarkOp>(op) ||
            llvm::any_of(op->getResultTypes(), holds);
      auto boxed = [&](Type t) { return keepsSecret(t); };
      if (mlir::isa<BoxGiveOp, BoxPackOp, BoxUnpackOp>(op) &&
          (llvm::any_of(op->getOperandTypes(), boxed) ||
           llvm::any_of(op->getResultTypes(), boxed)))
        op->setAttr("pia.holds_secret", b_.getUnitAttr());
      if (release && mlir::isa<ViewOp>(op))
        op->removeAttr("pia.erases");
    });
    if (any)
      f->setAttr("pia.holds_secret", b_.getUnitAttr());
  }
}

namespace {

// Where a value read from a secret may have come from: bit 0 is a read in the
// function itself, bit i + 1 its parameter i, and bit 62 every later
// parameter. The last bit is a read that only proofs see, as a spec local's
// is: no code has it, and it is not public either.
using From = uint64_t;

constexpr From kInProofs = From(1) << 63;
From fromParam(unsigned i) { return From(1) << std::min(i + 1, 62u); }

// What each value of one function may hold of a secret. A buffer's is what
// its elements may hold.
struct Held {
  llvm::DenseMap<Value, From> of;
  bool changed = false;
  // Whether all of a type is secret. Such a value is read through a mark
  // again, so nothing it was made from has to be remembered.
  std::function<bool(Type)> secret;

  From at(Value v) const { return of.lookup(v); }
  void add(Value v, From f) {
    if (!f || secret(v.getType()))
      return;
    From &old = of[v];
    changed |= (old | f) != old;
    old |= f;
  }
};

// What decided that `op` runs: the conditions of the `if`s and loops around
// it.
From around(const Held &held, mlir::Operation *op) {
  From f = 0;
  for (mlir::Operation *at = op->getParentOp();
       at && !mlir::isa<mlir::func::FuncOp>(at); at = at->getParentOp()) {
    if (auto w = mlir::dyn_cast<mlir::scf::WhileOp>(at))
      f |= held.at(w.getConditionOp().getCondition());
    else
      for (Value v : at->getOperands())
        if (!isBuffer(v.getType()) &&
            (mlir::isa<mlir::scf::IfOp>(at) ||
             !mlir::isa<mlir::scf::ForOp>(at) ||
             !llvm::is_contained(mlir::cast<mlir::scf::ForOp>(at).getInitArgs(),
                                 v)))
          f |= held.at(v);
  }
  return f;
}

// Whether `op` runs on the GPU.
bool isInPlaced(mlir::Operation *op) {
  for (; op; op = op->getParentOp())
    if (op->hasAttr("pia.place"))
      return true;
  return false;
}

} // namespace

// Follows what each function of the module read from a secret (ADR 0104). It
// is an error where it leaves as a plain value: from an exported function that
// no `@secret(...)` names, into memory whose type is plain, or to code of
// another module. A private function may take and return it, and gets marks
// for it.
void Gen::checkSecrets(const Node &program) {
  if (secret_.empty())
    return;
  std::vector<mlir::func::FuncOp> code;
  bool any = false;
  for (auto f : module_.getOps<mlir::func::FuncOp>()) {
    if (f.isExternal() || f->hasAttr("pia.generic_proof") ||
        f->hasAttr(PiaDialect::getAxiomAttrName()) || isErasedCallee(f))
      continue;
    code.push_back(f);
    // Read in code, or kept in a value that only proofs read.
    f.walk<mlir::WalkOrder::PreOrder>([&](mlir::Operation *op) {
      if (isProofOp(op))
        return mlir::WalkResult::skip();
      auto r = mlir::dyn_cast<FieldOp>(op);
      auto c = mlir::dyn_cast<mlir::func::CallOp>(op);
      any |= (r && isSecret(r->getOperand(0).getType())) ||
             (c && isErasedCallee(module_.lookupSymbol<mlir::func::FuncOp>(
                       c.getCallee())));
      return any ? mlir::WalkResult::interrupt() : mlir::WalkResult::advance();
    });
  }
  const bool defines = llvm::any_of(
      secret_, [&](auto &s) { return s.second.module == moduleName_; });
  // A generic's own proof is over types it does not know, of which a read is
  // not followed, so where a secret's fields are read nothing is known public.
  auto none = [](Value) { return false; };
  for (auto f : module_.getOps<mlir::func::FuncOp>()) {
    if (f.isExternal() || f->hasAttr(PiaDialect::getAxiomAttrName()) ||
        isErasedCallee(f))
      continue;
    if (f->hasAttr("pia.generic_proof") ? !defines : !any)
      markPublic(f, none);
    // What a function that makes a secret public gives is in what it tells.
    if (isRelease(sourceName(f.getSymName().str())))
      for (auto [i, t] : llvm::enumerate(f.getResultTypes()))
        if (!isOrHoldsSecret(t))
          f.setResultAttr(i, "pia.told", b_.getUnitAttr());
  }
  if (!any)
    return;
  llvm::DenseMap<mlir::Operation *, Held> held;
  // What each result of a function may hold, and what its callers in the
  // module pass each parameter.
  llvm::DenseMap<mlir::Operation *, llvm::SmallVector<From>> gives;
  llvm::DenseMap<mlir::Operation *, From> given;
  auto calleeOf = [&](mlir::func::CallOp c) {
    return module_.lookupSymbol<mlir::func::FuncOp>(c.getCallee());
  };
  auto releases = [&](mlir::func::FuncOp f) {
    return f && isRelease(sourceName(f.getSymName().str()));
  };

  std::function<bool(Type)> allSecret = [&](Type t) {
    auto rt = mlir::dyn_cast<RecordType>(t);
    return isSecret(t) || (rt && !rt.getFieldTypes().empty() &&
                           llvm::all_of(rt.getFieldTypes(), allSecret));
  };
  auto step = [&](mlir::func::FuncOp f, Held &h, mlir::Operation *op) {
    From in = 0;
    for (Value v : op->getOperands())
      in |= h.at(v);
    auto all = [&](mlir::ValueRange to, mlir::ValueRange from, From more) {
      for (auto [t, v] : llvm::zip(to, from))
        h.add(t, h.at(v) | more);
    };
    if (auto r = mlir::dyn_cast<FieldOp>(op)) {
      h.add(r.getResult(), r->hasAttr("pia.reads_secret") ? From(1)
                           : isSecret(r->getOperand(0).getType())
                               ? in | kInProofs
                               : in);
    } else if (auto r = mlir::dyn_cast<RecordOp>(op)) {
      h.add(r.getResult(), in);
    } else if (mlir::isa<LenOp>(op)) {
      // How long a buffer is says nothing of its elements.
    } else if (auto s = mlir::dyn_cast<StoreOp>(op)) {
      if (Value root = storageBuffer(s.getBuffer()))
        if (!allSecret(s.getValue().getType()))
          h.add(root, h.at(s.getValue()) | h.at(s.getIndex()) | around(h, op));
    } else if (auto c = mlir::dyn_cast<CopyOp>(op)) {
      if (Value root = storageBuffer(c.getDst()))
        h.add(root, h.at(c.getSrc()) | around(h, op));
    } else if (auto l = mlir::dyn_cast<LoadOp>(op)) {
      Value root = storageBuffer(l.getBuffer());
      h.add(l.getResult(), in | (root ? h.at(root) : From(0)));
    } else if (auto c = mlir::dyn_cast<mlir::func::CallOp>(op)) {
      mlir::func::FuncOp g = calleeOf(c);
      if (g && isErasedCallee(g)) {
        if (in || llvm::any_of(c.getOperandTypes(),
                               [&](Type t) { return isOrHoldsSecret(t); }))
          for (Value r : c.getResults())
            h.add(r, kInProofs);
        return;
      }
      if (!g || g.isExternal() || releases(g))
        return;
      for (auto [i, r] : llvm::enumerate(c.getResults())) {
        From out = i < gives[g].size() ? gives[g][i] : From(0);
        From here = out & 1;
        for (auto [k, a] : llvm::enumerate(c.getOperands()))
          if (out & fromParam(k))
            here |= h.at(a);
        h.add(r, here);
      }
    } else if (auto ret = mlir::dyn_cast<mlir::func::ReturnOp>(op)) {
      auto &out = gives[f];
      out.resize(ret.getNumOperands());
      for (auto [i, v] : llvm::enumerate(ret.getOperands())) {
        h.changed |= (out[i] | h.at(v)) != out[i];
        out[i] |= h.at(v);
      }
    } else if (auto i = mlir::dyn_cast<mlir::scf::IfOp>(op)) {
      for (mlir::Region *r : {&i.getThenRegion(), &i.getElseRegion()})
        if (!r->empty())
          all(i.getResults(), r->front().getTerminator()->getOperands(),
              h.at(i.getCondition()));
    } else if (auto l = mlir::dyn_cast<mlir::scf::ForOp>(op)) {
      From turns =
          h.at(l.getLowerBound()) | h.at(l.getUpperBound()) | h.at(l.getStep());
      h.add(l.getInductionVar(), turns);
      auto last = l.getBody()->getTerminator()->getOperands();
      all(l.getRegionIterArgs(), l.getInitArgs(), turns);
      all(l.getRegionIterArgs(), last, turns);
      all(l.getResults(), l.getInitArgs(), turns);
      all(l.getResults(), last, turns);
    } else if (auto w = mlir::dyn_cast<mlir::scf::WhileOp>(op)) {
      auto c = w.getConditionOp();
      From turns = h.at(c.getCondition());
      all(w.getBeforeArguments(), w.getInits(), turns);
      all(w.getBeforeArguments(), w.getYieldOp()->getOperands(), turns);
      all(w.getAfterArguments(), c.getArgs(), turns);
      all(w.getResults(), c.getArgs(), turns);
    } else {
      // Any other op gives what it was given, and so does its body.
      for (mlir::Region &r : op->getRegions())
        for (mlir::Block &b : r) {
          for (Value a : b.getArguments())
            h.add(a, in);
          if (!b.empty() && b.back().hasTrait<mlir::OpTrait::IsTerminator>())
            for (Value v : b.back().getOperands())
              in |= h.at(v);
        }
      for (Value r : op->getResults())
        h.add(r, in);
    }
  };
  // To a fixed point: every step only adds.
  for (bool changed = true; changed;) {
    changed = false;
    for (mlir::func::FuncOp f : code) {
      Held &h = held[f];
      h.secret = allSecret;
      if (h.of.empty())
        for (auto [i, a] : llvm::enumerate(f.getArguments()))
          h.add(a, fromParam(i));
      do {
        h.changed = false;
        f.walk<mlir::WalkOrder::PreOrder>([&](mlir::Operation *op) {
          if (isProofOp(op)) {
            for (Value r : op->getResults())
              h.add(r, kInProofs);
            return mlir::WalkResult::skip();
          }
          if (op != f)
            step(f, h, op);
          return mlir::WalkResult::advance();
        });
        changed |= h.changed;
      } while (h.changed);
    }
  }
  // Which parameters some caller passes what it read from a secret.
  auto isHeld = [&](mlir::func::FuncOp f, From x) {
    return (x & (From(1) | given.lookup(f))) != 0;
  };
  auto eachCode = [&](mlir::func::FuncOp f, auto &&fn) {
    f.walk<mlir::WalkOrder::PreOrder>([&](mlir::Operation *op) {
      if (isProofOp(op))
        return mlir::WalkResult::skip();
      fn(op);
      return mlir::WalkResult::advance();
    });
  };
  for (bool changed = true; changed;) {
    changed = false;
    for (mlir::func::FuncOp f : code)
      eachCode(f, [&](mlir::Operation *op) {
        auto c = mlir::dyn_cast<mlir::func::CallOp>(op);
        mlir::func::FuncOp g = c ? calleeOf(c) : nullptr;
        if (!g || g.isExternal())
          return;
        for (auto [i, a] : llvm::enumerate(c.getOperands()))
          if (isHeld(f, held[f].at(a)) && !(given[g] & fromParam(i))) {
            given[g] |= fromParam(i);
            changed = true;
          }
      });
  }

  for (mlir::func::FuncOp f : code)
    markPublic(f, [&](Value v) {
      From x = held[f].at(v);
      return isHeld(f, x) || (x & kInProofs);
    });

  const char *hide = "make it a secret again first, as '{ raw = x }' does";
  for (mlir::func::FuncOp f : code) {
    Held &h = held[f];
    const bool release = releases(f);
    // A generator's locals live in its frame between steps, and a task's.
    const bool yields =
        llvm::any_of(llvm::seq(f.getNumArguments()), [&](unsigned i) {
          return f.getArgAttr(i, "pia.sequence") != nullptr;
        });
    const bool stops = yields || f->hasAttr("pia.suspends");
    std::string name = sourceName(f.getSymName().str());
    if (stops)
      name = llvm::StringRef(name).split('\'').first.str();
    auto mark = [&](mlir::ValueRange vs, bool released) {
      llvm::SmallVector<Value> some;
      for (Value v : vs)
        if (!isBuffer(v.getType()) && !isSecret(v.getType()) &&
            isHeld(f, h.at(v)))
          some.push_back(v);
      if (!some.empty())
        create<MarkOp>(f.getLoc(), mlir::ValueRange(some), released);
    };
    // Found first, since the marks are ops of the same body.
    llvm::SmallVector<mlir::Operation *> ops;
    eachCode(f, [&](mlir::Operation *op) { ops.push_back(op); });
    mlir::OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToStart(&f.getBody().front());
    mark(f.getArguments(), false);
    for (mlir::Operation *op : ops) {
      const bool placed = isInPlaced(op);
      auto held = [&](Value v) { return isHeld(f, h.at(v)); };
      if (placed && (op->hasAttr("pia.reads_secret") ||
                     llvm::any_of(op->getOperands(), held))) {
        failAt(program, op->getLoc(),
               "this uses what is in a secret on the GPU, whose code piac "
               "cannot check for what its time tells; do it in a loop with "
               "no '@place(gpu)'");
        continue;
      }
      if (stops && op->hasAttr("pia.reads_secret")) {
        failAt(program, op->getLoc(),
               cat("'", name, "' ", yields ? "yields" : "waits",
                   ", and what it read from a secret would stay in its frame "
                   "as a public value; read it in a function that does not, "
                   "and give a secret back"));
        continue;
      }
      if (op->hasAttr("pia.spread")) {
        // The body becomes a function of its own, which gets what it uses.
        llvm::SetVector<Value> used;
        mlir::getUsedValuesDefinedAbove(op->getRegions(), used);
        b_.setInsertionPointToStart(&op->getRegion(0).front());
        mark(mlir::ValueRange(used.getArrayRef()), false);
      }
      b_.setInsertionPointAfter(op);
      if (op->removeAttr("pia.reads_secret")) {
        mark(op->getResults(), false);
        continue;
      }
      if (auto s = mlir::dyn_cast<StoreOp>(op)) {
        Value root = storageBuffer(s.getBuffer());
        bool local = root && root.getDefiningOp() &&
                     !mlir::isa<StateOp, LoadOp, FieldOp, mlir::func::CallOp>(
                         root.getDefiningOp());
        if (!local && !allSecret(s.getValue().getType()) &&
            (held(s.getValue()) || held(s.getIndex()) ||
             isHeld(f, around(h, op))))
          failAt(program, op->getLoc(),
                 cat("this stores what was read from a secret, or because of "
                     "one, where other code reads it as public; ",
                     hide));
      } else if (mlir::isa<LoadOp>(op)) {
        mark(op->getResults(), false);
      } else if (auto c = mlir::dyn_cast<mlir::func::CallOp>(op)) {
        mlir::func::FuncOp g = calleeOf(c);
        if (g && isErasedCallee(g))
          continue;
        if ((!g || g.isExternal()) && llvm::any_of(c.getOperands(), held))
          failAt(program, op->getLoc(),
                 cat("this passes what was read from a secret to '",
                     sourceName(c.getCallee().str()),
                     "' of another module, which takes it as public; ", hide));
        for (Value r : c.getResults())
          if (isBuffer(r.getType()) && held(r))
            failAt(program, op->getLoc(),
                   "this call gives a view of memory that holds what was read "
                   "from a secret, as public; give a view of secrets");
        mark(op->getResults(), false);
      } else if (mlir::isa<mlir::func::CallIndirectOp, ForeignOp, BoxCallOp,
                           BoxGiveOp, BoxPackOp, ClosureEnvOp, ClosureStoreOp,
                           ReferenceEnvOp>(op)) {
        if (llvm::any_of(op->getOperands(), held))
          failAt(program, op->getLoc(),
                 cat("this passes what was read from a secret, as public, to "
                     "code that is not known here; ",
                     hide));
      } else if (auto ret = mlir::dyn_cast<mlir::func::ReturnOp>(op)) {
        if (release) {
          b_.setInsertionPoint(op);
          mark(ret.getOperands(), true);
          continue;
        }
        bool reads = llvm::any_of(gives[f], [](From x) { return x & 1; });
        if (!reads)
          continue;
        // A function that is called by name only, from here, is followed.
        bool known = !exports_.contains(f.getSymName().str());
        if (auto uses = mlir::SymbolTable::getSymbolUses(f, module_))
          for (const mlir::SymbolTable::SymbolUse &use : *uses)
            known &= mlir::isa<mlir::func::CallOp>(use.getUser());
        if (!known)
          failAt(program, f.getLoc(),
                 cat("'", name,
                     "' returns what it read from a secret, and callers take "
                     "it as public: return a secret, or say that '",
                     name, "' makes one public, with @secret(", name,
                     ") on the type"));
      }
    }
  }
}

} // namespace pia::irgen
